import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s37982 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326251) (lf 9003056058540317540434) (lf 90117)) (node (lf 1564815) (lf 9150539923744552026166) (lf 1564815) (lf 1564815)) (node (lf 5436383241) (lf 1004418177973239864) (lf 5436383241) (lf 5436383241)) (node (lf 1117024664621465828) (lf 7674692292762348781588) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624270987) (lf 3162467) (lf 13624270987) (lf 13624270987)) (node (lf 15637749897) (lf 123159932829786) (lf 15637749897) (lf 15637749897)) (node (lf 12470512453668838203410) (lf 1099005865245966440) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 7986896947) (lf 990885382684278826) (lf 7986896947) (lf 7986896947))) (node (node (lf 936836693155233928) (lf 113259361976336) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1466419) (lf 882810539720867852) (lf 1466419) (lf 1466419)) (node (lf 1843413) (lf 7453313342881852227592) (lf 1843413) (lf 1843413)) (node (lf 16712130745) (lf 1044943972181000240) (lf 16712130745) (lf 16712130745))) (node (node (lf 12550643867) (lf 95669054717996) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393259) (lf 122606955397162) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450695200) (lf 7453313345080875483148) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023663) (lf 8560199078488010473528) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409392645) (lf 3506487) (lf 1409392645) (lf 1409392645)) (node (lf 15369347205) (lf 1753174) (lf 15369347205) (lf 15369347205)) (node (lf 128657491845258) (lf 1044940129527726140) (lf 128657491845258) (lf 128657491845258)) (node (lf 16846250187) (lf 9002920916466635718676) (lf 16846250187) (lf 16846250187))) (node (node (lf 95118293049483) (lf 3277173) (lf 95118293049483) (lf 95118293049483)) (node (lf 1053944579064430763) (lf 9298239996915272777818) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 51132995624981) (lf 6789068426640514777096) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867093) (lf 846770195682263082) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220629) (lf 100066027552796) (lf 1220629) (lf 1220629)) (node (lf 4094058517) (lf 105013292957716) (lf 4094058517) (lf 4094058517)) (node (lf 138003542139035) (lf 7748515291257270468616) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599027) (lf 1099005860212703280) (lf 16980599027) (lf 16980599027))) (node (node (lf 85835946946058649289785356) (lf 138550008840236) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094009373) (lf 105015306240048) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 8560181039900245147660) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 7674728343549600366652) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764917767) (lf 3424585) (lf 4764917767) (lf 4764917767)) (node (lf 100617059377319) (lf 131955623329876) (lf 100617059377319) (lf 100617059377319)) (node (lf 8191291231262545068174) (lf 107764958199876) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927759) (lf 882796790993518630) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731956871) (lf 3441023) (lf 9731956871) (lf 9731956871)) (node (lf 11611234445) (lf 1004400582565707784) (lf 11611234445) (lf 11611234445)) (node (lf 134704470319301) (lf 8117315064743311228936) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117027414004498644) (lf 936846584397054000) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5838921751) (lf 119857237147676) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957927) (lf 1044957719029415956) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 9002956938666584981512) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 7674737345251296985138) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506840682637) (lf 116559910174766) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564859) (lf 122610311200816) (lf 1564859) (lf 1564859)) (node (lf 1876165) (lf 765693303735009300) (lf 1876165) (lf 1876165)) (node (lf 3178765) (lf 1044938474891575356) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11342520455) (lf 3408215) (lf 11342520455) (lf 11342520455)) (node (lf 31338833174537) (lf 138555109113976) (lf 31338833174537) (lf 31338833174537)) (node (lf 123709085573265) (lf 1044957722653294666) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129454063665) (lf 8560136018197622521894) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 82209907356971112272592904) (lf 9297942718657935556624) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1071961176664227982) (lf 122604674187272) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672278) (lf 882780298319101960) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150697582724241866934) (lf 909830483788398640) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10805747849) (lf 116559507521576) (lf 10805747849) (lf 10805747849)) (node (lf 136901614297257) (lf 1004411579695415334) (lf 136901614297257) (lf 136901614297257)) (node (lf 9298167940976811344028) (lf 6936741460621285212172) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153060609204125884) (lf 8560136028093227171896) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 221199) (lf 9150593962542034059310) (lf 221199) (lf 221199)) (node (lf 47834057990151) (lf 990896933328093234) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 6936777493816350752788) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 9003002007648207601732) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1161938600137375748) (lf 3506479) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 2214830097) (lf 116560715481146) (lf 2214830097) (lf 2214830097)) (node (lf 1477237857751449608) (lf 105015709368376) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1117024664621465768) (lf 9002857866071852417044) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32438747504683) (lf 131956428636256) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605361377491) (lf 6124949611188743929864) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 9002812842170206535722) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 123154966773776) (lf 5570207763) (lf 5570207763)) (node (lf 102816619585683) (lf 1004417075508805644) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794139) (lf 828737105475076104) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 945870276460675120) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550627467) (lf 102266124582956) (lf 12550627467) (lf 12550627467)) (node (lf 138001260044443) (lf 860290894329774122) (lf 138001260044443) (lf 138001260044443)) (node (lf 17248821469) (lf 9002839847275296391180) (lf 17248821469) (lf 17248821469)) (node (lf 1958079) (lf 936849884811231288) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10000343173) (lf 3440955) (lf 10000343173) (lf 10000343173)) (node (lf 15302197380) (lf 2031736) (lf 15302197380) (lf 15302197380)) (node (lf 100949364644900102929432590) (lf 1098983325056270396) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792478765) (lf 8117513229723985657876) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95118293049477) (lf 3424633) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 12818571312) (lf 1417261) (lf 1417261)) (node (lf 64327672045637) (lf 7748299118475156291592) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566549) (lf 8560172049193664806954) (lf 8389566549) (lf 8389566549))) (node (node (lf 10182981046450943836164) (lf 1277980) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7852236857) (lf 860288693830090772) (lf 7852236857) (lf 7852236857)) (node (lf 138003407790235) (lf 9002893888271801679880) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315739) (lf 7674674294856513683506) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663780156267462668) (lf 9298140892434703007788) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139100906021037) (lf 105015977410608) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 936825695555420172) (lf 1876069) (lf 1876069)) (node (lf 1157563659344281824) (lf 9002893916859104002108) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 11208302727) (lf 3260747) (lf 11208302727) (lf 11208302727)) (node (lf 127005875314855) (lf 131955757547606) (lf 127005875314855) (lf 127005875314855)) (node (lf 1712209) (lf 1004413780866187334) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 1098969576328527910) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706443) (lf 6715317483540607893520) (lf 13892706443) (lf 13892706443)) (node (lf 1433647) (lf 1004406080123928584) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 765686706665242632) (lf 16443482325) (lf 16443482325)) (node (lf 8121147479) (lf 846777889042399280) (lf 8121147479) (lf 8121147479))) (node (node (lf 1499287) (lf 7896134290838605381660) (lf 1499287) (lf 1499287)) (node (lf 135801968418983) (lf 1099000914557960212) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556701) (lf 9003056017858387312648) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245789) (lf 8560226096787239862322) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719730837) (lf 131953073193006) (lf 121508719730837) (lf 121508719730837)) (node (lf 6778691653) (lf 12818677808) (lf 6778691653) (lf 6778691653)) (node (lf 7047274567) (lf 9002776801278559600660) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 7748524331441874059332) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11342585993) (lf 3539287) (lf 11342585993) (lf 11342585993)) (node (lf 57728186064937) (lf 131955220676686) (lf 57728186064937) (lf 57728186064937)) (node (lf 123159329751184) (lf 1004423677142073424) (lf 123159329751184) (lf 123159329751184)) (node (lf 111225898279994892218925104) (lf 8560181054193896308774) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849055752) (lf 9297978747454954586128) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 62125695688749) (lf 1004384090159480844) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134423) (lf 990866690986606600) (lf 14430134423) (lf 14430134423)) (node (lf 70926621122665) (lf 1044938474622779440) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1515669) (lf 113260972589096) (lf 1515669) (lf 1515669)) (node (lf 1531963) (lf 1004417077253636134) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 846753699786522636) (lf 1826911) (lf 1826911)) (node (lf 1007735) (lf 7674728341350577111096) (lf 1007735) (lf 1007735))) (node (node (lf 1319067) (lf 1490998) (lf 1319067) (lf 1319067)) (node (lf 126458200178887) (lf 105015306715186) (lf 126458200178887) (lf 126458200178887)) (node (lf 8121098345) (lf 9002812830075578630164) (lf 8121098345) (lf 8121098345)) (node (lf 3490079) (lf 8560226107782356140102) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3309873) (lf 1138823) (lf 1138823)) (node (lf 10805813393) (lf 131953878499386) (lf 10805813393) (lf 10805813393)) (node (lf 1486246157188947978) (lf 882810542942093372) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 8255283307) (lf 8117450179329202356244) (lf 8255283307) (lf 8255283307))) (node (node (lf 24740957921293) (lf 3309933) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218878664843) (lf 138554572243056) (lf 96218878664843) (lf 96218878664843)) (node (lf 1089990970954121427) (lf 7231754255613330292744) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16846315731) (lf 7748461266753439596586) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 7822347307946563190800) (lf 12013707411) (lf 12013707411)) (node (lf 102266796662930) (lf 1044957718492545036) (lf 102266796662930) (lf 102266796662930)) (node (lf 67626072694859) (lf 7453331357280361742344) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712016057) (lf 1098992666072973360) (lf 16712016057) (lf 16712016057))) (node (node (lf 1286173) (lf 131952938975276) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 1004411579963850794) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9445746397716005126304) (lf 8560136003903971360780) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658067577) (lf 9002956965054864048184) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1155205) (lf 3547567) (lf 1155205) (lf 1155205)) (node (lf 56628003282983) (lf 119860592590926) (lf 56628003282983) (lf 56628003282983)) (node (lf 131405666967751) (lf 909834889686761540) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429734148749317144620) (lf 1044916484659019796) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 774704907479523466) (lf 3539321) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 33538124898317) (lf 1004379691844468744) (lf 33538124898317) (lf 33538124898317)) (node (lf 12544308438262509879364) (lf 6272640657369000624136) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664576213) (lf 8560181056392919564330) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537312389) (lf 119857237147676) (lf 10537312389) (lf 10537312389)) (node (lf 1387172460931465236) (lf 882810540257738772) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 9224371956933029609626) (lf 891787500258377736) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 7674692309255023198258) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230805) (lf 8264961095818015064110) (lf 121506572230805) (lf 121506572230805)) (node (lf 138551150198956) (lf 108864469516336) (lf 138551150198956) (lf 138551150198956)) (node (lf 7852630117) (lf 9003056020057410568204) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 9002902924058358759484) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208417415) (lf 3440975) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981531660455) (lf 131956025983066) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 62128917192783) (lf 1044943978019749958) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 7231952430489609371686) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842263877932630150) (lf 92368640737296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91277957943849737030778894) (lf 1004411577682149384) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443416725) (lf 7305676339897124077576) (lf 16443416725) (lf 16443416725)) (node (lf 16712130791) (lf 936849882931986480) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159239) (lf 94569274638376) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 1004400584578973734) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733455517) (lf 7748299120674179547148) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719037) (lf 9003056040948131495986) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117414157133615939732) (lf 116559910174766) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14228693124) (lf 860288695843356722) (lf 14228693124) (lf 14228693124)) (node (lf 16040927463) (lf 891794094777827348) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 9002902928456405270596) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2885787659) (lf 3318163) (lf 2885787659) (lf 2885787659)) (node (lf 12416524455) (lf 119860995244116) (lf 12416524455) (lf 12416524455)) (node (lf 131956429430928) (lf 122609640243282) (lf 131956429430928) (lf 131956429430928)) (node (lf 140753663541480) (lf 9002956955159259398182) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 88520417976457) (lf 113259361976336) (lf 88520417976457) (lf 88520417976457)) (node (lf 26941055115281) (lf 105012756086796) (lf 26941055115281) (lf 26941055115281)) (node (lf 9076798001593970114710) (lf 7231925392399170682888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515448) (lf 936856480001851440) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 828750302433935496) (lf 138549740404776) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 94902964506261946789871642) (lf 1004423674323501094) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778319) (lf 990868890009862156) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 882806689282687032) (lf 2105591) (lf 2105591))) (node (node (lf 1826977) (lf 119858981978166) (lf 1826977) (lf 1826977)) (node (lf 1035945575865442438) (lf 1004406083345154104) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 108807751488355205487820840) (lf 7674674278363839266836) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227943) (lf 9003002008747719229510) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1089541) (lf 3522869) (lf 1089541) (lf 1089541)) (node (lf 15100813457) (lf 123157785346106) (lf 15100813457) (lf 15100813457)) (node (lf 129207314768011) (lf 1004413780195098684) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255266891) (lf 7674737328758622568468) (lf 8255266891) (lf 8255266891))) (node (node (lf 9887652997285959254020) (lf 3441009) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 129204227498123) (lf 9150593980134220103758) (lf 129204227498123) (lf 129204227498123)) (node (lf 1089990970954113170) (lf 6124985639985762959368) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2007157) (lf 9002839863767970807850) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 92369446043676) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376620322962) (lf 860278798225293332) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003542139091) (lf 846751503984590856) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 1044956066809086000) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537050976269) (lf 119858310889516) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094124061) (lf 1044957720505810986) (lf 4094124061) (lf 4094124061)) (node (lf 1594336947366314084) (lf 7748515293456293724172) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 8658034785) (lf 1044936275868319800) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1613957) (lf 3260741) (lf 1613957) (lf 1613957)) (node (lf 10847144912193109426215) (lf 138552290541646) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 113813078204559) (lf 1004418178778546244) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 6936741474914936373286) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 3416479) (lf 3154255887) (lf 3154255887)) (node (lf 59927477755949) (lf 1004396184519131144) (lf 59927477755949) (lf 59927477755949)) (node (lf 16443416787) (lf 6936723444023752441864) (lf 16443416787) (lf 16443416787)) (node (lf 139104664461525) (lf 1098971775352274986) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237015) (lf 138548935098396) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 1004417076045676564) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057755) (lf 936823496532164616) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558109) (lf 7674728338052042227762) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 88521223348365) (lf 8264979110216524578862) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 114362027737136) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 7231871355800711905300) (lf 15638241477) (lf 15638241477)) (node (lf 3326211) (lf 9002947960054632546364) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3227987) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 136354475212896) (lf 1384489) (lf 1384489)) (node (lf 6510223377) (lf 1004417079669555274) (lf 6510223377) (lf 6510223377)) (node (lf 1974385) (lf 828753598149492774) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 95667175669776) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384938639) (lf 1004423672310235144) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 9002776794681489833992) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 101162317971504) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416376981) (lf 100066832859176) (lf 12416376981) (lf 12416376981)) (node (lf 8120639543) (lf 1004406082137194534) (lf 8120639543) (lf 8120639543)) (node (lf 139103322218653) (lf 6936723446222775697420) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975676) (lf 7453331383668640809016) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 270363) (lf 8265105211006091182126) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 1004406082942500914) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 990873288056373268) (lf 16040911047) (lf 16040911047)) (node (lf 3326231) (lf 8117513256112264724548) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10403029131) (lf 3473761) (lf 10403029131) (lf 10403029131)) (node (lf 128105521160359) (lf 138552693194836) (lf 128105521160359) (lf 128105521160359)) (node (lf 63228026200147) (lf 1098999268176199772) (lf 63228026200147) (lf 63228026200147)) (node (lf 140753663492304) (lf 828755793683021866) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 720655664502898824) (lf 123154966773776) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11215841098488869093392) (lf 860288693293219852) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711950551) (lf 9002812823478508863496) (lf 16711950551) (lf 16711950551)) (node (lf 136905775554793) (lf 107759387836464) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107144219) (lf 9298239969427482083368) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648939) (lf 122606687453222) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 9002812825677532119052) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 8560181064089500958776) (lf 2056439) (lf 2056439))) (node (node (lf 1826971) (lf 138550679928886) (lf 1826971) (lf 1826971)) (node (lf 7047094343) (lf 909832140437930040) (lf 7047094343) (lf 7047094343)) (node (lf 136905372803301) (lf 9002839851673342902292) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162411) (lf 9003056057440805912656) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 9003056064037875679324) (lf 155653)) (node (lf 1826959) (lf 9150593966940080570422) (lf 1826959) (lf 1826959)) (node (lf 7046995977) (lf 990896933730746424) (lf 7046995977) (lf 7046995977)) (node (lf 9150666052579048063144) (lf 7748479269057321205780) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476885643) (lf 3195235) (lf 11476885643) (lf 11476885643)) (node (lf 128105521160329) (lf 131956025983066) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410953392339) (lf 1099005867393450088) (lf 120410953392339) (lf 120410953392339)) (node (lf 7718199347) (lf 1044928579018031146) (lf 7718199347) (lf 7718199347))) (node (node (lf 936836693155217544) (lf 116557896908816) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3959873587) (lf 1004410478438940684) (lf 3959873587) (lf 3959873587)) (node (lf 2040021) (lf 7674674271766769500168) (lf 2040021) (lf 2040021)) (node (lf 141303956283625) (lf 108858899480624) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698127515) (lf 9297942734051098345516) (lf 14698127515) (lf 14698127515)) (node (lf 102816351084699) (lf 860285396771553322) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095471648) (lf 7674674273965792755724) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023647) (lf 7748569360841078079544) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 4630618117) (lf 4630618117)) (node (lf 11544100996) (lf 1785946) (lf 11544100996) (lf 11544100996)) (node (lf 1053962173398212746) (lf 1044957721713770556) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16846250155) (lf 8560226080294565445652) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321394720901) (lf 3252619) (lf 86321394720901) (lf 86321394720901)) (node (lf 1053937981860438154) (lf 9298276037806919712880) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 64327135158341) (lf 6936642379230459625480) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389599349) (lf 9002857878166480322602) (lf 8389599349) (lf 8389599349))) (node (node (lf 1946329107) (lf 9297978754052024352796) (lf 1946329107) (lf 1946329107)) (node (lf 7852236851) (lf 122605479002132) (lf 7852236851) (lf 7852236851)) (node (lf 138003407855819) (lf 8117450172732132589576) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 134148204101680) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127537679366701088780) (lf 8855392013067104190508) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107757) (lf 122607492284464) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 891789699281633292) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 8117450201319434911804) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4765048839) (lf 3457353) (lf 4765048839) (lf 4765048839)) (node (lf 96218610196615) (lf 136353669906516) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125297806) (lf 122608700719172) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 936839987327270950) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745239183) (lf 3473791) (lf 11745239183) (lf 11745239183)) (node (lf 103915460059277) (lf 860288693024784392) (lf 103915460059277) (lf 103915460059277)) (node (lf 117112149942421) (lf 8560036922513145774088) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041812513980628) (lf 990889780730806320) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10256777044238822162438) (lf 123155772080156) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107957911) (lf 105013293449236) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057749) (lf 8560280116893024223240) (lf 68725987057749) (lf 68725987057749)) (node (lf 68726792364093) (lf 8560181060790966075442) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719763613) (lf 117659421818926) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564855) (lf 127550328660016) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 6936741465019331723284) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 9003056046445689634876) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9731907717) (lf 3424599) (lf 9731907717) (lf 9731907717)) (node (lf 57728185999399) (lf 116562057658446) (lf 57728185999399) (lf 57728185999399)) (node (lf 132505178595473) (lf 122609103372362) (lf 132505178595473) (lf 132505178595473)) (node (lf 111225898279995991999184976) (lf 7748515307749944885286) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 82209907429028706310520840) (lf 100065222246416) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 8781505959233624260750) (lf 1098983321566609416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248573974) (lf 891787497708060680) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 936852081955274800) (lf 2039929) (lf 2039929))) (node (node (lf 12416458901) (lf 131952670539816) (lf 12416458901) (lf 12416458901)) (node (lf 16711622839) (lf 909832139229970470) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232520860) (lf 765688909715030028) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056891) (lf 846777892263657528) (lf 1056891) (lf 1056891))) (node (node (lf 188431) (lf 9298167915131978907694) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 1004423675128807474) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 7231925398996240449556) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522845) (lf 1044942872938086468) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3178801) (lf 1106053) (lf 1106053)) (node (lf 6509830173) (lf 117660227125306) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 122607895412792) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449384) (lf 7305793440084505690132) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (node (lf 10994736874783114616842) (lf 136354475212896) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 120410953375891) (lf 630578717843881992) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662515) (lf 6936804527508742930474) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570453523) (lf 131951059927056) (lf 5570453523) (lf 5570453523)) (node (lf 133603213631667) (lf 1004418175020449804) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 9002839845076273135624) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712114361) (lf 990906273405468720) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698111115) (lf 7822257251347178405932) (lf 14698111115) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 1004406082405629994) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101304993) (lf 7231970430594467725324) (lf 15101304993) (lf 15101304993)) (node (lf 1827007) (lf 9002947957855609290808) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1122437) (lf 3506491) (lf 1122437) (lf 1122437)) (node (lf 15302230148) (lf 2064508) (lf 15302230148) (lf 15302230148)) (node (lf 114912858300615) (lf 1099000917242314812) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930605) (lf 9002956945263654748180) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538393350187) (lf 122608700391487) (lf 33538393350187) (lf 33538393350187)) (node (lf 51132995510293) (lf 8559955857719852957704) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582389332) (lf 882798992701292586) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537312403) (lf 113260167282716) (lf 10537312403) (lf 10537312403)) (node (lf 7852204053) (lf 1004403881905946644) (lf 7852204053) (lf 7852204053)) (node (lf 9224371956933029675210) (lf 7674737322161552801800) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 9002839868166017318962) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736230924) (lf 6863008546213539004462) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 122608163455024) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315726437) (lf 9002956940865608237068) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 7674737350748855124028) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3293515) (lf 13355786375) (lf 13355786375)) (node (lf 100617059360903) (lf 136353804124246) (lf 100617059360903) (lf 100617059360903)) (node (lf 6510223439) (lf 1004417079401119814) (lf 6510223439) (lf 6510223439)) (node (lf 16175194287) (lf 8560090982201348735014) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 85771570872336) (lf 11745222791) (lf 11745222791)) (node (lf 26941189349415) (lf 882810539452432392) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832803989) (lf 6789167505832317108232) (lf 14832803989) (lf 14832803989)) (node (lf 8121147447) (lf 882806686598234160) (lf 8121147447) (lf 8121147447))) (node (node (lf 1761431) (lf 8043735265026314502172) (lf 1761431) (lf 1761431)) (node (lf 7010591510958326464662) (lf 860280998456541222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218715) (lf 1098953083654602760) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245757) (lf 9002947954557074407474) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121508719730829) (lf 136351119769646) (lf 121508719730829) (lf 121508719730829)) (node (lf 5704818693) (lf 14966161456) (lf 5704818693) (lf 5704818693)) (node (lf 7047274535) (lf 828743699055116308) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 8117459212916736180292) (lf 3375377) (lf 3375377)))) (node (node (node (lf 756683911430455428) (lf 3359067) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727649128457) (lf 136353267253326) (lf 57727649128457) (lf 57727649128457)) (node (lf 131955422773392) (lf 1044957723055947856) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507192074449) (lf 8560199068592405823526) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 79724190736521) (lf 102264245534736) (lf 79724190736521) (lf 79724190736521)) (node (lf 26941189333009) (lf 860278797688422412) (lf 26941189333009) (lf 26941189333009)) (node (lf 16577650887) (lf 1044909887320358920) (lf 16577650887) (lf 16577650887)) (node (lf 66528306077753) (lf 103361341259824) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319049) (lf 116559507521576) (lf 1319049) (lf 1319049)) (node (lf 33539064487979) (lf 945860936248999974) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 882782497342357516) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 7748515317645549535288) (lf 1007727) (lf 1007727))) (node (node (lf 1319063) (lf 113261912113206) (lf 1319063) (lf 1319063)) (node (lf 117661570228358) (lf 122607492759602) (lf 117661570228358) (lf 117661570228358)) (node (lf 66528037642281) (lf 6936804515414115024916) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 936857581392625734) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1204359) (lf 1204359)) (node (lf 15100813469) (lf 136351925076026) (lf 15100813469) (lf 15100813469)) (node (lf 129207314800843) (lf 1004410481660166204) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 8560172037099036901396) (lf 7315742795) (lf 7315742795))) (node (node (lf 80999653353768227677749252) (lf 3342701) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 138555109113976) (lf 129204361732267) (lf 129204361732267)) (node (lf 981902380739747986) (lf 7305541231908302716936) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16846315699) (lf 8117396148228301717546) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 9298086833846011674640) (lf 14161191059) (lf 14161191059)) (node (lf 133053390700723) (lf 122604942622732) (lf 133053390700723) (lf 133053390700723)) (node (lf 104576584825608357357961242) (lf 7674692286165279014920) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812360888) (lf 990907372917112880) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537051025421) (lf 136350985551916) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227823600260169882) (lf 1004413778987139114) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 846753703007846412) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 8560280143281303289912) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 30239724199943) (lf 123159127523406) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858267791) (lf 1004413780731969604) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788193594314407980) (lf 9003056024455457079316) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 774704907278172292) (lf 3187075) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59927477723179) (lf 1004384089891045384) (lf 59927477723179) (lf 59927477723179)) (node (lf 12544308438262509879316) (lf 747672308155727880) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104933028069) (lf 936842188229836842) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295474325) (lf 123155772080156) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 1004410478975811604) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 9002902895471056437256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 846774593728774194) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386186381) (lf 8855256906177794457646) (lf 103914386186381) (lf 103914386186381)) (node (lf 138551150198940) (lf 122608834625584) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315693637) (lf 1098955282677858316) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 8560199080687033729084) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 3457359) (lf 13355901063) (lf 13355901063)) (node (lf 1035923583082487942) (lf 136354072559706) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 53331750412305) (lf 1044957722384859206) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911023) (lf 7674674288259443916838) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 8855193839290336739344) (lf 1187857) (lf 1187857)) (node (lf 96218744414351) (lf 1004413776705437704) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206597) (lf 7674611221371986198536) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130775) (lf 945857082320945200) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642887) (lf 6862972514117985091624) (lf 14429642887) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 860288695038050342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 9002677717688710758412) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224522429) (lf 1098976173398786098) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8117414157133615939724) (lf 138550143057966) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15302434948) (lf 1004403883919212594) (lf 15302434948) (lf 15302434948)) (node (lf 16577798375) (lf 909808493555744788) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 8560226106682844512324) (lf 3178773) (lf 3178773)))) (node (node (node (lf 5033271307) (lf 3375457) (lf 5033271307) (lf 5033271307)) (node (lf 11342766217) (lf 123159530176596) (lf 11342766217) (lf 11342766217)) (node (lf 1728595) (lf 1099000918718709842) (lf 1728595) (lf 1728595)) (node (lf 132507124957392) (lf 8560280133385698639910) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 114908697043081) (lf 116557896908816) (lf 114908697043081) (lf 114908697043081)) (node (lf 62125695672361) (lf 122604942131212) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101255893) (lf 7305712368694143107080) (lf 15101255893) (lf 15101255893)) (node (lf 13872496543863466164280) (lf 945863679390810160) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 9150539916047970631720) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 1044940128051331110) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843423) (lf 1044912086343614476) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 9002893914660080746552) (lf 2105583) (lf 2105583))) (node (node (lf 1269911) (lf 123157516910646) (lf 1269911) (lf 1269911)) (node (lf 5436399685) (lf 882810542673657912) (lf 5436399685) (lf 5436399685)) (node (lf 136905372803303) (lf 7748461254658811691028) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309863) (lf 1044943972449714246) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 872488965) (lf 3359031) (lf 872488965) (lf 872488965)) (node (lf 11611218053) (lf 136351925076026) (lf 11611218053) (lf 11611218053)) (node (lf 128657491869899) (lf 1004418178241675324) (lf 128657491869899) (lf 128657491869899)) (node (lf 7181262891) (lf 8560181044298291658772) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887652997286160605188) (lf 3457393) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 102816082649227) (lf 8855401042256591503444) (lf 102816082649227) (lf 102816082649227)) (node (lf 1744981) (lf 6272559592575707807752) (lf 1744981) (lf 1744981)) (node (lf 66528306159701) (lf 7231970447087142141994) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14161240211) (lf 94568469331996) (lf 14161240211) (lf 14161240211)) (node (lf 4094107699) (lf 1004393986301149204) (lf 4094107699) (lf 4094107699)) (node (lf 121510733439131) (lf 9002857859474782650376) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 120953527566384) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237020685) (lf 123156845821996) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107771) (lf 122606955888682) (lf 8389107771) (lf 8389107771)) (node (lf 1892581) (lf 8560172032700990390284) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 9003056044246666379320) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 10847144907794660253702) (lf 117661971955796) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 131405532717199) (lf 1004423676336767044) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211047) (lf 8560054953404329705510) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301739535) (lf 3359103) (lf 5301739535) (lf 5301739535)) (node (lf 59926672416781) (lf 105012487651336) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916693) (lf 7231871349203642138632) (lf 14295916693) (lf 14295916693)) (node (lf 9298276040563618513108) (lf 828760191729549360) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3691175955) (lf 113260167282716) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407855638) (lf 1004418175557320724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 9002947931467330224136) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889492573) (lf 8560172053591711318066) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 103914654638229) (lf 8855274920576303972398) (lf 103914654638229) (lf 103914654638229)) (node (lf 516155) (lf 122609505796144) (lf 516155) (lf 516155)) (node (lf 1908965) (lf 7748380189865518874644) (lf 1908965) (lf 1908965)) (node (lf 3350935) (lf 9002956967253887303740) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751602697) (lf 3277139) (lf 2751602697) (lf 2751602697)) (node (lf 31339370061863) (lf 138553498501216) (lf 31339370061863) (lf 31339370061863)) (node (lf 7583965201) (lf 1004418179181199434) (lf 7583965201) (lf 7583965201)) (node (lf 62129722695761) (lf 9002839861568947552294) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44533509398541) (lf 7895990169053459496976) (lf 44533509398541) (lf 44533509398541)) (node (lf 855780147877691534) (lf 1044940126038065160) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002017000365523092) (lf 801715503818473480) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 1098979471933243440) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237141) (lf 102265856147496) (lf 1237141) (lf 1237141)) (node (lf 66524279136297) (lf 882810541465698342) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053717661) (lf 8560036924712169029644) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345000124) (lf 7674692312553558081592) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270359) (lf 8855419035764380090414) (lf 270359) (lf 270359)) (node (lf 5839118407) (lf 882810542271004722) (lf 5839118407) (lf 5839118407)) (node (lf 16040911015) (lf 1044916484390125588) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 8560235113882099269700) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11476770955) (lf 3490145) (lf 11476770955) (lf 11476770955)) (node (lf 128104447402121) (lf 119861129461846) (lf 128104447402121) (lf 128104447402121)) (node (lf 63228026216531) (lf 1099000919389798492) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 846770192460939306) (lf 1990771) (lf 1990771))) (node (node (lf 7674566190327676371080) (lf 131951059927056) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11216124826914795126824) (lf 1004403881369075724) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1843415) (lf 6936804508817045258248) (lf 1843415) (lf 1843415)) (node (lf 16712130805) (lf 1098986069003108400) (lf 16712130805) (lf 16712130805))) (node (node (lf 6107389979) (lf 9298275998224501112872) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648923) (lf 1098983323579875366) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 6936804511016068513804) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 891813888537444408) (lf 2056431) (lf 2056431))) (node (node (lf 1237135) (lf 116560447045686) (lf 1237135) (lf 1237135)) (node (lf 5436399625) (lf 1004413779926663224) (lf 5436399625) (lf 5436399625)) (node (lf 132506789388457) (lf 7231970434992514236436) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195179) (lf 1098992666073202768) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 90119) (lf 3408175) (lf 1099005860212736104) (lf 90119)) (node (lf 8191210140627507527822) (lf 1523770) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047094281) (lf 1004423675531460664) (lf 7047094281) (lf 7047094281)) (node (lf 1080992019110461608) (lf 8560136008302017871892) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624369291) (lf 3228003) (lf 13624369291) (lf 13624369291)) (node (lf 1044936279962468488) (lf 136354072559706) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 120410819158163) (lf 134153237332076) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577896691) (lf 93465736511530) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 117657408552976) (lf 1204243) (lf 1204243)) (node (lf 3691405331) (lf 1004411577950584844) (lf 3691405331) (lf 3691405331)) (node (lf 2040033) (lf 8117396129536604045320) (lf 2040033) (lf 2040033)) (node (lf 17249018101) (lf 1098987168514752560) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550627475) (lf 100067101294636) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109995) (lf 860288695306485802) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450596896) (lf 8560117989505461846028) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2023615) (lf 8117504242315940200504) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 4630683653) (lf 4630683653)) (node (lf 15302230184) (lf 1835104) (lf 15302230184) (lf 15302230184)) (node (lf 1695823) (lf 105015977803836) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 936830093601931284) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743109) (lf 3375481) (lf 95117487743109) (lf 95117487743109)) (node (lf 1053944578930204810) (lf 122604942254092) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 46734814781461) (lf 7231790284410349322248) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131109) (lf 7305793452179133595690) (lf 8121131109) (lf 8121131109))) (node (node (lf 1946329093) (lf 102265050841116) (lf 1946329093) (lf 1946329093)) (node (lf 7852154901) (lf 860285395295158292) (lf 7852154901) (lf 7852154901)) (node (lf 120410684874907) (lf 8560172030501967134728) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 6936804531906789441586) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280084) (lf 9150539918246993887276) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107741) (lf 105015708942384) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 9002920912068589207564) (lf 1990891) (lf 1990891)) (node (lf 17249018081) (lf 8560172059089269456956) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 9597689991) (lf 9597689991)) (node (lf 127005338443943) (lf 138552693194836) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125265038) (lf 1098986074036666436) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194347) (lf 945847186716229670) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892722831) (lf 3506559) (lf 13892722831) (lf 13892722831)) (node (lf 12684992653) (lf 1004403881100640264) (lf 12684992653) (lf 12684992653)) (node (lf 134704470319253) (lf 747672312182259720) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135043461982748884) (lf 1044932977064558640) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1237139) (lf 131951865233436) (lf 1237139) (lf 1237139)) (node (lf 135802102669491) (lf 122605479493652) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555767837) (lf 9003001974662858768392) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658288700) (lf 9002902918560800620594) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386137229) (lf 119858445107246) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564847) (lf 127556167467056) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 7231889370199221420052) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 1098981670956924988) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92918464454789) (lf 3473751) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112241161) (lf 119860592590926) (lf 57727112241161) (lf 57727112241161)) (node (lf 132506252353681) (lf 1099000918181838922) (lf 132506252353681) (lf 132506252353681)) (node (lf 111225344864161882050265136) (lf 8560172046994641551398) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 82209907429036952849072140) (lf 100065222246416) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 26941189365801) (lf 1099000913752653832) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134471) (lf 936823494652854280) (lf 14430134471) (lf 14430134471)) (node (lf 66528440393833) (lf 945859281344233520) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319061) (lf 136350717116456) (lf 1319061) (lf 1319061)) (node (lf 16711622825) (lf 1004413778718703654) (lf 16711622825) (lf 16711622825)) (node (lf 1135028616763703452) (lf 9002776796880513089548) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056887) (lf 9002857885863061717048) (lf 1056887) (lf 1056887))) (node (node (lf 778263) (lf 9298239972726016966702) (lf 778263) (lf 778263)) (node (lf 118211393151111) (lf 1044940128856637490) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908841) (lf 7674647256766074994708) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 9003056050843736145988) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 1138821) (lf 1138821)) (node (lf 6509830161) (lf 119859250413626) (lf 6509830161) (lf 6509830161)) (node (lf 58829979639883) (lf 1098983324787834936) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 7674728321559367811092) (lf 1925227) (lf 1925227))) (node (node (lf 15944059559947) (lf 3178861) (lf 15944059559947) (lf 15944059559947)) (node (lf 10994736881380184383498) (lf 138553498501216) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 133605092909203) (lf 6789032397843495747592) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 7231952432688632627242) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 136349106503696) (lf 10134659219) (lf 10134659219)) (node (lf 133602945163411) (lf 1004423672578670604) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626206978131) (lf 7231970428395444469768) (lf 67626206978131) (lf 67626206978131)) (node (lf 17249018089) (lf 1044949469739221040) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698373275) (lf 1409068) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 882810541734133802) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248821457) (lf 7305757406889440149516) (lf 17248821457) (lf 17248821457)) (node (lf 9445859000902036996286) (lf 8117513249515194957880) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 116562057658446) (lf 1368103) (lf 1368103)) (node (lf 131405666967755) (lf 891820491177246788) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314408036) (lf 8560280123490093989908) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 702640716170477700) (lf 3473785) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941055131661) (lf 122610311200831) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327672045589) (lf 666607518889443336) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 9002893906963499352106) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14295408787) (lf 116558702215196) (lf 14295408787) (lf 14295408787)) (node (lf 7852236821) (lf 860290892853379092) (lf 7852236821) (lf 7852236821)) (node (lf 8191345281055680184474) (lf 8117459179931387346952) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 7231970451485188653106) (lf 16846250203) (lf 16846250203))) (node (node (lf 86322065875085) (lf 100067235512366) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100905906333) (lf 107764957872176) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852597349) (lf 9003001976861882023948) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 8560181066288524214332) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 11208351879) (lf 11208351879)) (node (lf 127005875364007) (lf 138552827412566) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583965263) (lf 1004418178912763974) (lf 7583965263) (lf 7583965263)) (node (lf 16040943823) (lf 9002812839971183280166) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 6420223621556246741008) (lf 13892706439) (lf 13892706439)) (node (lf 61026049810471) (lf 1004410478170505224) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443416773) (lf 6936741458422261956616) (lf 16443416773) (lf 16443416773)) (node (lf 7986667575) (lf 891813885987192880) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 8265123215508996046876) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 105014500917286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890977949) (lf 666609713886167052) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067049149) (lf 8560280139982768406578) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6936696433977169445004) (lf 138550143057966) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1459221260487139332) (lf 134153237332016) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7986798631) (lf 846758097833033748) (lf 7986798631) (lf 7986798631)) (node (lf 3408145) (lf 8560181070686570725444) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1138699) (lf 3391835) (lf 1138699) (lf 1138699)) (node (lf 57728185999369) (lf 138552290541646) (lf 57728185999369) (lf 57728185999369)) (node (lf 1080987069898670224) (lf 1004423677276291154) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419314385) (lf 8560226090190170095654) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114908697059469) (lf 102264245534736) (lf 114908697059469) (lf 114908697059469)) (node (lf 62125695688745) (lf 1004393985764278284) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430036119) (lf 74774038839304) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515496) (lf 1098981670956531760) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1515681) (lf 123156577386536) (lf 1515681) (lf 1515681)) (node (lf 67623924949035) (lf 1004418176765280294) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 891789696731316236) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 8117450199120411656248) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319055) (lf 116560447045686) (lf 1319055) (lf 1319055)) (node (lf 126457663250566) (lf 1099000916571226162) (lf 126457663250566) (lf 126457663250566)) (node (lf 7584161833) (lf 7231952420594004721684) (lf 7584161833) (lf 7584161833)) (node (lf 3162407) (lf 9002947965552190685254) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 1204363) (lf 1204363)) (node (lf 1319057) (lf 138550948364346) (lf 1319057) (lf 1319057)) (node (lf 120410416439435) (lf 891817742196850748) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 882786898073387028) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887652990688889487364) (lf 3285391) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102815948431499) (lf 8855392031758801862734) (lf 102815948431499) (lf 102815948431499)) (node (lf 1089988771796639890) (lf 8559919828922833928200) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16309182643) (lf 8560118005998136262698) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 8855391997673941401616) (lf 12013723795) (lf 12013723795)) (node (lf 133053122240658) (lf 1098983321835044876) (lf 133053122240658) (lf 133053122240658)) (node (lf 104576584825608357357895706) (lf 8117414143935113560072) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 1044950569250865200) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477261) (lf 138550008840236) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548349) (lf 1004423674591936554) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 9002857861673805905932) (lf 876647) (lf 876647)) (node (lf 8658067553) (lf 990893080339775544) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1220741) (lf 3195205) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 131955220676686) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967695) (lf 1004417079266902084) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788191944845590572) (lf 1098959680724369428) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 774704907479523460) (lf 3219847) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 59926403964941) (lf 860278797419986952) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832804051) (lf 6567788562548890320904) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028053) (lf 1044928579286925354) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295408773) (lf 131951865233436) (lf 14295408773) (lf 14295408773)) (node (lf 31339772796967) (lf 1004411578487455764) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 9002920909869565952008) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 9002857882564526833714) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230797) (lf 102266258800686) (lf 121506572230797) (lf 121506572230797)) (node (lf 1135011022429847708) (lf 111063492804656) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7852564549) (lf 747678905225494548) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 8560226102284798001212) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981128999046) (lf 138553095848026) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 62127843434513) (lf 122608834936902) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040714415) (lf 8117396146029278461990) (lf 16040714415) (lf 16040714415))) (node (node (lf 9346855575561) (lf 94567664025616) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384971431) (lf 1004417075240370184) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330671253) (lf 8560054936911655288840) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 990893079265738800) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429905047) (lf 95668786282536) (lf 14429905047) (lf 14429905047)) (node (lf 1515577) (lf 1004403883113906214) (lf 1515577) (lf 1515577)) (node (lf 139103322218709) (lf 747674507178983436) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664395965) (lf 7231970454783723536440) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414155484147122316) (lf 8265069182209072152622) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125358554259588) (lf 860290894866645042) (lf 125358554259588) (lf 125358554259588)) (node (lf 15638257863) (lf 936830091722620948) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 936856481880997956) (lf 3277077) (lf 3277077)))) (node (node (node (lf 5033517067) (lf 3408225) (lf 5033517067) (lf 5033517067)) (node (lf 15637749927) (lf 131955623329876) (lf 15637749927) (lf 15637749927)) (node (lf 50033618231379) (lf 1044957723861254236) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541456) (lf 1044926380263669798) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 114909770817677) (lf 117657408552976) (lf 114909770817677) (lf 114909770817677)) (node (lf 62125695672337) (lf 860285394758287372) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711868629) (lf 8560090965708674318344) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710259417144) (lf 990899676335603760) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946378259) (lf 9298113868637915480104) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550665754) (lf 1044957720237375526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 76973062094860) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 7674737348549831868472) (lf 2105567) (lf 2105567))) (node (node (lf 1269903) (lf 131953610063926) (lf 1269903) (lf 1269903)) (node (lf 7047012421) (lf 1004410481391730744) (lf 7047012421) (lf 7047012421)) (node (lf 132506789404841) (lf 8117396136133673811988) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326247) (lf 9003056051943247773766) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1409359877) (lf 3408183) (lf 1409359877) (lf 1409359877)) (node (lf 15369347241) (lf 1687630) (lf 15369347241) (lf 15369347241)) (node (lf 119860593516682) (lf 990896933999181884) (lf 119860593516682) (lf 119860593516682)) (node (lf 16040943819) (lf 9002902902068126203924) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720907) (lf 3482023) (lf 86321394720907) (lf 86321394720907)) (node (lf 129205167055019) (lf 9150593984532266614870) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995625029) (lf 666607514862911496) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131123) (lf 7674692304856976687146) (lf 8121131123) (lf 8121131123))) (node (node (lf 14161436819) (lf 94568469331996) (lf 14161436819) (lf 14161436819)) (node (lf 3825623061) (lf 860280997248581652) (lf 3825623061) (lf 3825623061)) (node (lf 138003542139083) (lf 7305793433487435923464) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255266875) (lf 1098999263142838320) (lf 8255266875) (lf 8255266875))) (node (node (lf 51131384569877) (lf 131952938975276) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860077) (lf 1098983323848310826) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925349) (lf 882782500026875916) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 1098979471933669432) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 2617319431) (lf 2617319431)) (node (lf 10847144912192706764806) (lf 119860995244116) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 131405532684431) (lf 1044942878508122180) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 828753594659766310) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 3383707) (lf 5301985295) (lf 5301985295)) (node (lf 59927477723149) (lf 122604673695752) (lf 59927477723149) (lf 59927477723149)) (node (lf 134705007206611) (lf 7453232278088559411208) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982863588) (lf 846774590507466800) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838659603) (lf 116558702215196) (lf 5838659603) (lf 5838659603)) (node (lf 93696104730989123407757334) (lf 1004423673115541524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605909) (lf 8117513223126915891208) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 882803390747803698) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506840682645) (lf 1425454) (lf 121506840682645) (lf 121506840682645)) (node (lf 516151) (lf 122609640030256) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 8560036929110215540756) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 8560280145480326545468) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061023700435124228) (lf 3424597) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786663433) (lf 136355548954736) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192721) (lf 1004423676739420234) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695729) (lf 7231970444888118886438) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44533509398537) (lf 8043564121643404345360) (lf 44533509398537) (lf 44533509398537)) (node (lf 1071961176664260774) (lf 1044957718224109576) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 828737101985349640) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 882808885621522480) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237129) (lf 1376296) (lf 1237129) (lf 1237129)) (node (lf 8120639529) (lf 1004410480183771174) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232520916) (lf 765688905688498188) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1153060609606779068) (lf 7748479288848530505784) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270351) (lf 9298140893534214635566) (lf 270351) (lf 270351)) (node (lf 5302181895) (lf 1004410480989077554) (lf 5302181895) (lf 5302181895)) (node (lf 16577781959) (lf 81371108605972) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 9002956971651933814852) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 12416524425) (lf 123159664394326) (lf 12416524425) (lf 12416524425)) (node (lf 50033618214931) (lf 127556167499880) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679251) (lf 882798990016774186) (lf 7852679251) (lf 7852679251))) (node (node (lf 936828446616682632) (lf 136349106503696) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 91882494582086001678942224) (lf 860290892316508172) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 2040023) (lf 7231952413996934955016) (lf 2040023) (lf 2040023)) (node (lf 16712130793) (lf 936857579513495600) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537361555) (lf 6715398563727063498796) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393267) (lf 1099000915765919782) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450695248) (lf 7231952416195958210572) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2056415) (lf 9002902921859335503928) (lf 2056415) (lf 2056415))) (node (node (lf 1564823) (lf 123157516910646) (lf 1564823) (lf 1564823)) (node (lf 7047012361) (lf 936853738202202168) (lf 7047012361) (lf 7047012361)) (node (lf 136904835899561) (lf 7305757411287486660628) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244331) (lf 8560280157574954451026) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155659) (lf 3457327) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 113262180548666) (lf 1318945) (lf 1318945)) (node (lf 1477237857751449668) (lf 1044940129259290680) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 1117020816129425576) (lf 846758101054357524) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13624500363) (lf 3309923) (lf 13624500363) (lf 13624500363)) (node (lf 1400875) (lf 138553095848026) (lf 1400875) (lf 1400875)) (node (lf 133604958691475) (lf 134155384815724) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846332147) (lf 1098971775351783466) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 119856431841296) (lf 3422724115) (lf 3422724115)) (node (lf 3959840787) (lf 1004413776973873164) (lf 3959840787) (lf 3959840787)) (node (lf 136354475983060) (lf 8560117987306438590472) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712114409) (lf 936859778536783920) (lf 16712114409) (lf 16712114409))) (node (node (lf 14698111123) (lf 7822239236948668891180) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109979) (lf 1004403883382341674) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101305041) (lf 828739304498331660) (lf 15101305041) (lf 15101305041)) (node (lf 1958111) (lf 8560226100085774745656) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 9463472261) (lf 9463472261)) (node (lf 125355869667460) (lf 1966192) (lf 125355869667460) (lf 125355869667460)) (node (lf 100949364644900102929465358) (lf 122608163848252) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1126030764498567338) (lf 9002947938064399990804) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 95118293082253) (lf 3408249) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053944579064422538) (lf 122605479125012) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327135158293) (lf 7305577260705321746440) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121131093) (lf 7674728333653995716650) (lf 8121131093) (lf 8121131093))) (node (node (lf 5704491029) (lf 9297996768450533867548) (lf 5704491029) (lf 5704491029)) (node (lf 4094107669) (lf 1004400583371014164) (lf 4094107669) (lf 4094107669)) (node (lf 138003407855771) (lf 882780301003620360) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980598971) (lf 7231952437086679138354) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280076) (lf 9298113870836938735660) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399599773) (lf 122607894986800) (lf 103916399599773) (lf 103916399599773)) (node (lf 133056612319460) (lf 8560226075896518934540) (lf 133056612319460) (lf 133056612319460)) (node (lf 17248952545) (lf 882808888305942588) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10134560903) (lf 3244363) (lf 10134560903) (lf 10134560903)) (node (lf 100616656707719) (lf 123159664394326) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092016033906830) (lf 1099000917779185732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 1044926379994775590) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 3539327) (lf 11745222795) (lf 11745222795)) (node (lf 103365704237196) (lf 860290892048072712) (lf 103365704237196) (lf 103365704237196)) (node (lf 14832804037) (lf 9002758780282980319240) (lf 14832804037) (lf 14832804037)) (node (lf 2023543) (lf 1098976173398310960) (lf 2023543) (lf 2023543))) (node (node (lf 1237127) (lf 138548935098396) (lf 1237127) (lf 1237127)) (node (lf 100617327796375) (lf 1098983322371915796) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 1044909887589253128) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 9002920932959310135346) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572181645) (lf 123156980039726) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 127550328922160) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 8560054943508725055508) (lf 7986815079) (lf 7986815079)) (node (lf 3293453) (lf 7674737355146901635140) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11342520453) (lf 3490135) (lf 11342520453) (lf 11342520453)) (node (lf 31339370061833) (lf 123159127523406) (lf 31339370061833) (lf 31339370061833)) (node (lf 131956429430990) (lf 1004418179583852624) (lf 131956429430990) (lf 131956429430990)) (node (lf 111225898279995991730552880) (lf 9002893904764476096550) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849072136) (lf 8264961079325340647440) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 26941189365777) (lf 860268902083624972) (lf 26941189365777) (lf 26941189365777)) (node (lf 16577650899) (lf 945830694041813000) (lf 16577650899) (lf 16577650899)) (node (lf 66528440295481) (lf 990895278289027120) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1220745) (lf 138549740404776) (lf 1220745) (lf 1220745)) (node (lf 136351858475176) (lf 936853736994242598) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232471708) (lf 828739301008605196) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1056879) (lf 7305793459875714990136) (lf 1056879) (lf 1056879))) (node (node (lf 86441664369572614215221262) (lf 102266795671606) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486173319) (lf 1044957721042681906) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584161895) (lf 8560090972305744085012) (lf 7584161895) (lf 7584161895)) (node (lf 3440927) (lf 1098986069003436100) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 1204357) (lf 1204357)) (node (lf 1319069) (lf 123157785346106) (lf 1319069) (lf 1319069)) (node (lf 1486246156383641610) (lf 1099000916973879352) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 7449976939) (lf 7748515297854340235284) (lf 7449976939) (lf 7449976939))) (node (node (lf 15944059559941) (lf 3244397) (lf 15944059559941) (lf 15944059559941)) (node (lf 102816082665643) (lf 136355548954736) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605361344659) (lf 6936606350433440595976) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880243) (lf 7674674290458467172394) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 138548129792016) (lf 10403094675) (lf 10403094675)) (node (lf 133603213598867) (lf 1044940126306500620) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626206978123) (lf 7305757404690416893960) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249018041) (lf 114356457701424) (lf 17249018041) (lf 17249018041))) (node (node (lf 8043618171440365453450) (lf 116559775957036) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 1004410480452206634) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101206689) (lf 7674692288364302270476) (lf 15101206689) (lf 15101206689)) (node (lf 2105473) (lf 8560235107285029503032) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 30239724216359) (lf 117661569302606) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912858300559) (lf 1004411581708681284) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016824881924623630630956) (lf 9003001981259928535060) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 774698310208405636) (lf 3506553) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926672416811) (lf 860264503768612872) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327135043605) (lf 9002677715489687502856) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320661) (lf 7674737340853250474026) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117108525670547) (lf 117658213859356) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387172460931514418) (lf 1004406080929234964) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 9224371956933029675162) (lf 8560181037701221892104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 7305757427780161077298) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186389) (lf 7822239238048180518958) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916332482716) (lf 122608700391472) (lf 103916332482716) (lf 103916332482716)) (node (lf 7047258181) (lf 1044912086612508684) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 891816087560699964) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 13355835527) (lf 13355835527)) (node (lf 819750800968704134) (lf 123159932829786) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5436465169) (lf 1004423676470984774) (lf 5436465169) (lf 5436465169)) (node (lf 16040943791) (lf 6936804525309719674918) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892968591) (lf 92368640737296) (lf 13892968591) (lf 13892968591)) (node (lf 91277957943850287122169870) (lf 891817738707189768) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295802005) (lf 7231889363602151653384) (lf 14295802005) (lf 14295802005)) (node (lf 16712130803) (lf 909828284765110320) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642899) (lf 9298167905236374257692) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 860285396503117862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766869) (lf 7231790286609372577804) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719069) (lf 1044932977333436466) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117288054694580748428) (lf 113261375242286) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15302557893) (lf 134155384815664) (lf 15302557893) (lf 15302557893)) (node (lf 6912794663) (lf 882786895388868628) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 891820485607211076) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006739467) (lf 3490139) (lf 1006739467) (lf 1006739467)) (node (lf 10920940896786848227336) (lf 117661971955796) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1080987069898670224) (lf 1044957723190165586) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1153054011731804368) (lf 8560235097389424853030) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 114908697059465) (lf 1179664) (lf 114908697059465) (lf 114908697059465)) (node (lf 62125695688721) (lf 1004396184787566604) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116066455) (lf 1098953083654111240) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950943288) (lf 891820483057057840) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1515657) (lf 131952670539816) (lf 1515657) (lf 1515657)) (node (lf 67623924949019) (lf 990896932522786854) (lf 67623924949019) (lf 67623924949019)) (node (lf 778327) (lf 936825693676109836) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 8560172056890246201400) (lf 2105595) (lf 2105595))) (node (node (lf 1564833) (lf 117659958689846) (lf 1564833) (lf 1564833)) (node (lf 126458200121478) (lf 860290895269298232) (lf 126458200121478) (lf 126458200121478)) (node (lf 8121032745) (lf 7305739396888977145876) (lf 8121032745) (lf 8121032745)) (node (lf 3211559) (lf 8560280150977884684358) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 80273610948740) (lf 3424565) (lf 80273610948740) (lf 80273610948740)) (node (lf 1843361) (lf 116560715481146) (lf 1843361) (lf 1843361)) (node (lf 129206509461643) (lf 1004411581171810364) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449960523) (lf 9002893894868871446548) (lf 7449960523) (lf 7449960523))) (node (node (lf 9887652997286160605194) (lf 3375473) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 129205167038635) (lf 8265105228598277226574) (lf 129205167038635) (lf 129205167038635)) (node (lf 1089990970819895442) (lf 630578721870413832) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9224480056519836713138) (lf 828755797172748330) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 92369446043676) (lf 14161207443) (lf 14161207443)) (node (lf 133053390676114) (lf 1099000914021089292) (lf 133053390676114) (lf 133053390676114)) (node (lf 121510733439179) (lf 8560136001704948105224) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615731) (lf 1098993765584617520) (lf 8389615731) (lf 8389615731))) (node (node (lf 51131384602653) (lf 116559775957036) (lf 51131384602653) (lf 51131384602653)) (node (lf 4094124077) (lf 1044940128319766570) (lf 4094124077) (lf 4094124077)) (node (lf 942187) (lf 7305793435686459179020) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 9003002001051137835064) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 10846928735012546469894) (lf 136353267253326) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 131405532717255) (lf 945863686705791044) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314358828) (lf 6789167522324991524902) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 33538393350157) (lf 1004393985495842824) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916741) (lf 6789149491433807593480) (lf 14295916741) (lf 14295916741)) (node (lf 136905641205973) (lf 9003056036550084984874) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 954848892909928580) (lf 136349911810076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65424633258023) (lf 1004413777510744084) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817045) (lf 8560226073697495678984) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732084829) (lf 7305793456577180106802) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121508719730843) (lf 8043618181331607306286) (lf 121508719730843) (lf 121508719730843)) (node (lf 138551150084252) (lf 122609103093808) (lf 138551150084252) (lf 138551150084252)) (node (lf 16443580645) (lf 6936723450620822208532) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 936852083834486844) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 3162451) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981531652230) (lf 131956428636256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7584096337) (lf 1099000917913403462) (lf 7584096337) (lf 7584096337)) (node (lf 8855513644349823500462) (lf 8560118003799113007142) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 26939175837705) (lf 8855211853688846254096) (lf 26939175837705) (lf 26939175837705)) (node (lf 131403384971407) (lf 1004418174752014344) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206549) (lf 765686710691774472) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880279) (lf 1044936275599491120) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659209) (lf 8855220874082240544808) (lf 10134659209) (lf 10134659209)) (node (lf 3825655849) (lf 860290894061338662) (lf 3825655849) (lf 3825655849)) (node (lf 123709890928797) (lf 6789149493632830849036) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609606975708) (lf 7305757431078695960632) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8117414157133615890572) (lf 9150512897748741242926) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125358554259588) (lf 846774592856358962) (lf 125358554259588) (lf 125358554259588)) (node (lf 15638257831) (lf 945837291111579668) (lf 15638257831) (lf 15638257831)) (node (lf 3326229) (lf 9002947964452679057476) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9597722763) (lf 3440993) (lf 9597722763) (lf 9597722763)) (node (lf 101716168335497) (lf 136353669906516) (lf 101716168335497) (lf 101716168335497)) (node (lf 63227757764691) (lf 122610311331932) (lf 63227757764691) (lf 63227757764691)) (node (lf 1153054011731804368) (lf 9003056034351061729318) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 114909770817673) (lf 119856431841296) (lf 114909770817673) (lf 114909770817673)) (node (lf 62125695639569) (lf 1004400582834143244) (lf 62125695639569) (lf 62125695639569)) (node (lf 1761493) (lf 801715507710803976) (lf 1761493) (lf 1761493)) (node (lf 13872528070710125199416) (lf 1044942872669356080) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3959660571) (lf 9150666016837537234984) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 105014501408806) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 1098955282677366796) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 8117459206319666413624) (lf 2105535) (lf 2105535))) (node (node (lf 1564827) (lf 136351656640566) (lf 1564827) (lf 1564827)) (node (lf 4765294601) (lf 1004411580903374904) (lf 4765294601) (lf 4765294601)) (node (lf 136904835915945) (lf 8560117993903508357140) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522857) (lf 9003056054142271029322) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 15369314437) (lf 1736788) (lf 15369314437) (lf 15369314437)) (node (lf 128656686538890) (lf 1004423675799896124) (lf 128656686538890) (lf 128656686538890)) (node (lf 16040943787) (lf 8560199058696801173524) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743115) (lf 3506545) (lf 95117487743115) (lf 95117487743115)) (node (lf 837765199746654346) (lf 9298167939321234718810) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 64327672045651) (lf 6567707497755597504520) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389566579) (lf 8560136020396645777450) (lf 8389566579) (lf 8389566579))) (node (node (lf 7748434236364146507923) (lf 95667980976156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852204083) (lf 1004396185324437524) (lf 7852204083) (lf 7852204083)) (node (lf 121510733373595) (lf 7674728314962298044424) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 127550597431344) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569869) (lf 136350985551916) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 1099000916034355242) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 9002893890470824935436) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 7305793462074738245692) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764803079) (lf 3375433) (lf 4764803079) (lf 4764803079)) (node (lf 10847144912193109417990) (lf 123159530176596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8781650092566125297862) (lf 1044957722250641476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584210991) (lf 846767993437683750) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 3408255) (lf 9731956875) (lf 9731956875)) (node (lf 12684992683) (lf 860285394489851912) (lf 12684992683) (lf 12684992683)) (node (lf 121510330785941) (lf 7748380183268449107976) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982863572) (lf 882803388063301680) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3691175943) (lf 117658213859356) (lf 3691175943) (lf 3691175943)) (node (lf 93696104730988573316399126) (lf 1044940126843371540) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398294557) (lf 8560235080896750436360) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366077) (lf 9002893911361545863218) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914654638221) (lf 113261375242286) (lf 103914654638221) (lf 103914654638221)) (node (lf 516143) (lf 120959097602096) (lf 516143) (lf 516143)) (node (lf 2007269) (lf 9002758786880050085908) (lf 2007269) (lf 2007269)) (node (lf 3227913) (lf 9003002003250161090620) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9731907719) (lf 3359063) (lf 9731907719) (lf 9731907719)) (node (lf 57727649128487) (lf 138554572243056) (lf 57727649128487) (lf 57727649128487)) (node (lf 132506252353743) (lf 1044946177043005514) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722499121) (lf 7674692302657953431590) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44533509529617) (lf 8855220860888101011472) (lf 44533509529617) (lf 44533509529617)) (node (lf 1071961176664260750) (lf 105012488142856) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248672326) (lf 846751500763267080) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577650871) (lf 891816085010481200) (lf 16577650871) (lf 16577650871))) (node (node (lf 1515671) (lf 113260972589096) (lf 1515671) (lf 1515671)) (node (lf 12416639145) (lf 891817740720455718) (lf 12416639145) (lf 12416639145)) (node (lf 1008927827197329564) (lf 6789167508031340363788) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1139548161054572732) (lf 8117414170323392626744) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 221207) (lf 8855446057362144362542) (lf 221207) (lf 221207)) (node (lf 56630687948871) (lf 1004411580500721714) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 1098959680723877908) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 8560280149878373056580) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11476787339) (lf 3539297) (lf 11476787339) (lf 11476787339)) (node (lf 15637881001) (lf 131955757547606) (lf 15637881001) (lf 15637881001)) (node (lf 12470512453668972429395) (lf 127558314983528) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7852679219) (lf 936842186350526506) (lf 7852679219) (lf 7852679219))) (node (node (lf 936836693155233932) (lf 138548129792016) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11216124826914660876304) (lf 1004406080392364044) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16711950549) (lf 7305739390291907379208) (lf 16711950549) (lf 16711950549)) (node (lf 136905775456441) (lf 990900775847247920) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361547) (lf 6862972516317008347180) (lf 10537361547) (lf 10537361547)) (node (lf 103916399583387) (lf 105014769352746) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944728738600452128) (lf 7305739392490930634764) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2056383) (lf 7674755362948341383224) (lf 2056383) (lf 2056383))) (node (node (lf 1826967) (lf 8855392018564662329398) (lf 1826967) (lf 1826967)) (node (lf 7047094341) (lf 1004417078461595704) (lf 7047094341) (lf 7047094341)) (node (lf 136905372803241) (lf 7453331363877431509012) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309867) (lf 9003002015344788996178) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p37982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x175c860800b04a93f662538fd8a2db12bc2538fdaa2d7062c8b4c0bf04091f6e0bb856f22ca11d4435886d117a22e43ed8861034a076c27051678f3215148a687e3841621fc0d288310fc545960bd871f08ea144a8b1c21502e14586393838c834742940d145858ad616128afc02d07a945762bb85730a0d456e2eb8606a2b3191c32285a6a2af0f0c0a4834aa2ab05f400b5153841615142b587990b024546376914f90ee22a645588a8a29b15ac10585450b0145268a48a40a297345c64a819919554526524847514a1451e2eb8602a1bf170486f4fff9c5e3f842528ffea28b1dc43bc8756a2771a5489d514382fe02840e651418f3e1d62738cdbf1ce21294733513f969231cc2528c46a27b3bec6ef84a51e2d44ee08e8494a2731e7c84b91250b4d44de31285a6871f0f041c7513583d207cc0b851338c2a01c42cc828b111220064178800a26307c40ff8170a25f4484896c20f03e60742895c113092d44a60248254a24f15d42bb8490a24b177c2ed878ca2470a3c1c65121841e05c288fc2ef139544760898494a2371c9c1c751198c2a0acc84050978f3e425a88bc14906a1225e2ea83ec9007175c12845cd8cce225c40143378b9a1a0419b8599047a1eec444439187820e4288ac3c10e4e0e42889c18103a5444631280870549443e2ac8470a21b1e443518744a217084405380fe85c30f141704d938b7e08aa6b0d10b1ac635841578d929ac7401c1558d62a21735746b482b31ae93a8615b8ea0a2130b74883c6530c9e169a882c07105191fe615a87f8a20709c41a78256a203440466e80d91acd440606d80dd191943fe5418a910a722a226adc26b04ba356a87eccc519da097c6a350fb8f261d12720ce4104ca3bda87cc3c10d0e1a2c1c950498c36412487950f7804643ba87ac3c10d0e1a2c1c650f380ea0a32878c2c521cd43be2d983cc8ff316cc30a807100460a343fc83cc907721c441d50ed8b8200e411450eb8b7e1af2874c0310445439e018822aa1cb1d54871c4c90d7d438641e87d7905e1f5a86fc039044d34f669e8d450946348a86ec5a10b461cca86dc59d0b3e1cca815c5e12055436609381a48f9715bc4268853117a22743e5886501ca076c27150d78c7e0efc17780b9059d435606180fea1a715ac3cd845d0b051d8605380a10ec2013400b508780e2421a868c5b10e7e18d2867d0ad0f3a1e32866c5790aee0fc2855c2192155432e03a828aa1930a4414984208207266c3158a8c81fb040c0f680fca18f00d411450c585da236207dc0c501f53fee8628fd50b6a3fea862c5b10b663f5a861c11d09310cee1de833a906b1ef441a50c18b76089a85fc04f019e0fc285ec01720620c341a750bb858242e60188226a16f01f420e50b5917a200a859c56b0b06068c858c875215f22e43ee50ad8e461c842d350ab8186040205ac61d0cad02c6058800d016942a603e841ea14f188420d87290b4d42960f080e4a1471c942a9875c888715e40678442a14301f4210509f8aa60eb43af487b90fa21ea84ec02f021a005a84dc71f02f60dd284cc3c10e5e425e322878ca12b15d41e087310f19424e01b83d2a1231a5408e831483af1a142d386d10d8107560ea81e903ad42062cc90810c691ef645a87bca11f192c33a508d8e4e1e32845c79f0ead422639e8634a10f006c06c8094a10b166c1f650838b32420644688b3110141fe3098630a0fb185415a8630a0f71cfc0b1507986fe081283bc0f3015d41d631a9071906e223e451888e8ff341c43fc50738dbe05541a74845908a41c64598832a0df05840ab8204a0db16d401284af079941ae10581e70b021f9445e88728f9b039c45b88b90f991f5644a87d4a0d3211445987c0a0cf1be4381878ca0cb192433a506383da07ac170878106a1418632582e0a0bf206c45e88a4a0bb1c9429746798b76089231bc6010c671bf4386878c8b27014412a41638c6e164c319415982c6056410246738ce61dcc33c505b8c2618d282cc625010e107a086c10f021a081282bc2710445110e32a8442a0ab0f1416f500b8af219542234761835a06e40508205021a402a3afc75f0ede1d82805c0ad002e06b40dc900a8feb15e422147bb8f761fd2822d0450ff1414e3b686671176225e45e8896a0a322cc422504b91661fe2445c6152095216e0a582048f671ecc42d47af8f5e222a827c4cf07a141362e083d2a097223431a5049881e411e3db87fea08b22cc44650438c6a18c43c986668fdf22d43f750418b7a212a81fc5b907a5212e26c83d485b70f1416d47b78f6e212a81ec7ef116a1fea81dc4cf07a91fb645987ec8ffb228c3fe5039822612ec09b503790f21f3e44e87cea06b084405181cea067053c0a98016a06305440a68016a05f051c0a28016a05b1c940c1852ea057015412a46c582220c5235fc6c50b3e1afa814d02913ee0d5c4b2502986b20d744ac4ea185760ab47505027872e2822812c6610cbe3e62811c11120431a2c18a501f82fe060c210501d8eee1dd40d881bd04093ca680e901f1e520c8c7c5501f86520c6c7a5501d9e623d6c18f8fb8a03707b40fa81d2a033168c1858256a02f1ddc3b78295072140560888016a0234044809c457089a299a808ca8908b2242a807c7770eea4036026900b80a208121ebc03307ad40260178136a00f0af415c82b31ab9) (ReplayFast.packedGroup 6 0x1ec2938c77f0eb948561099214a4df1cbc14b8390a45b0f04916526d8052011c00b526b83ea0402934c02d07a1499e31287f4a4cb02fc07f5263831a0e3a930c59d0b4a1b0292fc5bf044949762ce82a2a4b70a549265259841e074a92bc2810ce547463d091d0a4ab083c0e652538f3e423a928c77b23b5493e0a584f0a49b0c2400b524b8b76181a924c28f2229491e143921782ee485a922c17d02fe005a90bc39f242d0d1e1a38314a487060488a524187b210a291fc7710ef21d7291ec099247718d491cc7c9112548de09581d0a46b1afc34b523384ea466a918c6d70f1948be3218426a45b1cac1c7922b8d1e1e32914c0350455489e80f8446a44b1edc3f3522380460262910c623054d487e3978390a43b00d40b8521b8a8e1e542c152198ef60e4290bc71b06ed48563d38590a42716f41ea485b8aee216a908c5e5230d483e4218878a41b04c40958016a4172214904c86309c5481e43d857ca40b030c8f2520380660f42900c2db05c2193c15251ff82ee069e0d391fda15e21d42bf51fba06e16128fcc069042a47948fbc1fb02e147d61498626a3e740c41a851f1817a10a28f7c7310a6505d60ba81a4a38f082c22e82f50122434c8e3887903c21f3c07251ed814a027c00b51eb8a6614c42418566a3d30f6c8f3c6cd0282138a8f2c06923c7085407c51e182920d3a8e0c63d2381477e01780ac861f1cac18751dd81820402187c185061e0e4a8edc28f20a9476605b82048a2b05ec28a51d78186442a8eac04904a5474e2eb8252a3a3084c2ac8590a39f060c29851cd8bc20fba8e3c20b238d1d9e1078133039d19a60c687310a61199633487670cc9472e0619054a39300ac11451c7a1a6471685881a6a387030c8d751c18176109a8dfc5b70c0d46f603e80b2a37718f41ed8428a37300ac88b51b782ba08128dac3db081146ce023806aa363030c14791af8c9641528d6c65520a946ae4268428a353030c03551a78baa181a8d2c2c521d1468e2dc83cea30b03a43efc7cf0fbd45ae4508874a2cb20ec3f3480190021fa2891c035222f16ec1145109910621ca023c045008e0812881c7b50fcd432e3248676a18b00ac11150bd8946373a859cc8b19da0ad466450979ae63c7c15a8e82a113031c16d50878c960b72835c82d10fd418e08e8695062d41260058013026d1d86017876085b30f1416c47db8a7e1f6a6b1d10304a5231e1e190bc918b15ac83548c38786445a460c3c5221122fe10590b2917b0adc6b145818f32160245cc5b1211122de1e09184916b15d48b548b38ada4592455c723212d228e03a9048913b0f14891487d85ee4312438c61b219521be15a9086906307bc83142cf877e0b3a2c1c56b0b050cf61de833c867f0ef419f4339877a0ce21b9c3bb06e50b461df82d08a2b15b428a44278ae2109a3f2c8310fc920b6418882c904720c44114819906220623fbc8310fed079e43e81e68fc321f43f0485590fa2152417c87d10dd1f4643e87d0828720bc0a14009905e00223e4c82f0f911ed643887b48f8f21c43e3489b913a226a429c89d10a5210e44e8842900f2274403485d9156217240bc8ab102d218e4558862908322ac42048a1917222da436c8b910d9209e45c8826902b22e440a4883917a220a3dcc8bd0f7121ae45e886a90bf22f442f484d917a2132412c8bd1049206e45e881a912b225445048479146211a407c8a3101d1f1645187c4901b22d440647eb91661faa3d5c8b30f55215e45988568edb230c3b648bb918e1db2444c8bf0ed9221e462876c910b23043b6488391761db22ccc8850b31220644185988fd722042cc47e9911216623f3c8870b31079e3f481e68fcb1fac0f347d98fce079a3dcc7e503cd050e3ec814280131ee400447b58f6a00223d8c7b100111eb63d680088f571eac00447dd841615ac2c1887511721f740bb81a5116e1c6c3a28873117a2094192837486e30eec1b8437587760dd21bbc3bb06ed144e2b6851289bf15bc26f44e18ade1382271c56f09c510a62b88428a34315ac2c0457d8ad615f22bfc56b0afd45c61399170a2df09d48b751618782458282ec57520b9446e1e0911aa1a7083486950f38c3643ca861c6952185467e0259084a1370eec84d5061878a41828cec03307a540ee2dc903aa05b154c8165057806a415a827c037209d0b761e282dc85c70f1417144478af2111a295c5750a5511062bc8440887f15e421f44458af211121a6c3c306990d461e1835086a70f0c1a9439387820e4a1c6c3c107190e2e1e0838a89e315dc278434b87860d2a1a7c3c3069d14ce2ba85328a5f15d4297452d8aea14b2298c5750a6116462b98590a2ef0d8c8bb519b8b7e431a839c3c320e540fe019903ea33300dc82051978b6e1af28cac101232701341295169802e06248b442df849e09542ed82dea32306bc102518f89a21afa8c6c5a30d79462e410886790fa219a40fc8ab103d46260268204a30f192c3385185851e0e2a8c1c215020146060c081cc9ce3093c128800b0b3608a26ddcdbb1ce145fe026917904a545f62ef85d70e250b663c682d9040945ee02a85e107e145e606580c7002d45de1e186d502920d3a8bacdd91dce06646b850178312405a731c2f105e623ea6ddd1751b7612bc7315175894e128c6dc5173878a030c8305171805644a42cd8226a2df)) (q (ReplayFast.packedGroup 6 0xf42146c3c107864c2c41d828d15d6006c0118021156a2d6c58c827d25262d4c5a7831f20822dea146cb5f05522d3441d800126160f041e182c1058a2ddc5a58b570c2a2d9c58c9293169e0c6c1b58b53051a09fc8258b73111a4c625afc83b00320f041e1822b0b3e16fc2e0831316b62d3c011802516c62bac58c81c5075d20ee41d8b1916be2d9c5ab4b5f90764ca45af877f07821ddc16290f1075e16fc996c1cb0ead4cae0fe81ef02e12d7e5758b4d16ee2c64985878904021ddc0f78b5f16a609f413f8ab501f22dcc33880d70cba23ea994c83b16ee2c6498583c107660ec40c882a9057e0b145a58b4d15d6185449387c911262d7c5a9827f16e64c662d58b6f8cba18c25afc3c107860c741958b5e96cf0f041e1832d06422d7e5bd8b4f12471a2c189483b96ee20ec5bd83c307824a4c5a7892310762dec2d88b6707860f049498b4f26160ecc1d7873505522d7c1628b4b169a2bac30a80710c6a22443e3809501ae2ad413e831f16a52dae446862e96cf20ec1e183c125262d3c3bf877716ce2d8c0e4875707612d9e5bb83c307824a4c5a7883b16be2d2c985821d055206445bd861516c643c40e48aeb16de01c445c923901312d8e4918b7a96bf2dec15f892386462d5a425c27f0ce120ee1e183c125262d3c01a83c50b7e08ac154884b124620ec0c8932b16be2d2c1608aeb013201b4039932896bf2d5c0c88b7705521dfc1e0877706d6249c57581c716de1d745b1492780e20262491cb77109600d42df822b0552126c26c8b5b0b6643bc41988372096223c49190f1057e2bac5a580710c2a4c6241dd30b10760d940b3892690772ddc1e08035026e00541e285bf0d8216941538b4b0c2a168c35f873502262dac009822b055246645ad85b30c6a22440b3883b156a0f34201840107ee12745b98b6716be2dbc30088970eaa0b1c23180ac924f1c1c142484b96ee212c3e488930f82412c491cb57006a16fc11583c307824a4c5a7892315d60b045a5836b124d2d8e3a18a14924f0f04502492396ae00d42df822b05520f0c1e09293169e248c5b7932d16962d8c26b932f124d2d8e1e083c50c1a184c153808716c5249e1e183c12526249c5a7532f8e6a18d48cc85b316b54cb61b586152209249e98586bf06ca0c6c5a9492381161dfc1e0877703de07dc1e18535033e1d0c0e9875d12460c0c493484b8f92224c01a85bf04560aa41e082bf16ee2d2c30a932d07661cd44258634a65b00d42df822b16ee1f2441e83ad265a1afc24d84d921de2d6a996c0350b7e08ac15f8b4b05522ddc30a87c911264cb4318884b8b66212c5ad532d969a19743838b72a6570f041e28191038a2bac04c806d00e201cc5a5932996c6189415353278b6e1b02992c1c720114c8e03d829ea64316f48af531f89ca4c762ea83eea63716f4266915ea08300a48205319878218d404c93178e6a06441d95315a61a0d9a989c02d07a54c46344912aa61f40dc969530d8eee1e140b48712a6174c145a7930b16f60c9418f8b1902d22d4a985d305169e0f0c8cd8b19063a2d4c3858366a61300ac983c5bf04514c161e083c306260c442cf800f04514c0e1e183c52603012412752ff87761c6c44152fd8b460fb4246c48d09e14bee3d185ff0ce148ae349922aa5f327cc22c88e2a5ef1b2c181835906714bd63518f8aa5e7161c234527b802e45e493d52f18b7a4672977c7a7043211942c852eda0aa0b8414982450b4d4bae36486eca45f02f491752e98ee21e0433852e78a721c643ca820b24360e9494752e5841a02ec94d8584a5c70634398852ea5231e5494852e1817e030400b52df82fe05f496ec06300be005a96dc1770e360dd296cc3a922294b5e36e8352a5ab1e5429c8582a01f1dcc80782e0a5a7083422c8584867b1b340a0833c9053207c41452d1904e2222967cf0107ee3bda8b5d16b0e8d4b3608b8016a13b01ec84e52cb80f602ca8e2c20b02f214ec8e291a0a5931b2c19e410382062a22963c6c9258622bc43d88670b0a076c27052c582aa13c2961c6c90de14b060be81cc822f046c08b8204a57f111c23352bd8016004405952bb8bf619ca95cc3c10302081295bc18107214ad628083d4a0331dbc33a4347a0320d1a933c2a30c9a499a959c655019e1112942c1412509490e1d592428a2b1c7c28a5257a4ae03f2958c18122354abe34586c08c17156410991128c1318242cd860aa493060492450c98caa46b406782e12192090c12283ef088d4ab6065824b05c14aae0968135002d4aa610691fba3f6039a8c2d18503414a9e01e823ca54b04cc0e852878caa4a1a951c59f21e14a8631182a4a53f0b6c14d9030a53b0c248bc529b884e4a664298878a52f0c0c84d529586060dd2949c11106214a468d0928fa2d61d124ebc0bb0172275a946c49909b54a2e8b58582a51345e41705287819e0b8293ec28921ae49f41bb52858d9a0cea941c443222246b2940c6a9024e38ba904d20910a149fe0c38204a4fb209c40247dd8a8e1f7293dc29120a922061dd88250f720dd409c8301069d20be417882a8f5f1ebc440504384820b7416d87812085489621484270b924894208527984820b84821c1fb06a118ee3e087c70fd6224431d90430b8e220a93bc28f235b033c8d65275812a49ce3e4883c82eb1ed43ff4123824605d23d8c411108e) (q (ReplayFast.packedGroup 6 0x31bc9fd8c830eea1e0c9fe84a716824ffe0b4871322b94ff62ba8a70a24f410463793fb190613646308c7f0efa1dd42ba84c718ea1d5c285873d150d410625b85750aee124c893859f20814fee2de84cd22be46649fcd13127ef1c2c8ae53f58aee15e49e153f189924fc29d7c4c7079d4d7e2d183148987130c9e75075807208aa26cc4d920ea31ba870c2b526bd41d62bb85750af2107420d80150b4a126226cc5750af2136485b8b1089b34fbc635878b0f0e080c0ff87830aea15e48708b4118fe41d463a93f509b241549d7873d190616fc8cd86bf0d860d942d185a50d16059c21182850022358a9d7ca4508ea295245cc393076513665cc813309b2308c3a1819f1271136609982b50c2a136464188b9111a412c9d7910489b304cc24d84d9187e4ebc3fc53f5a1c22d0483a877d0eea1d743ab93d9075a13449f9c20327de1e1c82a919b0b7e00d43c581ff0f0615d42bc8137002a004c08884230b4216946b186c106ca059c1425075a1c22d042b9857527e607249fa855f0e6a126c26a9075187d4fd62b985750ac54fce63f93ef17320ad430a8c2327e64fc424d84d509ae30fc64190f720e243429f9d3ef01161df43ba8759058e4f6291ec73518fe064491e53f18ae615d42ae53ef8aea15e4043862508454fb63aa8560a7cf1a2c18b50e198fe04849f390e1187e4fb49f784c727d54fbe641808b0efa1dd40f881f918ea073c3ab873d128d4fb626693eaa1c3008408484a521c243da9f3c5730aea06440cd819918ea308c9f38c830eaa158a9f3c19b18ea064425393ed033631d40c885730aea157c83a93e6a7db15cc2ba87350ac54fae2ba8579083a106c006859d07a94fa645486f4a7cf131c61f53e58b7e439a9f1c37907614f862bb857521854f7e2bb85750af20fa41f585a10022108a9eec379075d41d62ba8579216e106c82c8b110c1a2e6463f82b50b6641d487b53d9806a364a870d0e1025131ae63587870eea19c2635c5730aee29f49ec84570ae615e463553db895e129464193cd18dd4f662bb8a7e98d7119c63553d7875a1d72968c71f25a24a5a9eac1db0b094f4e1f583e90016166c1e953d1822612629e7c5770aea4f229e6c689224d4f2e0e6855ea793044c24953c7839215829e2cb0522f62bb29e1c04b07d54f062bb857907ea2c1420183eb00962ac23a3c7950e8d4efe398818d07214ef6309936d8b664db28e6c055239916062b585430d4216049ddd14f0de142363cf908ca7730d7c1a853b78b1e03dc2375345822e4d129dac7d702514ece021823aa6bb01cc9ae53b18b2e12029d7c36907654e563c0866ea107420c9ca53ab88e614d49d553ad8e4a14aa9d5c52b2753142c53853a78c4a10829d2c58708cd4e8e06b93a180e602529cfc16d02be08129cec55d0306159a9cdc55d0ace4e660c18532a72f035c04a53958cb618c29c9c0730c26103a882c615056a44129c8c34104a94e3e2e592a6a71b1fbc3d6538b8c26440a962c6df25894e262ce859b08560fb49c3c011083d182e1d5860aa70b0a540c4838a901f08ec17e87f1901e1fc29c1c01501654dde1e081c926ed4e0619a8af8a6ff0054057537d8e1643929bdc2c315694de619a8c08a67b042c99e53778eaa0eca99ec68309014cb655a8b8ca60b185431a4c858e161b02640c3b30e6a18d258ec59d0b4a1aea573c057002d2b7e2858480955f4cb41d749e587820f0c9b1936706264c142cf89e5267a2d1c58a90f118520c9c606827d04fe2b8c2018c8093cb4d8c1e183c10626167c4f2832b15ce43c41948b2c93cb0f041e183110626167c2d283c5002a0a9c9828adf26ce4d8c146877f0f121ddc5578ae716522c74878827f0eb22cb45908b3f0ce21cfc165865d13c92abe1e083c30626167c9828aaf160243c41968c10955f2abc8788c84955f2be413e827f155e100c5874c85865a2fbc13e827f16872b1c2018c2095bf4d9c642936318822d0c56f832b18114dd61608ab495bf4c1413e827f15be100c63e53738c2a18c29b8c011015d4dbe007801501594db61e690710c614dae1e083b1014e0eca9b4c6750c114d9e1e083c312454d9601e805ca67b0c0499e536387820f0c949536185960bea9afc61511714d762858410a6b7005418c53598132150482d5357a6ae007c00d8b00a6af2b2c0118aaea6ab0b9c4e4535391221f1c99d53518ffe1f1c4934acf8d121252146c28d07860f14567827510054d3e2d282a6a69b1c1c300534b80e201cc5c6933518614d261e183c5100609e413d932a959f2dec567828ca68b12e424a4adb8c3620048794acf95b64d145b98acf185a0ff45654acf96e64d1456753478b36439a567c3f508062b3a90ed21d04553146005822a95b730f45b98c51268a0fdc56d534584e64c0a9a1c2ef13814d062d286bca67f035c3d587c101254c561e19314a67b0f041e18c4512462f6a99dc07101294ce62c38470a66f168412b533587820f14999c625010e0a9a5bdc5c116f54cc630a87eaa65f186c207532985de26f2985c271218d410600783d4a077168420f4b7b80720f4a5bbc6830fd52dce1e183c516cf178402a825696c700440564b5f89ca2d6e02583ee96af01d430d841096a716f41e74b4f8cba258a5a6c00d054d2d2e2de84d307ad2c6601b903a95d7118c0804ab587820f14991483b8072) (ReplayFast.packedGroup 6 0x211e1e68845a4e6026206dc0db08ee04f42078c87006a135c1e88c4308061ce60b38ae081b711dc09e840f0f0e1dd4338873901b6126c26a84d718ca2f3c623865d05764ef206dc5c7108a036c423865d006a0f445d7840302ce2af206dc6130b5615cc2bc8bbd05762dbc44887c72742034c06d846f18cd211e2bb8575229121162e385770aea316c5db865d22911ce63c387750ce2103c2d5813d08ee171c39c884710b2316c4228bb70cfa00d432e83d11866128c4d183cd106620dc3f5888f0c2a058c5c9873f057e306242cc40f0b5615cc2ba861310b21f24449863521a22dbc39a93c71755216603985730aea02640c8855e908f1ce423b813d0ae615d415d82bd175607242af4739827a132c23b46e998aa45ec5bc46e5839215cc2ba84d727d9171e25f93ce88ef171c23b461785762c8a2e3cadd0b8d134e2b9857509a62e645f345c7881e0fe459c447788ee2dec599447788ee2cd2287c62d0cba2c8a23bc40f081b100c9fa8ab2827b103c23b813d167a2cdc39c8b49167a2ccc25485ad00460f34419905100e6022c0f881f9039e10342e38410881b212425485ad00460f3441c8895107a1f244198073154e15dc2b485750a16143c59d90c3164e19fc42386e50dd21fac30b840d110e219c42c83f509bd21662b985770af22a5c29d8948909315dc2bc85cb0b922c6c8bd8b34908f19fc35587350e821504597809905520eda39cc5770aea15e48208b3b0a1618ec59a8a7b07b6299231dc5770af24f4a2e3c613168904f623b813d099e144209ec63b08ee103c91e813d0b5e008c2e3873918b6319424e867d079a20cc3f588458aee15e42e585c916ca45ec6244739881e16bc42284030e712116011849d26ba21141e64739a47a4f6a2e3c63b08ee04f420785c702ce100c569473788a602ec95445c782ce11dc31d813d081e184c2018ae0827b103c6198c47027a1bac0b48bf48b8b15dc2bc85cb0b9211fe5ae917b185d04f6623923d1872103c03985ad093e142c33e8aab0ad2211c23f8481027a31a49ae88490f6e22543f386ab0b8a171c2e487370e72482a423c859108e1044634c613188531762bb857916fa45ec62b4aad8aee15d49e84a7f81a61964236463b881e413c0b385e79876100c56c45118eea1e0c9ff44c18aee15e42e585c916e245ec6274477881e130483a919918ba4eac61d8023081e16bc9e68c6d00e615dc2ba857908ee29bc5388a63079a11ec23e840d10661eac3f5803b07c24d6223bcc830046103c2d793cd18da01cc3c387750ae615dc63b84770a2211d423c8a7d0bce19c453f45e78c262ab42b985690af2196432d879b0cba31a42be846d10e621e4069889b0c764e8223bc6130b5e15dc2ba8a7b082211dc82887b7111a1f9c2f38630a75731743be93f92756500263fc5730aea14fc63f5401a79a059c2018ad6a75712749d553f9a79a022c3be857303e207e42ba8c390a164eac54085430a8a2a1c4a081d3075a4f629edc16715ad31769e68c5b18ba30cc24e877d0eea15cc2ba8c8314e229cc4cb85390a7629e49eb893ca0eb4f3404581f103f215d459e8b37039e2cec2859075129612745999321a6424fe283acb37167a4f3459d850b0efa4eac2b9857518ff151454044c189a22cf459b8b4500e6126c20785770aea16ac3099075167613043448b330932008c1e6800f106620f441b90510f92223c2088c7f0552364a83ac6130936103c9ae90511066223487b8b330b7a4f6c1549074a7b7184c2d593cb96de2c8a9acc5c3219a313a99ec68b224f044418b4c8385524f6263fc07326b131d613e91c898df16fc630c02b0455314e493927321dd30fe2ba8579216d308e37688a911092f9e5a5857303e207e42ba919927952e663aa855c968303cc2344b11898e500256ec7870eea15cc2bc867108cd1f668a786f48f67218c3ec44d980160faa207c4d918c231fc3099127187e103c63a93db18de142c24e87b315ba320c33e8481000e000c208884521dd2b769ed8c6f081e31d426c8c610a16449c61f849d18fe1ecc99e8be716222d0456e90228f67184c42c87b3108e20e4208800121dd2b765888b412336449c61f81ff0aee1e0c2bc93b922f609cc62983f715b92c468938c3f081e31d49ed8c6f093a1364630850b18fe184c012810921de20cc41e905110ae1f5c9ae8411267a04a4588807517ce06440ce8b9918460b0c9ee53db881e31d463f9127187e15dc2ba90c317ce48f45a080250956041c877883d0fae04a40cd819d064a2c446118c83276b0b149f2523d89764f3a207d23d276a1364630840f00ea2e640398b1100da48f42648c83064a0cb45f38c23058a0de48788c6b8b3a0a92207d3db107a449c61f94031682009463584d918c231fc309883320a21044a028c6f08fa103ca0383db18a5501e2bb857907d600ec0045405a47a15dc2ba90c3097a2f9c1928c82a807132c91e53fd809643329edd23d093631fc8938c3f21de00949dac4cb168148f663f9127187e31ac3be87750ae615d42ae855f032248f458881c703962d043ac802527b64f348778a7118de20f423e93b4a47b15d42b9855f0aba31fc8938c3f0b661364630861300e6008c91e82bd184607245a093db143d449e635904118de449c9fe8475143d50063be87750ae615d42ae855f03961d629fed1272082)))) (q (q (ReplayFast.packedGroup 6 0x17242e587390be2277462e89df899a2d4a4eec5e5065611da39cc5c30e7217242e58b6113b709c487649b796c209dc024939093531ad41db49a3982e45ec5ac4977838e157a424cbdf22f62d423d7c5770af22db48bd8c4c8f1717048ce40938242024a39cc5770af20fa2341c5770af22b448bd8ab68be315dc2bc8bf722f62d522f3c5770af24f122ccc2ab059621c2288c07b0545135624e93a888ef024c23b42398996157a049c2390126071c2b985750abe132c11c40938472024c26a8ae88a1f197457944d582d2103c0ff87750f062bec287835115da14443898b170dd6166426a93c1160516662888b170b8e2c2c01a859914020cd457b8111026e07241948afe8b33128c1e88b028a231b948118aff06362bda287c5790aee45ec5828afb1626103c3c387750f062bcc13486710cba1444139919b0e262c5c3758976898316ac99842398126103c3be87750aee07e42bc850f09821cd43ab875d0b7e466c9ec82bf21e2096415492d915de2c4c579933d0c2a16ac32e8af70c5e22343f6816915f608e4576917b04e61a0a288c3fd156108e62e582cb066a08e2260c50f0126103c3c3877d04061dd42b981f90aea1304288878b0b321ebc160867120aa0e442f387390b7e4cf498585f118ee2de45e58c2717362fac165836b136e14e44dc45f183f21df41c882030f0e41542f88bc117c6307c5ca8b710cba0dac16589ba8be3080c3c390550ae615d43a18bab16b217c45c547af806a364c3d7478b881e1e1c10187750ae615d45868b130e7a1d0c58b8aff0b7e4f6415f930b20aa2bbc3388af315da17c6165865d13b614e44ef4511881e1e1c10181ff0eea1e0c2f883510a222c345898afb15da1cf43a18b1715fe4f6481182bf15ee4154577867115e60cd4165865d136514463c187750a22212438985bf02ce1e2a288c0351b2614443d74849858a179c8c787388f5f179c39ccc870e7231ea3c5c5f1006a0a142f3919b044e321c63d82c50e731d0c61545f18be21e1c3ba919b0ce209cc9ec85bf0af215dc8bd840f0f16080c0ff85730f06134436185a30d161a0c16090551ac6004c80480a708ce1ba68088ad507fa312a341cab107fa2c122f8c5e7162e321c63d87430b3230aa2f3c5e70e7a1d045898599184d179e5868c770e7e307c2ccc2c50a2307141db44c3862a0e4a260c50f0126103c3c387750ce213042888599098631dc32e8a5e8b3315d452a44c38a220aa42bb85750b32197458986e9058a0b0461f8c271736318c2f890c309862ab45f58c430cf60dac2d78ada8a230aa42ba857915e62f2c5e082c5058216ac5d58b810a2242dc5db45118c2a416c03a888d20964144879841106d6142c5d193e1177913063c387750ce200d420787831b2613043898511179e179c5d345118a2219746438c0b0bcf1bac53045118a2216662b9857521fd144663b8bc118f6301432e86eb1545130601a90572452088c2ce859f0b8209f455685e704061e1c17085730aea15e420d84c10b3214442f8cc630a1631c22ccc9a915420ba44ee44c18aea2edc2608bbc8a1f024c207877d0eea15dc2ba857915d221245a28b3d0b5617c45a487570e7a42dc59b8613150e142c59d90c3164e19fc2cc888f0a1d17c659e8b4501262ba420787870efa1dd42b9857527ca0b143ae8b230ce2144632e90fe8983142c543440d8f5e17c206dc4b92799024e06d93ef081e1ce42d5809310922c7c30a84c1081a126c25a84c9098e2cec5a48b6f1665130620787390126036c9f78b1f0982103620693eb1665130659e8615056a21242d5849b09822d242668b3321ee20dc44793ca8983185415a8aa70e7a2ccc25b8b39167511e625e93cc8127103c39c80db134611e49f780931556171c3be81f9187219f43418c4717ba1b941c8933c8127171c2d593ef0ae615d42bc8aab171e171461c8071056a1854265851121061f044468c3502ce15742af8acd0e6a064400d862f14fe024a23cc9a327de11e45c793ef081e0fd49ef8b9088f30ad44d1840f0b564fbc91e8b5d1892130461c8511111a11e45d744c1881e268c91e8b5d1892185415a85ab004613045f3867b153631cc24e86830ff22fb41b49126953716fc2688a9b0d8531269f7840f0f161e1c10181ff0f0615d42bc85c30b96172462e85bf09a22a6c36185a50d16108c00890cd16c241546b14be78046185415a85990fd642043e28833124e152487b44c1806a103c2ba8579098231ec2df84d115361b0c33d85a50b32108c3e28015124e064409b4b5d8c2a16ac5ae8aa7098231b42518b6f8cfa459487b4b5d8c2a0ad42d58c390b8a30ec39e8b398cfa4202555c3f508064f7c0b38ad0954f12a4870907121ed2a6e9ec877d0eea1d741d693f28e73103c06d873916892a5e15492289347133c9f549498596203a374c5770af2172c2e486e88e734f7c62a83fd0e71103620683f51669221e41e87c92675144630a904b0fd64414341867d06d22f7499e8c4688f7119c59c447998862e3c09ec61516dd036e09e847701b6006c01184cb08f2310c9348ae088f3171c011801b081e1e1c3ba8671099611ec23c801907a111ee61c926915ad11e62d58023000215dc6198baf0b8a184c32e82bb16de223482887eb082219f423d8479188e135c54d40db827a11dc06d86990996144242cc46718b1) (q (ReplayFast.packedGroup 6 0x265419683230d4638c47a7899306c21b12926c2f312b941de20690770c5149263888608a0ef16ec9548a91a00a0cb471846298b763f02206c5bf0c521034998877b0ee61d642f287810ee61c4c15782b905761974548821f20ee167452e8f3306b2365475189f500f62cf48f08be3249941de2f287810ee61c4c15c865d1eca3cce52f86a314b92a4632e8a9104d2258a548c2af0572197474592491c9e097c4b746298b7e18a420685e50f021dcc389877b0eb22a4497e83a30bd229826acc3291d712a462f287810ee61c4c2cf877b1f8a3d8c375826912ca087c18f832b1e66381c0889127062a2f8c00b818907220a6c52e869f85d2272a314c40d0ee617943c085bf0e2626442f48992881b356412c9077266217042df827104fa087c314877b0ee61d6415c82bb261610349ae927e8c530abc15c82bb0b3a18a49858b3d08063332314ce9b167a362a206c2b90cba16a4548862907fe3ea472e869f0d46172c20650778b7e26346ac877b0ee61d642e0827d043e4ec483b935d25da0adc9d550778b8241dc97e86611faa100c69c53b184fa17042ce9077056e0aac9c88b3d275736749d4c403192d4e46755840319ad4e3e03d80aea6cb07a40fa80f8a6bb167c2ce877b0f0e4d1403d82a3016602bc16b818101ea4d724c4c9a1073626229aec38f25720d0c9acc11506294d161c892b7031202ca83bc5c125d93ede0798027015d38e610881cc9ab335643308a269ab33edc32e8d59057226726accfb70cba4cc415d82af12de097c13593451cbe32e46ac8e39005601ec83b5345a49243a46b053318cba2672990c3f51b194b6e21690a89f6f1dec3b985bf0eb24b6c7db932105e64bf2990c3a312cd4b6e4c885ed12a13ede7db85c11f4e100c1fa92db1a314c4602583eca617362c2018c8ea5fb0e8c52f52ed9f4e100c68c52e580464ef296dcfaf0862467a924c59d0b364922954c03504454a0610880f8a4ff170413e8fa10806344a6c7cd8f05763eda924c2d504a60044151523d8b3e166c1a0939100260c6290dc17d023d3ace90d82b905563aca90dcfb7055e3a72905c0db2689471688392eca0331dec80c5133856a44ca5f3c5b317cd28060128a00a37709849b245818f2216028dcc45325c90d1e0288346a31f152494047dd87361f725b8c11916e12da61058b68a11b0f04846517b80460f3282dc5b320b5403e065900ea29311348dd428b856a0a2a5f1c15117c52c465a58b10a1c309949c750cd82924ee2246c6d70919420e1cf92daa0eb0ea4924502d8416486a63bc02b18ed1316262931096eb15d481646838d062dd282bc1e903ea03fa820c3b1076e06041c9496992d2114c4b6428b80e218541454fcd8a2e10827e3d201053d34de01a81c9026d34be08681369a5717442e9878c89071544241433b8d960cea68fc5bb0509347603d807720a932162c18c83a53210a2241c48318d931ee00a800f01ea07040564c7785024302636c1830a5d31a63c0877b0d2e4562633c05307d531760f981eb039d316e009814f25f9316630e8422989b17641f64c49809e0812480c901183f2f2c484490188b2112c4804bf797ee301622c845712152fde484845b15112f8e12383509797113c5194b9b842203041024b95895212bc7164b8197962e045cd83fd17292e065e58b811a3e0fe46924bcb97c62e6c5e58b9497c72e0468e4bcb973610147e34b95972a3f4a5cdc40117352f065e083f507e63fe25e0cff507fe3fb25cdc40307ee3fa25cac40507f63f325c0cb811a6e0fd46954b8187fe0fcc6974b79850246e25b8c1f903ee2dbe915831696db15e40628204968307cc5a04b698a7646825b2c56b0ade2a725b0c625010e154c2104b5d84fe19ca5a9c64d0b4d2d0610881cf206a0274817451f810a147c2104b3d80f60a9259dc7730ef61d5a45ac215116a4b7459cc57524fd2cde10791f900d2028c04e902f02e12c3610581a495df1e649614aed98ca4fbc5cf4a7b8aee15d429d8a7a927f15dc49f4adf8aee15d4344849895bb1a2c35e4ab78ae615e45a047af8bca11dc0908ab70f5e1a0c23f89dd07fa2b3255bc4cd26412aae15f9054954f217c4524aa388ce319a4d1c5bf04e208a2424c79923891f4e139806a8f5f0fd423f47398a164ec49ae468388fe2a6c1fc8b688be30a3c96c45e78b3e08a225bc5bf190911fe551847f096e1ebc26389a318ba212424d85f10d06179423b801d024243b42f382712261179e01c85c10e722d845b885e727be1f4c5b2885715bd268e23f84cd1545179e39c8129033a066c11589a3058a179a551c83b08ff11fc2f884030d052a861d5875a88ff15dc2bc847e936f044409b47398212041c4db87af0d2a1ce24d1c5770af2268a54dc5e515b929fe2b9857908d126de2bb8575020a042424c87ae8be34fd42f848498aee15d433e867f0f5e430c39c45f196c217c42cd8273239117c62f293fd16c2212439c89b70be211dc4ee832b18b9280625283cc90934ff45b0804903fe1e0c180816f069e09cc12a45c58bca170c2e585c90b8a1a0c9fe884908ed26de9fe89b69093172c2e485c50d06170c5b08273239227742cf8c5d06560cb419285f110921ce24eec273261121263c3820316c2305c1a083150626004c1bc905504ad1ce62bb85791091171639c84030b891ece3d984e28e73) (ReplayFast.packedGroup 6 0x368a8d5c4590f32459a7f9cd471fe63f8a7f5d3911d693f567ea83f71fd5459e1068585206e0382757ce531eea3a9e2e793b299a7072c59d496f9ed2340c1fb8f7486f73a9c75783f719a5076608c837a83572634926896e835306a40ec81aaa1fb05dc858c12722cd398e2a3902d216206aa557ce6324fe2642418ca5f14ae24d4508869f8f2a1f72330c3ed01960b6a2c5d3bb00aa1954626440d8a6615821a6c98d26aa1034330869f235601a42dd87810ee616fc389827300561e243c38e570caa34cc87e82d7069a4fa42c593b7236d0d362cf878110620d44557941f0699162e3c48787282a46dc72b86550b164042a0acd8305763e2287ece5721fa410c9f4d3e905ea4fe4a03c35911c54d564c6869f26aa46aa9ffc2f511e54fe617a88fca6ab01a41398e57004e501c013938f05b546ae862869e9d2b085407f469f8cc2263434f8e95235616ec68f87730f0216fc38993ff1cae090416a935521fa4fa652e835913e943f687e8d87055a3a5a9aace570caa0bd447188fd06b24fa435186a711fe23cc9aa846ca7d3362415d8f9ca3573a5473193c5043250b446f50fd85760abc6af4e9581fa398c68f85c10b76505234fc661131a10349fc85bb0f021dcc2df87130062170468f859f0b3a166c3c493e921fa195c2888e950d3e46ac07a940f16da051c0a482568d3f16742cd86570f120bd4174869f11de03d41ac940f135a05245b653e98b82347c2ce859b27d25052812d0251f1219747c354159702015462686551caf46ac17a88ee996f395c683825f196d395e135825d1cad503610a9426a7f346942064e959f320abc74a8ccb08063a327ccd3f91f3142fe26383d09cc742fc73182f5119d19860b78660a80f031c057540584fa43129f5c2e91379237e46f82e905e625529efc18d0725237e46f8962a777015412953b9902a20729d8c0c728094d563bd877327bd4a76351929ca53f1a9c94ed3bb0b0942ae6a582af19b1160636585808b17084c2c594149c4b295c51a8a5d041a02ec229879908524a642c24d3383ea503416d4b419a6635241fa8d2891a7014c27683ee9033206445d437b86f60c5a330c661284610344c6859d0b36234c10c90ab278a195c5a091a491a716ec2e090bf235609c432a88d328492abe55781fb253d2abe3c487870f02081494e835292af2904528853d14bd234e2df859b0ef61dcc7128213076e162c3ab46618cc210344c685c10b7e16eca1188d312ae087c2cf859d0b361dec3b9942d0cae03141af821523ca501c288940f27620e4c5574661931a17042dd942311a609c44ab821f0b3a166c9f580fd0caa4bb4a14807b0cc1255e4ab846f0caa46ae9aa88fa9c4b5064712495786ca23ec31c82e714ba295c4e487991702116432a92d307b228d443980bb2355234e2dd85c10b36088c874800b27fe234a46fc2e51391234e4ab88d305ca4ee446f495785ce0bc44ab93b98caa11bc1f68b80a17f4ee473188d29c4b19543c4878707e242fc008941a8cbf197c712542d8caa119aa0cc6550f121e1c2768c4d0022032ca0c5423881a2634a1182e905ea23bc5a089bca15711848554b41843e09c45a0542b9c262e54719466188ce02cc07e465f8cc2197c7184e259c4a1974711542981861954108942788ce0402a11c2f305d20bd4a11542588d62e02a11d0e9119e25549e280fd0caa086423354218f221a8c378541f829a0c5aa0ec855115d506e0299419a40241e416d5133859644caa0bc5870ead505659d83b6a827131c9015411886201541f6540f80f206cc05953ed89f60fa2907d20f0b0942ae10c859d0b3642ac9f6540d86fe020c900540b86fe0a92a04c7990fb136c66d880d71a91501e3c48787062a0c4c1bd81150409501603d82da96832d04902540387b6138aa00c95105da26029ffc21527893fce1fb8ff2a7f33dc42018d08a78b4f149f9c1fb01f14fb608080c50cad3f3e1fe84031f9d4fa69f493eb8cae03148c153e98186460a9efc5550ead4f3e0158069044543f63bd877304820b5487e875703960ebc9e780b2a7b7342406b8d86a7a3195423653cf802a01e426150fd85aa1dec3c387730f020ec41db8181037e43f416c53cd8e3e44225a0c59d0f0e4bb40618b3d00f602cc0e281cb037e2d0495c53b18b3e16743c4877b07620edc0c081bf16da027415190fda6b20e4a83bc98105de2352314c26b21f91036206862920ee263415782b905761dcc2ce877b0f0216fc2dd87590e263f0c6c88e9f00f60a8c16a8f3305720aec6c8865f05ea18ac9d88fb511fe03cc68f47d98fb216129e5c24121994f1e2169058a78b16742cd878926ca03e45b680c30cad025e04b858481371b2c37a409790ee1b2c9f440018136000404b53c18096225a9dcc2f112c54ec631582f312cd49fe46a82f712a141de2e085bb20ee09f410f898d05723e9468b82b9055e3a7c15d8d9124fe4eae2008fb4a6bb453c2c2527f8b3a4d7459e50778b76263415d82b921d2364273bce7704ba3522314c40d0c5216fc83b85bb200a0ca47cc5077881a18a493f9076a6631e5c36586638cc61bd4985c8a911314bf62ab846ea5db030c16d527f8ef61dcc3ac859d0b7609f410f900524fe0adc15592fd1b5e3ad417a807b167a0a8c16b83a311fe0e849768938a4ff16ec2cf927ea5db08449ae8100a4ff))) (q (ReplayFast.packedGroup 6 0x2cec29a857d10ee21744548a1f0d4e42ac37b84030961120e32286470c9626341728781090652bc4ec89d523c2169c18594a71d413ae632286470c96263417282e711fe169c1d186a30d160c2ca5383b111d60a2475149d58c9626344ea8eb906b226b24eac649131a0b9c47c88ff11e2238c1d1835913a927661af8355131a276475cc64b12be3ae4324863909ee273a4ecc35f06aa19244c682e711f223fc47888e3074627563bd863908965254a26943d11e9273e46c89bf135a273ca2a448385ca520ca5f80690c961914a2d8649131a0b943bd863906aa0d7ca6194b9298e112487391e5016e527c24189d5136248244ec54c7a30603f40fa80c1017e0e441db94c58146005a241c9cd0906272a4e7c9cf138d52fe172948314520b94325835f0c8a516c3248639298652dc87391e5016e527c28394bf298327cc5199209148d52fe1af8355131a19243bd84f7297e5302a61c2e50c962634322945b1d430ec475090e71ac1530624189f8a97f1dec31c8483147252545265455a8aa270a75cc8d9139a26b475c89c0a97b06b405947db8d921f6aa5dc31706a549ae0f4926a98d31ac463484b5167552e61879158a93f191432386490ef61e040fa81fb0182527c1c954b7944a112c50e54b5801a0a8a032c22b21ce019407e54b38d4e24b2a39c6490f121e1c3c091592066316ca3954b1899212d4634548583d65212a57c9cb05ce23f2a1cc6a7287136ce4c682e51b6552b61ec84f0a79b15ac9e68b68a957204c1975109a2121612a54c53b02f2231275cc20d0b0136ce75c82ad21ce36caa53c61f054152962a08a22a947528c15c82ab1d2d528e74582af1ec552867508d6082ab1e045f1907302aa527e626946109e1526e22583db29361612a4ec5d10c09526e94c91f0a9330b941125497a33a2e02a4ac0bd08964822a49c14906be4872a48c06901fa506e17290e68de71b24a3386a7154e1bca5e0cbc12835523e45486f6a91b08342298584a917168c2d28656a91314cc82c8392a90f07ec080548583f603faa3cc79128f1520e8739481a45247e2a3fc257050951f60a58506a8f751c4142547984164682a3bc17707324362a25c6b10ead453e8a786f6a3430e942a386a328964682a3ac86d111151ce9708204a8e317443004b538ca22d4aa37c58528ca21daa36c7910d421bc2a35c44f241151a61d2891aa8cf0504a01546591521d9434c92c2a8c7090c02b54278caa08540349426a8c31a542d3545f836a02ca3b2c6cd02821dec3c08863103e1d92289c71f02f6144aa2ec44f28ab02ec904476589c24a1423983010d2d1bde37b87650de50d363aa86be85cb16eca2a834d0ce611941728a24a8ab23bc1a6864b131a505e17389bc92bf23e417389c68e8f1dcc3bd941685cb0d34325898d05ca1d1c1a6895d0bf6257c51451698306125a4afc7730f020d942df8712914f060c0e74747869a192c3a3898d05cb0b944de4747869a19243a384492576112c4af4747869a229c10a87470c921dec3b9878112ba01a48b4835506b216fc3ac875713d250be0a491e102e234de0888d36a2d301a410a945d0f321dec3b98a1d13d21b2c2df87570a6a15f443b8863115247a43788a210d4e13dc50f4747a85e26341a68649114e08542cf87890f0e18e43c0895d00d251541aa83591a3e08b410f874713f205248f08be322d11d1e3cc86a30746517c3a380bd1439517e2a185471252287c0998b36a8ab1dec51584838f321a8c1d1944d0a6a150c2a38539144624a450f848318da5154510545d8ef61dcc3c0814906be47840b885bf02221d643ab8d37899634daa2dc511054601fc8f2545990f621542be914d245e14dc465840b287623daa2bc0d104091d1e2be887310ea42d445082d1055e1d1aa2ac473258d514e10588caa89f1924a1a542f869a4ece32589bc939f112c4e7516982e2449c0889168914f15ec1a686490c9650bc2fd9434902b19cc324857b08d11d8e45493b28ddf0c0c365832f0dde204c0ef944e8ddf0cbc4098815104a229c1ba87630ddd12ce354812709655146365809b06061f6445281db289f206c19d49758d4e1a8c4ba544d8f321a8c2be944b90ee21d445488a10de21da48864b0d82ee112c1058545161951261d58758a88f01fc15154458a6607cc2785443817a48260a083db0d9a4822a20c4b50a653dd67c38f7507ea3da25e0cbc11fca0fe47e854118f02504412b805109e146568ea9194a87f0f6c7f6543d8a8e150c29c88cb11e6120c47b543b8aa6473aa1cc28906063a22a1bc64908d14b462b692d0a86b11a433954338f321612a18c47309e150b600a801301a10dce165837291ab50b4a1788d505ca2362a17c8cf285b50b417882eb130150b64a882e712a950a629984b50acd2c368fe8b0c9cc70e9473149698af625a28b5c7990d4645aaa12c14109c145ae2a3902d074a45aa9d8d3b124014b461de92d08fc71f8c2c1542380e64e32998c5e92661507e3ca8543234148269048428a8372f047eb54198a6214ac0c38494a82b1e6c2c254018f3615f29f4c9f313f2279c490879b0fb9455603c80a322a9198e3cb8662a76f152c29853b38d4e1bc29c8c1e308513f5672b90771321237e46f9401132134ce69982049a733f5469c53558232081293fc18d030a125a926c15506a146de6d78d9d07ea) (q (ReplayFast.packedGroup 6 0x433409090390a664aac4de8a29125228143ed83991c9e0b2c74547db86b2279c4f689ef124227c41cc87da90171d94032809f014a08543c0880b06be05245f18a34901719ac232876501da1124032821d058a192432380a5014e022c10a87890f0e202c0908169207234bc14294111532456431c8d3319064b1c427c35913f2213c49052c78c72369c144891f125652544904289851251e44fc480b842a1d943358e2500ca0874162825902e209c440592c714514b363c487870f02015c96684f0a58f11942838355144a112405392c727231e64324877b0ee618e43c091410eba1a6436086890a6a13c42be83d910ee21cc454884d0de21b2c4d691f113d54b1e51594791251202e10a817106aa1e243c380ed040a11942248065058a191c324809f014a029c069863909ee2a641f480571cae202c699cd3314b1202e03282a90936192432c863905fe202c42b9159002e19ec24381050d324b1c641c9c7148e28cc05e8c82a58f1e646d392c3258e22bc240887b16d224a2243c77b0f021a5c24380169caf04648f64e25828e057c7124765842a01943c091e503f6030405f821b0eca0d7c51ad1e1202a05c23b2d1e5018203f43b28215278a51c49b282e7050a05a41aa80650436031405f81fb016e395c23384fb0b0e28a4a458fef0ef614c424884490c7228d44f48797002e047c1808a21250a206c45290ab8bd2026a83cca4b146e48244fb42e78f121dec3c3877305cd3fbe30e841e9fd33f8480183f51fe13ae62f48d431d433fbc1fb8fde946b28d4524920913e9398e06284669caf1d9407e91e5018a14042334e25872e51fa6d9c35f255605c26d3ca4d28f224ba3b2c0fd23ca031405f80c126ca0854032877b0c8e1914232841f0eca0b1c10d821d054e0f4ca39838f0a0e51842998a99153a4aac6d34a038d92280a6d3c1cd1acb158c26d4a9d8d1643aa54cc77b0ee64504264875c8ecb479405f80fd018219ac32381fb042a01943c487810eca05c4142821b202a358a501c3db08522144426886310e64f54a014765a3ca030406280fd08ca112405f81fb016e4d9410a80650c720d541af816904360afc10e94730a0e456400b830f090e047c34587651a662a6454e9209140534ce4e58a4b146e52544fb47658c8a18e43238d330766073c29a87649a67191432384f722b21ac459d86390a6a13243b2c7652981320e519920913f91d9631c87990afa21dc4398863109a288463487650b4d31a643289ea96eb1e243c389d580f201dc102496992d2234216ac7890f0e0b5416b8d32939f1e243c394a7288e41e24e2c04f07d9219636483db2722138a421c07928bd01960329498900b187c151476386064a12203c0c50862460a144c799041651ba0aac08304090196032898d0ec64fe43c081551cae4f2c17a88e30d961e5c32a88f10512194c172947109f611342f488f507d20f6ca338fe910ca217c2808587108622949ff8fef080e12a43764763851226340aa80651cae1e049e589f511f6395c32a8a35017618e427d844f24122922144c78102aa26340328e5727961954172863928e24044237828905ea4fe42f488e306b24cc415d90e71b4d0a263c08155131a019472b93cb0caa18e452e8a5713ea23ec51a87990d960d6471292d307b621dc3b1880480cb019417280c321ce4792032c98d27d60b940aa806505122722173d12504ad0a260aa82e500d20854173949313ea29744c686390892118451a80bd24120a24524484f8416398a402ca4109ee2922174ca5f28f224d2173c2e702aa030ca1342e785d205544c693eb13910a2614482e6872f17442ed828485d305544c682e9144d0b9e1739482851313dc14442e7829627d416480690ef61e0432b945b0b46176427890e7212213dc25b936507262904a1c8a108513187c2d2815514ba26341728a410d821a9c6d982bb055e439c6b24155931a1e043258155100a52bc27d82e7219a0d7c17286450c8e1e040a4834f28c20c04325898d0c921dec3b98639051223644df89c30b4e113c05d86c907b60c2c3458429136a2144427839710c6209ca01909b03be27141ba871b139a152c5ba83af0eb50a263c08149069e263417282891d710b9e27d864b0c9218e417388d912bf26b44df945d13850b9e17388ee900b0554172846500c9120e01880b282ab192c4c682e50f02120c4ea94af139e43341af828912be192c46c8649137e114c05d87990c8a191c172863902aa270c96983db19050a2632286470f024784a308301045a19243c4877b0f0e18e417388f1017a44e418588eb072e0a241688805104e426c1b888f702ee2dd446549cf931a31a4325895f0f32192c324863911b226b44e792d306b21b2c27b88770ec62702634c98d05ce23e447189d98d960d643cc864911e21dec31c844b292a23d427b88f30d4e516445786f093ab0b9410a8069292628a49d982e52922439c8f281fb016e192c324822b001631348ac84490c8a516c4c686390f0227544f98a332412291c27b84f1293e28fc83186892872283a4eac06905ca120ca4890e723ca19149b2915929060d54224864b28b61e644ea949f21f22cec29a857d10ee2884a3289e893ab1e644c682e52922520c1aa84490c9601a4322945b090619243c0822b21ce002c007915923ca313418881fb18d2141c27884730d12) (ReplayFast.packedGroup 6 0x1dcc162821b043a45043ae80ad22b201e46f747df832e1f7a757c7890f0e3a2c8c482569bdf1bbc34485330abd29ae2298a6a8fbf447c04b881481c31f7c0704c838596394a524c0d1282128d60508a03a41a44824ffc11d092d1bce2a587568c63342c1fb8f72812f1e0404b827521990f5e22587991405037e7eb8fed07ee34ea04bc639012e037c903864909f651cc1eb84b186b227a21ebc0df0ee6085c903866b0a0217ec2c883d70c9218e404b84fb28e617441f4827f032e0194258863127ae24a49b78a1f024e4c946f683f31bdd18c635f80bd0d463dcc1f98f7c896318e432484fb0ee6085c33585010bf616442e883e9096202e451a86a71f161afc36086890a963e0c5118475144112c62fd83d70c8a1924854866b0cb20aa412c8f891ed23dfc2d986130c6222343f682751d5d037e04b827f0bca022c0cb86390f021bcc2fd866b0c92037c514835913d64be44f989ad22b202ec3cc820d291a459ca4d887710e627bc42e884d09ee052c21489ed07b20fdc35384f108e61224258853713e1037e3248a2901be192431c8781190613dc0a59487146628fc8ac80bb0d4e3e2c92086f68de7447c3798359135f52444fa46f3a23e295c3cc92d310ee22a42f287d90dee026c36486a7149213dc4d782ef13fd025e2f281971b4e025c903864909f61404379890ca40f174403289d9843a180204bc1971b4e09fc2f289d9012d369ea0388fc93b319243bd8639121a238c46c88f111f21b2ca4a89d90f32112c37a88f511fe22bca1e9206812f447ca03911f28de295c6d385e500ca1dec3b9847125ea1d641d688cb11f6238c1058457012d4bd652b911f11f623fc22b92f481bf2f2c97c80df28fd529e0a48e8a817b27e44e68a39017a29323d9c6cd07b605043d9549f926a525e177891ea927297c17789cca9230bbc4d6548f8f2a3212a43c20d0f3251fc2c289ed10ee1a9ca4747d9841a1f62641cc83041a1e64a3f89eb135a526c4f754838d921f6282fc6cb145e28e4942905f28414906457868910aa4904278547f8d961f663cc84590fb11bce47188f511e61bcc47840bd817a51aaa39c9d720f2113c51b547183d21642a37c79711f5519e1f28056a8c351e4474545f88ba289aa2eca4911e9295e52b88f89493270c1778a4894af517452b511f91fa447c52e545d85de271aa2dc7810cc645625b1c00b16c551669b78316a8971dec3b9944a832f01a40cb5455875a1572a22c77b0f025112a1cc79114b5509e1cc8a12901f010c40754118f121e1c08a9354a81b1e443ee53ff8ef61dcc1d6875d0eb2156c36053d78ef61dcc2ac93d6a7e71dec3b987590eba155436053e98432031423080fea7ab09f41398350a78b020c6d9520fa41e10229d9c933141e0e7c52d53318a76288a966c6c10ead12162428532a58f0314220519d94220e6449a4f258f32295a242c531090a159a75cc0c100ad3a2e02882e69caf297c1d289349b67187c1534da78b6e51c2699c211014e03e254cc015062d29562ec83e8947707ac9f949578182054402b433d8b360cf2463c0110016091c8188056909f297c49a839f142121267b28deb064a3c923edc925213624c23b2c05518991bbe3bd87730d621d62331cbe3118d121e0f59486880f0b1c1c782a68513044497041978fb601941448065042a1d9405381970f02121c05283d1080e112408080c1018a31345c0448786be05248f08171085b044480444079452019410a8765014e065c71286630fb6121c21684fb080d198e0b8828505ce004c80444078bb2101c1f4442d80ca1d943ed81971c4a02941e88215085a07d4331877b013e121c0fa918308c23fbc27d948b0b0e50641aa80a507a21dcc31c82c1058a395c1c6875d096e1bbc4f487970bd2026c45788a510ce215440d8a2110ca4a141818a068ddf255c7998fe8885b1e243c3842d0409121e71280a5014e08543c085070dde13c4243903902e1121e24386ef8bb2101c4e2940c890f389424380c10cc709c402b44879c4a02941e8809f042a0b9c966842d81da2e020cbc7db00ca1d9410a81970892040406080c5189a2a643c4877b0f0e1dcc6959471067b167432b41978fb601940cb8289843a51c20cbca3b05121f6c0328765013e0294053808b043a467451482150f02065c0a48be31b65065e27b8285239a08b41cb8501042a1dcc3bd86391c4a095c0b880c1024240e426884cb23061d64233842d0a560cf43318196867b121c351833d0cc70d6442789f2890f296c49c884914a90a2613f828885d306145734289945234cc0328765080e28ec1af835509ee14043ed80a7090e13243b9877b0eba4bc403286ef0511065e0cb8933074a296a0cbc7991b4e0ba436485e91d72198c3ec8743032e24e2377c2c121ea43aa144c7730ef61d7434c863910624fa42f48eb921d64cc4377874314b624e41448a4c8ddf1bbc50244879a66101c0af8789042a2db40328765018a027c052821d04e22d4c02b8e57090d34ce28087db00ca1d9410a8467020203046268a99843a525a51dc765058a019219eca270bd21bdc45788a510f6206c51d8da7282a082c19e89209477291c19e89f2946b28ec4f692091459202e2a08a808fb701943b2809f0c923fbc05280a7042a1dec3c082c1058a087440581010ce607d40fd80c104fe09d41c8817128e6))))) (q (q (q (ReplayFast.packedGroup 6 0x22944418719149e06341c782bf07251c5e11e90ab23b219245e5823d138e47643248a33148e12cc4f9835914b61a8ca1c813b8c7204ea11ec4b321560dcc8ec8649012e019442e8831041a1e641b486490552096431c89130d4622241ac89ad13d602e44738921074a151c816916b190a21dc4398875115242d442688a1245e44343b48717047a1bb2444c20d0f322bbc05d88e728f222244904aef8c9227ac444c6cb1111244e10687990c9218e44fc8e57139a28e41de80b911ce023449c48e78ef618e43c0820f074e444c0c0838f0a6a4244a568c8490bb12cc85591d90c921584418820d10ba27bc464c6cb06b222263cc929c90bb1a8c10687990c9218e434e858506b221dc4398863109a31a22b0c6490c7202f2259d0ab06e64764324806514b229ac5308a3713ae083444488c908e642442b083a7126e151c816887710ba13dc2598a428ac30dcc52c806523b219248558a6b14c228dc4eb820d1192191c32287890ef61e1c10e838f0b4e086c0f481f50302063427b8689126e34bc2b0918f1485232631c878109e213dc1ec8a430a86523a444d0ab23b219244eb8a5914d618e483c47658f021d9427848858736244a229c21d22b10dce8ec86490c7204e40a581491192239c19f837306b2395c4f989e713d627bc3c8856b041a0eec38d84530d9244221b9c09723b20dcc473469d8f324d7457743739c4a09fc34e433f94b22984a1e8b650f2a284c4e58a4b13ee0eec38d83030d9a2214444881f104e0dcc19f48e7919205240cb863911fa239c1ca88ff11f223ac47187910ad6244a94dc57112271c6c93148e783d607cc04b88e702b60732473c197119223f48ec8649120223fc46588f9281a23aa464c14923b2192403280970c724ee41d388c904360afc97a840b11ce244c72b879106b227cc8dc89ea9227065c8ec8649012e23240af94350d3b0a04335869c91cf2964535929a9193019404b93b9074e0e540a491d90c92065c6d3821b057e4bd4205890d120219243bd891311925184473490d832e24329dcc21b27714a6e52c893714c228dc4eb929b20594ee61638295205d244e0f98393060204e419d93b910421a8c42a88e1245e244a9dcc359027207cc1c9830106764ee419752f9843640ba97ac1f303f6022481752d18f121e1c30f82a7278a01fc102526387761b2c1ac83031176208c41681df8676077c1ba46ef8ef61dcc3ac87890f0e1bbc345838f03d207d40c28d2f002e018489a52418a9e1d5a912c77b0ee60ea43ac92b10d164ffa8b3c20d1062160a7bfc6a11e5f150c9484def873628125ebc6470c8a1dec1d4821d22822f5c2d34d838a9e512a5ebc7730ef61d74377868b24c6157a524c5870ce504ee1ed813b25851a7688086199b06035c68145c9874a23fa1eec6390f0213c41ec86f1027750748f8408d8f325234439884d085221dc45491b90ad61b2c04d88830de2172430c869d0d4a1f9c1ee83fd22ce023c04687b5244a04eca5449af88a629b23ddd063258908f630985c90b561fa456d87bb05a2010c11e4819831a52220edc9af11c5025e0cb806523b219240ed80a90142083c04b835f1efd025e03282c523b2025c33984490c92076c107943309f629543bd864500ca42a4a2f93d70142065c31c82c1256e29247978bd7017a27a41ac86a30f220ef43658def06061c6c1cd88189bdf51bc5054bd791c623fc47b92d111d529261888013149120665eb8819065d076e0cb81db029250cc10b92f883b701941628065032e025c97a821723b2076c52c86490c7227cc36583591bde50e44998a3314b615c41d286a32482283c18192ff295549060cb92f503d21dec1c8807b248137be6f78672a5eb025c0cb92f4a8df26d405c946ea8ff0e641cd8938a8df48245034f2f94c227dc5258a37142650f41ed83031e5d4b46365839b0f224b42a2fc54d239d50f61cd8a12a867065c8ec8649012e50d2a03c02701594d0ea528a2aa5f32dd492052f5a4822dd4712c14902ba3892920c0310159476685591a1a652289a7c4d34314813cce45294209caf0d644fc4a5191064bfc51ac7191419242e10694329063114c50e4815948a13dc52647df939a0e6c4da41db83b6025c0cb881483b71f7c3cc8097011601943c4878703b642ac41880a90142083c51a902f28be0164030801722ce05f48ec4831a156517c855820d03b61f7c3cc857b00ca18e43c08585234221cc85a890b06b224d44e489af0172433411682d124820a1c16294931062395c799854725221c649df8a50921742ac03281db0fbe3e2448589af24831e048f080650ef61dcc162821d23121d74903c68b09921b028d0d329215528d605480a1205e1e243c38a34a157065c47741db8fbe01941aa835f03b626bc7c4c6cb041a1dcc3cc877b1f12517c2c288771152026ca1086f10d321a9c2f48a412926156c1d6875a9f13517c365820d0f32161443b88a90de21a648c4890b841a3e220edc197180a1f7c0cb80652342242c1af88e306aa1e643bd90ab115e229443d881b282a076c19d8301060623ac0c083a7071d42ae1af88e306aa42aa8d0c7df032e514c1af88e306aa1e642c288fb10ee22a485551898ef61dcc16287589fdb0e6c5084f898f32527c8d09492946b28d4890828500261d827bfc78117c647840689411002d37be32292db0ef6) (ReplayFast.packedGroup 6 0x15bc3b283f319c515be2b78ce48ecb0fec2008eee834f082c0d347478e8e339478684031de11d1e3a383ff080a33823a3cceb08023bda3a2c48724d604045b689c48e3b1c746758ce307ea338238ed2cf07fa100c7774719a49e141a38bc64d21424b1a377cf691a06100c7c346e78bde17b454746a58d4a345c68683ff1a251a96352840508063e82352d3ab1f4910de21b80b48b031a544ff45718c2a0ad4038923b012915be1fb8efc8ac33b2c76683f719b9138677c8f0307ee33b21b7c4e106de3bdc1f98f0089c33bc477e83f51e19137e73d82b51dd50ac615890071d0913765138457144912ce10591fe89132514226893a890b4a6491744738a7629c2229d47d02e110a67ba83ff07f23d9a1f0c7890f0e0f7e08b849287bb38a42518e10877b42f46eb436f87f20ffc777433f87ee3682174ce9b199a100474e42d1851e06041d38390847b167c18b419788ce475a09dc1130d2d0496816906b242d048e0c38484812f173c407408f8d461a9c522408d898e20ea020c09700ca1dec3c091d90c8e1924020821709f60fa4047821b011a0d7c866814923c24b44831821d058e516c9ea8275002a05c4a17867327ce140495a8747026e31b45148a2b1446287c29e86a31fd102368ec808f008213ec0cb808d0246192431c895f01722874510946b13d1048e3248da711d623c447188f506061b2c0a092852316500a05ec85510c9023e8ec80650f020ef409191d9008213ec3248639011a023c05e8125089e023c8ec8649008213ec091808d0c7202f409280bb0ae21a8c3c8813b06b226b44f783db077e1b24214885110a6218c454876d09be4bac38c84730bca27c452492e282774764324804109f6048c046808f0c7202f4092895f0d4628843c8813a824b1a8c3c8877b0c7226fc4f58a2f077e1b2c1ac81410ade417c3788301115e2294433888309c21c6423988191461023e0468123008247640cb8da7011d048e8ec804109f6191c32483e900ca025c3bd93d7075208748a082c727e64ee410d82950d161bbc88d827104fa07d4174408f89f6192447f88f111c623d4365814128062a9ca10408da3b2010427d86490c7251cc4864041a3b2019404b823d011a0cfc1ee8a29144a1dcc3bd835f0f0247840a4821b043a516c00a93e70eae14d48a08395062e192486690630eca0dbc180822d0f32459c43b887310ea205c8578831109a209485a8799041a19ec0368639024a426c168820d017618e46428825213601b43bd87812372102c02084b312610106412909b077608342b5812323fe05dc04788810f721c7402087b085a324ac51894771b0628b2092c2a9124a282c4da8a07024602e4168922f23e243cc1f083df0ffe2b6c3da86a5024a0cc21eec19711f224348ec8649011a05243c090cd06be478419f90630eca019404b823d06de065c3c4877b0f0e18e43cc88d911d6232c47a83bf043a44e40bb83990d9242c49e688f31b0623da1b7c20f075a114a046ca2521564764324883100ca476419f90ab07ba08743cc820d0c9218e43c0808d06b226b44f589e722b20dbc4f7814b09ee27b42c28873109a21ac8f883d909e211cc24489f10a6e144a1b7d1d9135a19244f58799041a18e4a4d408d80ca476419f90ab07ba087411e836f029613dc324863927220e541d684dd077e02e404689e713da43f4490408d8f3208342c2887711521b2c37886a72966023451644dd937e26d44d6891f01760eec046436f8f3208342c288770ac20efc05c89e90f3208342c28877115221cc2b586490ef618e436586f10d3245041d684dd02820dbc3dc44dd945e0234497436f903e18e4365833b11060dbc26e8a0a8ac3270c4d684dda8ca4562229d2d1058d0f76855833f047a4764324877300ca29645358a3713ae15ac1068a1313ee0eec1ee84530f66292a229c9f71396284c8ec8649146e01940a5821d22b213dc521845310e615fc3bd87730a6a15143ae83ad126d114e3bd86390f02209442691f107b213c4244868914a645041ca929687bb05dc0bd893714a60dce1d690a2867f019411e91d9043a48945eb423da3b2192403280970c721e041b990ab047a086c10e833f06be43348f093d528b609d41809063153a19cc3b2844907ba1374a1c8a5b0d4636c422986e7141e291c1dd839b0e3615bc44188bb102620b419890830242448449944dd8c921dec31c856b041a1e6451586a31b62114c373858510e6213497f89b5140e0efc9178a51081612ce0c5853288a7342c06b8d8887bb2964530943d041a1e54509871b0fba24dc89081331486150c3549290867f08f48ec86490c720cfc52c943914b627cc5078a3307364a6a19fc23d2156476431c820d067e13741ee84530d4613dc25983590ac112ce35184b30ac3279c4f6839b0e363cba259c7990ad616044428a0888a71e64106864913f226bc72b86cb253e20521eec20d23b219245358a61287a1e5427b8a1314861c6c2a186a925161d1219fd0ab041a15ac11e91d90c9218e419f87990ac20f7441886c90d461e642b5869d0b0a0d6443992ff13cd0f76505888513dd0cfe19f8a4b028227da11ed1d900ca1e0411e83bd86be47841858452847b42ac1b991d90c9212cc11e8a5b13e60ef436583590e2e271c5e5864914661a8ca1c806507ba42443248a330ae250e43bd86392842)) (q (ReplayFast.packedGroup 6 0x41dc42582a9078a0f049998c310c260afc60892cd17b62eb40f781f721a24c640b18c45187a1cd42628281039a2bba119c3c507824ccc6188c4120ee2c04309884b05520afc60892cd17b608cc9ab8411274231143e4889321a14b369b39363188a0cb4598423390960afc6088233186f13141918c44898b466c13e831b17e508ce60883c507824ccc618907716024d2c42582a9051a07bc0fb83c316620734010810703324e843e087ab04662482208c3c507824ccc6188c4120ee2c049a5884b05520a345659357007a4e843e090510f56104408581070a1230dc2628b30a0ef0b044254991873e2812425cc41175a212c15d82af265a2c02425cbad10962fcc14683c107860f144c0898525620cd4150829f17b616949ad484ba59a2eb462092cf156a2c0415d828d040207bc1e183c5130a08bc4a8884b0cba41dc61e828301f1212e5d68c41259e2ad458082bb051a4b341e18985045e25443c4877710962642966cbad18824b3c55a8b0105764b32967cc41175a2e3495882af259b0f144c052b1851a0b2c5c651bf8baa0a042dd86050c0e1e8c33a4f338e0e46fa5b8c14907861e341a9838716e135a6321944297972f2c6a6819d1ad1313e49e8a790a8e29ca61dd239124d2b665bd8c3b2562103c7998c4f15b14b1e03887aaa5632dec61d8b791e662b62950c5770af24932627c3f527ea313a799c5770af2100c1fb840f249a313a0efc35906061b2c38d8f33103620940ef529f945a033c881529d89ee1afa436c183042615340e848618a7a22ca35bc86d10c11abe35b86af0b4d49362ea83e88317062c926504d804e413294dc7a30f3e1aea3d2c7a50f421afa947c6870d1231b2945c18d0e620e3a927c88d26e549360c38016a47707d421c8532a45f07ec278522583ea14ca8f7c18d23dd485e3d0854b28e2293a549c6a70d522a4a394c7290e5a169a8ffc6490fe947c60628444a3b30214210510b818a442a8ddc5d30dae169a7e6c4e5096a145c7e685a5092144ae03e80ac815700c405544bf897e44aa826c07d002d00b6016904c8823184c20851b98072170411551a7a392166c8ea47d3805601243e9516d8d5a1acc5a9516b87861b543c65167810e4e9a89ec14b221b22d48c1510988c6030c830910380aa440a806c5f90be6169a754c00f26fd3a968068256999f3a9475483fd199d440e2f083eca1fb0e0495050bd8b42167430350b5a4560c4a346c6910d1a1e32855c6d70f1a1a4427850a594f21a8c53b5083818e41526d2cda51b5a367c26a8daaa0f30afc835c27f0cf141a638891a68d0b1a1c342878ca0bf09e48ad50278b7e1b0a809c7270725401e850872f0c4a0e42800c7a3211d1e563ca85430d521c6c947857c9feb085403180a510013e463d38465211d1b3e36886cf0b4d3e2632592fa9efb0d8c4614f75a74241a49c94f2f8daa4f2a792c45f0c921e9c33b41a1a14a068277fc79b1dfd3c0e20a84469e031e743ab4eff841a11742c24eef8c923bae3cf8674891f123c299495592aa258a74ecf8911e53a161f48a551cf717743c64e6d9a5618024bdc59d0b4a25ea4bad3d90ead227e4ba889e9c7b0d640ed46318c623df2714ced51db21cf476d495592aa0bbc4674e25a39a0b8432a8a549c33127425490009b4304c409583c522f208140bf920c92f71c8c9664973802e45e402482e08f631ec48b6942a913f25cc354897a91330184a3146678736282231fc5e90c7e368497540bd8c7a1e5c2f486671132227c43180bc9c2305240b84b6596ca388a706d027131d1bd62f486f48f631ec47f2499393264fe452e4df38b462712473c8e71dea3c742578dd89ba712ac7794db180d6011402584449b434c2c3334d9987de013c3fa4d89809601aa6c1cef5080633a26a0cf151dee12946ed4d0b9dea3c4c2528dd8806f00dc1e84d038c42106a671c55b0ebd32a63bd876f0ce1324e3bd876f17ae19c2634c5f90be642b262dc14906a52f5e2fa85fb21591ebe3d7840e9797066c0cf8dcc96cb38341fa8e1895df245c4b3839f12b5297e3cd879514bd2b6e78c8eff07ea3bd2547cf7508523dbc1f98f7894d7096c1348e6c94d300748dd4347822a0d1a528c7971e49293e39293b69497190c8f84a498dae316a518c725287528be36f924c945b17849dd448d8c3a4b6a0a7c14f091927fe1d592b093ef36146bf83f51af927c676b8ecb07ea3b324ebc0252779162e2ed858a93971b9c4b549c3886231324dfc5d90b4d26be07986729263187420d444b9262404c2258a6892bf012c6264931a0262a22489c3f307fe3eb2486c049101d14960428525031d23c62538d988f6340042528e32877b1ec41de913c91cf239c6ef84a91b9d239e25684ab1df522ee33580fc81f7086423080fa9003030c07c42518bb6094230dc61b100221c2450ccdd1dae099471e42f385e6289a444c5d90862195a442cc8d080635f2440ced71d96100c66e486799260fd464a485d88060fdc7fa485380ea4cba428c4a9093a3502418c043220520b681791629033007c9de48159bda37e42518df2901f176c12947dd8fba12bc2528f908fbb3dcc2538f6a8f731ee46528ca9094632ba3dcc7b9095e12946a047b99a52129c69047b18f6244f23d9cdd31bb2373c26a8dd68f63129c2578ef28ecb003c9c1456f8ade3bc43b28ce08adf) (q (ReplayFast.packedGroup 6 0x33fc1fa8d069ef30fdc2018f7888eb1b3423a549b8a0a11c2a48c7a30bfe1c4aa47c77b0eb53ac62018eb0a91b1b541a8546d8d960d64a3654758e4e0ea48a054498e4e5122a12c4750d6e2182696c6c928ea22ca23ac4752849348e6918d2d07ea350a3ecc5ef06b61f62a44c6490ce1521e9a88670a8fb156c26d41a5873214ec0d254738422029c400463f8f2e18faa38c3f51b9d51be0349162a8d71e9c2328674a8cb0f6c5255463a3de158aa30c1f90f19186e165861aa8b706041c5524f8b5e19740d4c8712096493a070c1a904120382a2bc7790eb1514615382c6a8971e0416e54438f3215f2a1dc20d01ce1f3c43c8efea873192421f543587fa3f2a805c0cf201550ce9f39063023241725b4c59b0b4617cc20841a582ee082c3cc8b6910ee21cc43a88a9104a42bc84d81a5063a0c9496154218d221242a0ed203006e073aa06d02b250d4ffe02593fea807083c95c42f185e223ba9d3c7a708d144f694f9054914f083c453496b8a92250a45ec04b12d622f4a01929f274e40ac36f91af227a1f4aa01c96b117a012c8b993fea74f473494393c2917b22f44b5513d878a0854031885b02de020c9d391e0917b0f149fa804b0056362406182151c4a216c0c5913d189a440c2c5902b117a1b7c86291c923b6436c27e9402989b4a1c62682e0a27b012c01583c51b12030c712821510b6062c96f90c52392166c2df9311250e46b445e82bf227a1d7a291c78d0a464fcaa01c7a90f1925ae025896b27ff00ac03553f9937a0bac47753f38d1a125a9e6c4f70acd4f161d39180a7731b7c1a8520f88c619ca36fc5dd0dbe2d6a8c7c79b0bd2483a4b5c96b160125c6105853b0fc525ae4ae804b2772118c9e1846501de11249db8063042a25c44b5805907b219c43c7877710b649145128a291252082c8c753b992e219ca8c7c5ef241d44f627b855e9d2b031423180fe92e325ac30485d5278242f49db8b5b018a4a6423186750eee25c489e90a092e3031474a496ba7722c0248cc96b12e2463c48c53b9a78a118c9dc53c596021e8c9db86770baa4eee27e8b5aa77313f49e153b78c92257a9d5c9d528ad4e9e08c8016a7474a1c7f793a2a6ff23bc9bf895ca68316749a053a3a0b20b729cbc837111e058a9cac07f0102189a9c9c6ad0d66169a9c8c96514ba0bdc47e538d85ee25829c4c2bf1b254e0e15f9404a6c309f4984507b857241ea4e0c9c105da29024e4c9c105d623ca406c5a5101921f643e936113914dfe17b8a26a6c30bac47d535b818a02fc20f53558f3e19da729c25f1ca54d463258040a6970b04288532f856e1312996c77127294c2e06182e0a533031432484630fe9452605d914925323bfa791c79f230d22f623084fb239a4aca2c9c1490b250ac61ca8d61117a0ac2743d351220935de7918d77056a3a1a97fcd1b01ae3bb261bc5e9186d43ce14b88298e5e0e4a406c29311811fee1cd8303252e20a494244bd897a43ca17ec7fb101a0bf296dc5bf044d4b3e12f865d057642943fd880d26c14b36164828aa563188428e8420a4e710ac8815231a2ce46b420e5209810210bc20e51bf8b46167c300480384aa200c02690548a1314248b3503ba71210ac1e9800b001a40ec1f651918b724eba879c6890a2e125a86bc24105c13df636a8f7c8deb1b2437a50458a061b0a2e6c5cd21ad0ace1598635208a43ca1f2c64907ca11123ddc7bb20e545ee2ce85a50d854296165828aa0ef0664492d47f12494016254917a9d4f1cd41d94c458aee48c2620c5a30b3e181a61ec10d026e056c8c841dd93fe0e3c39586c281d308440e840e381c607740744c378f36115ca284c318b36168c36141df8736077a0aac29f00fe0552616c519092120563ee881495272a4c8524c118b024b125f9c781121a0d425edc5ff0ce50fe67d28fa107f23e7a5d6c44d0c7a48225c6c5f70bfa169a598c779071d2c064ae89bd05da289a565d273000126ee2d985af0b6a40124d9c59b07dd26ae2d0859d0c01254e1e287a70c961e32448c3c3029a4d54425c6d5069d1ede92281cc8823456433842f9a71a08ea119c3c3078a0c0c4be422f851a0f041e183c5175a212c1178b8d25620be458089e517b610441198acb04ba0b14608836b1356254c19a827f17e5104617c89e517b62eb411792b118820f043c4877707860f1461e86710cba26ec18189b2846708cc17c89e517b62c045d6822f25622e3442583c1078a0b141408c1106d6254a119cbad051a097c11942f9975a0a34208822f171a31045d692b105161fec3f7828d1d4e30b417c8c31045e2e346208bad25620a2c825888d109618541548789263230f43db91bf08564f023dbc22f171a31045d692b105161ffc3e3934b0116212c1548acb26ae4e5a17cc22f171a31045d692b10516412c44687ff0f6e1f1c045861510960aa49c99319084a30f49e08acb26ae4e8a117c84b175a41dc580822f01ae2b2c15f8c11259a2f6c61b8b30845f212c11782bf182108be425907716024b345ed8b3126960aa41178095186e4d5a117c84b112208bc1548bad0f86203417c4b3186422cc2448cbad051a104612e825f159608ce5bc8c3c845f0a341e18233045e27a2119d07716024d2c42582a9175a08cc17780d715960afc60892cd17b6104444887c7098a30dc59844c58042066404c44119882) (ReplayFast.packedGroup 6 0xa5c9c9828527ea52b253dc0db15b20d34360868b17b129b606d8ad90992040a532c2b518a51ce682888570e71275e2dd8275218d266e4cd8025003e2aca4cdcb33003a2b321f8c5770af217541f846778ae615e423786769333175c302494185fa024a49fc3fd07ea2b3249ecac907ee305a432c865186a0fdc56a493b988619745d7486587e60fec566442388462e4a0d4cbcf18ca2e7c32e82af059606a242cc2030ae607c42bc810120222b52426c50306cd1d9e2d78025079919de8088bba8c2f311c64389d718c914362b985790bfe11ba081c70722b9036e081877d01b61dd429a875c8207036c286853503e207e42ba847b254a040a228c30122ed036e28685750ad2143406d8575075a14e206dc5350efa1dd422887570206036c8dc84db0a6f48a42dd809281b71dd43be853508a21d5c30b80db03e207e429b81cf2452167c55645378f0e1dd4873850b8b7619c2228c5350cee15cc2ba85371502266c2bc893d0c2e250c35c93d927ca08ac228800d001e107456f8b070a162c2a228c19b08a119de0f881f927b24f940e74569a66224a229bc5350a6e216442645378ad224a406d87670a6a15d429b85390af219dc0f881f902660744898835f0aee0eac5108a1d13d228148f4918b0ec51d9e06d8535127a14dc3b3893d0a6a21660f881f90cf243a404981ce8ecf19dc0f881f9283a45742ff8365081e2fd42018ac48cef1e1c3ba85730af201a4480846917fe0a0c33b4539944614e451545378a6e0d5406d853503fe07c40fc81330ece05c455b87870eea19d2426c9290ad315d499840db8aea036c0c8893b127a1434532893f0a762a0c31e820b0aea140c542941510ee21cc431884d10c9040e2b9857502062a04546853d14e5036e49480db0266143429bca1f0aea143e29b8a228a1b15cc51241038206150c29b8a86820729e429c8a7081b714d40f881f901b6073c494853503f207c406d81cf0a1a15d449d8a65020615cc2bc819b08ce2c22286c1030a6a07e40f880db039e15cc4a1819b12762a2431e8617127a1df43ba875716261ad454587970a1a143c207450d8aee15cc53e853503f207c40e7893d0c2e1ad454586c90d322a942ba8a810ad2179425c8c230a1a2c2a30bc5730aea150623d8a8d150215044a1447b9342251c29c8940820714d40fc81f101b6073c49d85730aea15e408180db15d215cc4cd84518c2e2d1206dc5350efa1dd453d80da8207299423d40db81b62d142b985750af243fc08189990c5629b4228847a81b714d42b9885927c2036c551810327ca2faa551c53510b2036c2b9857521fe26645518a2a97d72fac1928c8695474f842ba85430a7218ac5388beb064a12e464349a18a76151c54340db8efa1dd406d875690b315d42bc90b70a6a1df43ba89a118c629ec2ba8579216e15cc08190ff133218ac536845110b126864d0850b0aea288a4d0c5350efa1dd463889a114f71d5c9da875c934315cc2ba8579020643fc4cc862b14da11445514999933214e44d04a678a1612845384a6588a2251429d8a82927b15d453d8473927a1514239493d928214dc49e493b8ae615d42bc8a6514ce14ec49d5371807a00fc23f4c7f80164dc261ccc3927c22f7253dc573128615cc63f8a72927f29ec49f54f78f024beaa7ac3c10ae61e8439386b6a10b0f441e7800b210953ce95d91590ce953c68839288a9df05bc4f854eda55e3df481142fd8b760bf2a75c7a70c92117c33a4c3786b230da072c20d01c953a60ff820300ad539e2db86c29893014c62454e5a48a073aa71c0870c4a0a8aa70c4210c421d72a6fc0cf1c49537610791350399536e06680169eff08347bf5193872608141699192a9b30274051902ea99f1544a6742fd84fe431a156c2ad05fa0a2a240c1090901535e2eb85d515cd291e0178079021e06b403481e915d617d40fc81f703ea07cc00b827529ad28ce3928758938f28cc4e389f31ad2291a495c91f124224ac6b4892ea9af015c1f484f71a5d52f603c94bca9ab518433847bb8f76440c51754618f021dcc389523d84e248f41144e7b875a075235bc5d91cf511d635b8474a10717a49754931a0b248c44989082a4831cf40b1520b83ee51823ecc6cb0fb11bd63cb86f4939f1c9492048998196226216ac2d5139d30b63488c2c87cb03341f250d78c96435a802c5b52009469e13991a692a715cc4a9448f830e123a3f1c20b0fc51c5e38b91f08853179421449cf8c3e273a331c6d90cc53abe344920a8bb7176c757462d8b6618b2a69c0c50fe9534622f91d0a99f060c10792a4a84b008c49352658a021592459d013075d1ade35b88b28d9b1b34a124557842a155c02f92dd23da49922abc0fd230603048f642138426155c0e7409b8f32026aa66d46f028a051c8f691f8a99701a441654c98caa3fbaa63c4e523992bae0628aeaa9871bec382878ca983071ca5fc07d23bd25261578948a973473436fc6df11853e3625584a51f1952ce3258bf2a95b1b442f154ab8a0615728bac6490f461c4433b500d8c922a7e38894aa90631cac397900c8b9f173c41845498a7e15242a28a9e97972f2c8ba54ab8f4619c24aac20b041223e243ec87d12a94e36299852d0e4a159a520ca41271a23caa54d4a91a1a0ff47d254a987ee0fd468b54a587fa3d9aa4fc7a3230d5256321949499ff)))) (q (q (ReplayFast.packedGroup 6 0x1e1c10182c1045643a42ce827105c24d2a004c5750aee024c4a082352186042c23b832d08362bfc60d81090cfa103c2d685c50a1a1fa42e08ac9003a4dc40048075187e30622e0c093021611dc196840f04fa43b48e48c130b360fd49fe8c16883715d42bb8093128208d4861810b08ee0cb460d84a7021219f420785ad0b8a008420d8b8b00e214343f587e710661ed49b88ac904fa43b460990f7184d143630a8c26883715d42bb8093128208d4861810b08ee00841968c1b021219f420785ad0b8a4fbc60c80730836304c87689db04fa1a0c6138ac9007a4e2a20dc5750aee024c4a082352186042c23b832d27de306460d840f0b5a280441b888f08362b2413e90c50552309c83f865d1755106e0858403081d08d60218bd9065a2c9a085c5bb012609fc114800b07e22de4876810b065a24f4609410b8b76024c13f822900160fc45bc894121da2acc59983f71669024e02184750f0e1df410181ff0eea15dc0f881f90f0615d45e990c31802024c607867d02162fc41968b2b08ee2de42dd922913ae2b14154835116aa0b845d3929307224fbc1608bfb18161d6457d80f90b62184c39f80d7210223a411a88e08217042c23a804317a61e1c10185bb08360afc1bc8679045609d400682e1053d106e23a810b16f22b140218bd310ca2cac00e85750aee430c60081090b7643c457d878704062e1c6058ba720aa05d45aa82750bae2a0c114417580e200f40ba410b88ea15d42bb804317a6430c6008093181e103c085841b08ee43c42538afb0a1a2e1c60584750126303c2e285750aee010c5e990c3180219f406d8ad9098220cc87b808d17e9143615f93e2883711d42ba857700862f4c8618c010126303c20d8bf50946302c085840f0b8a19f48788afb21ee20cc2608b87057e0de4115800d001e0a942d28316883711d460587350126303c20785ad0b8a15d42bb804317a6430c600867d23720aa415f8ba7170e1974260861516d5042e0498475181e010c5e98c0b0b3a103c2ba85772186300423b85c117ea16b42e2867d0aea15e420d8bfb0c264594836410389921b0a049c47500862f4c345878303fe29b43d7822d06a20c540079023062616fc115847d1656103c3c3877d0eea07c40fc8bf107220b046058afb278a2e9c33881990cba2512021c043064211d41918093021611dc59580db15b2135c081409396921434049410b81b62b6423b870909924572021c47502160c940218bf11856036c56c84c927ed010e085804308ea0c94607847d81b62b643aa93f08087042c23e840f0b8a0c9408387870406233413e9361270643b48e491a520aa2e7c623859b162e2f3c8d38071004a4ff45be8c570596097c02182f8919b042c06d8ad926fa11f4207832506022b94466825904e22df45e788db21e22c5c06b8403188e46e415f8b9f17d60b2c32e82ac91b717042e348cd88fa103c19290ed0b8f100c623447d864a2de42dd827f21da08a400583f11546036c9be8ad8821711d423e810b165614de23b8787040607c45bc85bb04fe41ac83c8ab321e22a1c82a8b1f15d22c8c07c82cb04ba035c466410b88ea036c56c85c701262504600810b16f216ec29b89d7158a43c415f8c0b16aa2bec5c38ba70dcb00f400d807102eb05d4852450d85fa303a23ecb2f08ea05a45f8447581b62b6423e8a7b08ea14345d186e516460c9c5d587550e0e2a72372c5bb2466135ca76450d88ea11f406d8ad9063a0c6c59186e5175511d60f8835514f62de40ff817103e20d5423e8a7b0b762de406d8ad90efa080c0ff857703f21e0c2ba923309ae1b941a894ed071e143418d8ac111b603e457b80d711e6238c47588f708ea23d246dc0db15b2135c2b9857512ed14362dd923301b62b6426b94ed04061e1c17083550f0607fc1a886e523362de42b9857516b22f6419a8977159207c410180f915fe076c06b85ff1b4d11f653d85bb16f20d5410181ff03e21e0c53e822d06a22a2455290c708fa0c7c19488db21e203e44328af717461434560486581b634dc56c450d86aa15cc3c1857901ae369ca48850d25422c6480888651895236e1aa80350f0607fc1a88b790efa07e446d8bd888fb0d5453d85bb154a036c56c85c7006a2a243c181ff14fa08b41a88b790efa07e4639847d18560c6c5f688db82224a4c1c88295002e4a84a74447d95ca00f45e7822d04061e1c170857703e215d487882bf01f22c5c5cf8c870036035c03890a505961ffc46e88db08fa1ed2552c35503fe29ec5bc81f102e12a8e5728c4707ee315a544c35503fe29ec2dd8b7903e2487253eca7b0b7629f433c922904ea2df41958b1a94fb29ec06d8ad914fa0cac18f8329150e275c5a88d3716b12a1e2dd878704062c6c59782750bae0afc11490551507002c1294a7d94f616ec3c3820316fa275c13a85d7169208a4193800b18562aac1294a7b8f0e080c207847706560c9c53d87af0d0611fc6158a7d057e41541fe91a715c929f68dc83f5188d29ee2078477065629ec1938c2b14fa1e0c1aa87750e2607fc116835101261e1c1018bcf05c240a4a3786711fa929f616282bf162e2e7c5e792cf190d29ee23b831d064e16fc116835501b62b642b98575099229ec53e8b9917b129f606d8ad9099216fc3c181ff06a21e1c3be81f90d16409c18a83130eaa003c1c8822b0452) (q (ReplayFast.packedGroup 6 0x1e0e00494c28efb002485a477580124eaa291c0090a451d8600493f28dd30024a01468d801230f2319c0090c651a16004939e82ab00240aa468380122dc233bc00911210f7e00483de8cb70024855463b80122dba31bc0091cd9186e0048da08c2f00244ea45c780121a322e2c0090d0917060048e848b5300247524579801246ca2bbc00922d515d60048d2e8ae70024837453780122e6a286c0091a551366004908c89a7002491544a780124ae223fc0092139045e004811688fb00249364479801248b2023c009008d0b6600482d888ef00244554475801244e2211c0092249106e0048760881f002486743f18012419a197c00921310be6004863682b300240ac410d8012043211ac0090f190816004820484070eb40c1855324b107fe00480a3013a40bc053820f078a030c1029403248a090c9d841f9801231241f64003800e000c04a41f18cb641f20d4c04904f6474a0bcc5a30b3e18120bac17912e1042e2cf860281b71444049c59d21cd01d616090e8808719f4260403f8b461b02004c03f0aee15e4085800907b24fd4021817509b208aa021c0090aee15e42cd83e88013024c0b780430b76042c00480db15b201d40e5878704061dd42b981f10af219c407c846d03e2080c07c840f0ae615e48088859080630d2021c00901b62b6403a81cb012625043c3820303fe1dd40f8878318ea03e4021871120d609fc9e2822906ce003c53f8675228e180c2d194ba8087024c63a810b081e0be43ba800901261e1c3388c7501b62b6403a81cb0086103c06d8ad9040615cc0f8857901f24bf43744043881e16ac2e2800901261e1c085803f072a250429b82030aea15e40d49405044a08ac138800d05c208d402181f909821fac30686130546108a0fcc8330ece24fc6174043808619f461c840303f106a600480db15b201d42b9857528a9042e06d808d15b100fe24d883b007d01d606d8ad90ae615d403a849b0abd00fe0498941007e010c2bb857502162fb4861913e8217024c0048395128214dc02184a7095e30e203ac10b012606a483594052372103c23f8075157a100c5d740758eea1e1c049906b0ce2103c8dc9405040607c41978acd1276310c03a80f916060aec06b88d680eb00fc8dc8c47008630e433e809320d6103c2d685c5006201d48de8b8f18660abc30d432f84061e1c11682e1012641ac2078941280a46e44cd87750ce2100c570865d065e00c403a91bd15722b4c15793bc865f024ca02820303e203e47ea41a9812605bc3c3820300120afc82a82c50216036c56c877503e203e40d4867102ea131c31d8e9d176505d60d4840f0eea1e1c338817505f32b842018c4282eb024c4a0899b08fe002415f82c5072a14dc02182f9159a2ebc61c8b03171e04240ba42f988fe07c41018009058a03e433b85ab0b8a002415f82c5007e010c2018ae503f22ac455c867d226506a600482bf058a0aa40498941254206a45688c5517662c145c88c2f133601c406b927521ed042e049800901b62b6410181f10af2042c207871102de41ac16280f925e6024c13f87870eea4da2085ca9b02161e1c3ba85e50cde0ff442c4235812600fca0291b9154507e62bb85751582430c56b41a981b62b6426385730aee1c44283410b82de024a01fc47d0013010c06d8ad9001200fc23c93e117d900fe00480930086036c56c803f17da4d842df8ac10216103c20184d317b9042e049804304fe43b41148bdd00160fc41fb8bde807f002404989410efa07e411a82f90722042c5bc827f0b7643b433c822913360aa4005800f00620fc49f38c57169231cc58b8b9f15ca311c01f810903324b1c3e0942482171df40fc82f9072208d400481a90116042c16391b8821711dc01081990216024c4a0827d26c243b48628b9f188e44fc1548c53190d06a6207877d03f20be41c88009012615e4197827d26c200ac8e48b17247a16a42ce8c870d0642a40d4432f8efa07e417c83910012036c56c810b23720cbc5a582c6865f036c56c8b11162d042e207810b0b8e2b92085c09301b62b6434585bf02150be611a8009012625040f881f900ea073417c840f08ee0cbc34593610b7e1ebc20d847515624fec2018b0288eb080c04981f126c201d407c825908ee103c9f780db15b211d456b8ad3157a01cc99787c9107a14342d78a008a1b134c56644758f5e103c2e2847727de4dc42868475176d143623b819901ae232a23ac07300421a2c5de81090f5a1eac3f787c1254e0ccc18a800f1b260aa4262441b845a11dc20793ef0f0e080c3ba81f121da08a44cd800f062a19c407c82e1066621f455e8bbd15e62edc9b890e10212508a197c07527de0a1c049894115da2c5c1978ae504fa43b4862913f0552321c30b865d179d0cbe0cc802100e631cc0849371179e0adc99f42f98012024c5bc827f0b7643b4114800b07e22a8c04980db15b21a2c17c42358012024c4a080db15b2306c5978c2b02121a2c11a82f98e1213249934235846a01d457f93ef183201cc0498941165e00246159361159200740218475065e204c40d878704061dd42bb81f1081e1ebc2e2937104ca0be43da82c90fe64a9c9428671175603e4a2e4235801230ac2df868b0126036c56c877d03f20e44085d3e70626003c1148361240d00260858477065a106c57f807500122e2a03ac0310126) (ReplayFast.packedGroup 6 0xaa40618511174e2b441d791e5042a00c45934ad187564a0456890f0974f0aa4061851100a207fc1db4511805609cc288822a974712942578daa973f171c5cdc11709292e666a78d53094635425c8c75304692e2e35b83ec970f2e1c7098cab07ee386a5c3cb8708060fd46534b87994a0ff470546dd8dba1b642d34b27878a0a6c1bf8b23a05e081258fc7291637062c2984b178c4208d2581cc45226d2b462ce8b3c93eb0b4c14d8ad091c71b8411a42f591c60bd44fa48058efa047a1fdc11709b50ae611a839309a61b82155c7010e1e08d2028c2a90556014415c85bb218242e400694a1100a0a8c14f8623217a0f0431942b985520aac862805105520aac86f82b9163e2c8c9a5859d2171014615482ab0cf20aa4155805115a60fec86f8b2305520aac874405187f60aa415590df162e2c8c15482ab162e2c0c32586730062347402880ae962f0f1401587d322e2089c061824d0b2622ac2ce82e520aa020c152818512e52c0e1fd82a90556437c55786a51606014607a805095ab19cc8c39173274d2b4e015822705ca4a2417080132351144617282e087f70aac15490c505730aa415590df21d2144215bcad3056e343c1f98d0c856f0fec2008f9e85570aa48dc82ab15aa528458d85bb18ee09d413f822b2452002c006800f0546168431182b7170e2c5c1fb8b911716225c1f78433145e44d459342b785522b5415594a1163616ec115800d053e0f0415186230b4220140058c7723720ae415b8d9d192e10041fb8da91b460be41f7866d15d12c6e56a8b1b00d20bca58dc2ab055246e4591851185720adc2884ad585560aa48dc8b1b170e2b542dd8c7704ea08ac58b92870016225c1fb8b8a96934a1c2344ad596360aac15491b9170e2d24015827304564a1c2cd931117160fd456a82bb1f812d261558b1b055246e4591cb49162d2c6e15582a923720ae415b8d9d163616ec63b82750456325c943800b112e0fdc6d14b1b856e0ae41558daf16360aa48dc8b23050a4a1c015822b0b364c448db4b2385560ae415b82a92372367413993a896370adc15c82ab055246e413f827d0a2336749d48dae85570aa487393e50b3a16ec1728b990a222e6ca518b1b173e0aac59194af0dd63f141578ea285570aac15c8d58973f4bec7ea4b1b8552439c2ce8b990a2216ec8dc8b9f16462c6c58f83ff01e63aca5cfc2ab05723ad475583ff08063acc0798cd697370aa4873859d173214442dd91b904fa2c7c15582b91fd52e6615490e705ca00c468e80af0552439c1728d1d0b3a00c498591cb04862cf400b818517270f1481788aa97230aa463b8b171b1e10045bd8b86971f2f5c3ae4b8b9f5e0aec6c64b879f4e0aec6c54b7d99f63d541fb8f5696e332346be83f71afd2dbe7ad8cfb08023d525b5c1ef040204025accccb1d1e10047464b45820208043a24b4380fe0342597c7770f1219c258fcb1f16362d142018b2e92272d0c11743f987f2244c7da83f51f552d568198c6696a33fcc7e78d2707ea34c25a5cccf16963ac46684b4b87ea0fdc66a4ad595aa36425a4cb45057636442018d8a968b3f042018fa6966b1b3c3894b3382b605941024ad7a9522b5c7cf4885910a3612597c2af1d3d2cae9b28e38964f3f1c151838f0b4a0c52591ce9f055e3f0258fcd19055e333258dce9b055e3e9a58bcd190576323a589c8ef05ea289a588d46125f52c2e2cd825496131e7c33882e500ca4564356946085e7505c47741ab85520bcc0d54b078ac6159c3949440960b4e342af4b0385522c1415d8d911606323a582cd191f822c0e13581aa95ff08b41468205206216a257bc79d0eb1014601880c3045a0a3485c859b0b3a0b9468e91cb01660a9457b8051094d2bee0c2820495ef0954922903104092bce009897295db07d40f681d095d313ac11a4ae58ef21dbc3894ae1838206d41024adf89b242542ae4ad98096440c6264ad79f5a100c687485b841e216a56ad3211b152b4e7d58d1307ee3e82568d02f0dd12b369f58a26959317142d34ac589da0faa560c08315612af680c83909573108c12b4ab782ba2ace30b80ae956305ac0ae8204955b129c0594aaba48a0812552c79d215a1d5a551c061041e49140e84a9b86b227ca544c1ef040203fa543cc1f08b2369a53fc7290a5529f63b887810ce929eea4683510ba61802536c4d3062928064618f7d0ba6181a293c52724151a0e7be88e90c0e174c34142b38c2a0aca4edc385058d2756394853090630f0441882349337047c9704977831225c60c2801690371924a4e4157805e055c0b08617103602b40d68046928b0dbc4af874692831d142b7493f88c64192242c485205924f6107805f25be081405f80eb241a073a0ffc211018607fc07c493b83da47da474c3c302920812470c6c70ee24844a0448dd8422129a46dc5d511a5235e1e2814b041e186c42d817100ce4912466cd1b01b23ee2455c21501860812448d1f11b611cb6209872d244a111a432c29b0312486482a485986f2418a40dc617005e48340564813846a1e1c4e147f3a2f20b8a3f7c051009a08123f4c02b25b51f9e2c5913d14591ed62ba81ad04091ebe26b932487bb0f743d78e2b0952383a3d7c49d093e385a1eec3dd1c5d1eb604182048f1b107c20e86210a5d11fe07a847e801300248c947878012312235bc0090d6d))) (q (ReplayFast.packedGroup 6 0x30d46534cad8bf6439a653c4632212314415482b117ba0fb42cd85a1296a08aa64bc06916f6014438e8c3500d22dec028871d055209fc51d8215188605c2647cd731ad60fd46b64c5198a2036c028806901fa323c3c58edc991f036c028806919be31442008ee298a3036c0288b7b1dba31447748069191d321e5bd8edd190e323e2018cde990f03cc07791e498eb0fd476e4c5181b62dec23182a90bf617d41408c7518a20fb263ac05117ff337c76e83f71dbd0e8e1d083a312711d966ed94711ba1036e15480db17fe31d4018940f042a19cc59780ed055e23a4817809d076e4a8c3b24c7597fe30d601882a90bf608aa5ffc0db00a201a45bd8c35212e2ffc2018e7d1ad60ad477c4c738b5e16ac77c4bff80a242ca23fd1e5018202fc14291f9220600d4955920d20721c6213dc0511aed09e602881ff9cf23b6415a8d6681b70aa406d91730c9631cc13d847f04f207fc5ff447f81b645cc639827b00f6090c06183c518ea19cc23f8031105931d606d91730186435c154916e84f709ec4d74c73a40a036e15480db00d20aa4a71929900a24794a2385a1138a30d4638cb7b0e3930d61548c3498cb319418f832b1bc93196713831d1e950bc636e834e80cb46ec38c405180a201941784b138106502a54bc6dd06a501960328051162502ae89a8e111871019605582a918ee0192179c79922a24b4a032c0ab04fe019405585fb152d019617982a9015617fc032893b04ea0b82172c5c505c9318e28091a298af189c2d342f385e6014602880ab18ab0aa433c4c53a2b64b5a626c5bb2171312e2db874b0c6d2ebe1c9872b175d31262db85c50d79311e03e8446988b121c433405180a202ac1548c438b7648a2028c051015609fc8fc4c3f80f22cca613c15b10cd01460558c2700a130f668f90f09873175c2d44c3584fe17eca404921926e0d644904c33834e24aa617c2af185700bca5e4c278b7643c2397c72b0e5e2e324c9c3c1046a0cbc4c94c198c4e46ea591c77918312bee7b88d0907ee3dea15dd02f15f503c607580f1004e4b7c04e8b2281570aec0558c1f85524312055cc1f0155308e273811e983f01a415d4c1b822e12621c0c6230701306631386dc982704545364c0f8e624f7a584c79f0ce12b36593857690cf185c05942bb857602ae05582f28a6f06ec433438187020a8219fc5c7092905b60b68169039d0aee56682a9161208445758c0f250246e415d82250b36271419f42bb8552303c8dc82bb18260aa46079365159a2cbc5848a3b0a6e19cc1088aeb00a2440c43389c307da2f64338859b0b4617741bf876f04560ec40078393219a0c5260bc6a314b1304e15491b9181e2b34584928104222bac05594470b42271415d4c0f959a2cbc3398b0900a2027405181b3205e0aba584cacd00a20aa4584949917fd302e3d194d4980307bc10080f896132b3402882a917fe01941db836516112ffe338879f076d2fee14f82a1001a16741154867a45206bc4334bf58b8a43aa5f8c78707dd2fb62e286c10b361b825f5c7ef049d2f7e1578617031d2b360558acc97bb002c008925d04550aee5a882bb043d2f6610881ce97a716849ad4289806a0a223b2c3af0eca0c548094b91806a40e42658b0486ff1d345c842af81ea03b410241aba8321242055c0ab03560dfc84391c30fa502ae5e9837f01560aa455782af25d92f4e1bf9087055f0dfc8d680ab0552440c86f82ae976f1b7411a4b278ef20df41a74ad3809a0952442c0111109219e2cd81f8867f2edc10fc21f10ce100c19f43b58f0e0faa1bfc37f076a02ac1548ad2876b02ac16982f106fe06ac8c3879f0ce60f1402882a900c603dc59383b515e74b7c558437f8356461c3cf877100a20aa41bf8149076e0ec41bc8af30dd12f3e2b38563096a47ba1bfc1ab230e1e7c3d1864b015601441548bd3055201440d591870f3e02ac3d18bcf06fe437c1e282d320562edc814868516e10dfe1bf83b097a70b840f681fb01960edc1b3861b22410bc6178895c979f014405591a4835702ac0d54bbd8366028c5c94bb785520aec86f8b5096931e742bb4b0b844608940058b0a95e70b4c1a946cf8c960f143d186cf04692b562118254843f365c6cd83fd192102ae0559187043e1e9c33991c3235a11a254dc4ab07b927d61ee84af1ffd264e39585a6910b002c5794511988a1b6c2d3421f843e02ac139928715a90bd654d8a58843f02ac791821e853b100c1fe8fc91fa2127c7e5421f815601441548f89230e1dc43b787a7076e0ec41078379053a0a6c1bf900f241a0bd41428453048a27d4018821f039e169c87284b50d2d0bd602882a9076e02ac8c381ff0f4e19cc1388b4885cb171c26d40ab8552144444280ab132601445db9043050a091412182f5179e41543bd82e528c2441c5de868b20812f3e49d80c724190bd615491b900ca415406382f5055200c40574993910a030c8e5941b25010abe5a582af16a12216015827305ba0b9411540ab855246e428883c500a20ebc1db8727176e410c1428245177a472c82a81f5018e0e4c05582f50f3a29b4088893a85eb0aa44c982f511092ef6032864f17774e4ca304bb78a2209c49768b1297670c3c1c98baf8e5e169a5d5ce311c2a100c6564885910a0aec7cc4ba780624e3a288c51116250bd61ac82f495a312e425b451180a2) (q (ReplayFast.packedGroup 6 0x2b044b6847b1a0a3e4c2018f6c990f0614157432f824a26e44d78d8d014a027c05383c1034e1e8c33992e916d203d40768713065e1abc2ba882c95032cac4dcc125034e2a049b28ca913720a241c749b995024d946c681252362069c15f8e71137240a45aec8a112b90a2651d91e30512458a4dcd2e90f462da4389832f0d5e26e2560c5630a82341476a826b1f252a0609283c1005619cc077805f1501130e00a81890985278e3d18712824b069c6c689e3024a029c560902907660b0487691c316b930ce7b08ec904d633ea560c9af024b278c0d38d8d20522b0407e844921da30cc163828712b622848158e7116fa51cc9d98925145604945024c339582069c4f190291b1a0ecca398e711142256a5aece7116b92b066c68673165e03bc8e4859b0b3a44a48b98c33058e2b041534c3395e60eca4adc96512b2256c0ef8966979f00f44a4c5cb12912d764508aef1ec233ec2018f54914332dc4504a339f0e394c76849e3834e36343d192e90e26278c507c0a5260d278e3d186710c8e19149748713230e32a449f8d8d0d5e16fc114919b204e4724006868926ca36cc20f93990aba40d20d3c1a708ca4bbc10c946b0ce646443c486470e2205bc1b39351128115964998399141d123e247856487e70fcc73441a7834e28924f0ce3f179e4882156c2cb055927361888a49062526e687c902693631d7c519855e8417278c4d889e103be26e20d3c3551d0a069c4e6821506ca057c13f8d8d014e1e7c2bd867319522cbc8c38671089203b41028041165645043ae86990a6a13242af818d16ba24a4105857f10ee22a4a1387990de21b2c1cc89e696bb321c7744b2b858a36324e6ce85034e1e7c10a816f06ca200407e8c0126ca09fc5bd92e9195219c440980410e39069e742857b06aa36340d38b2b014e3d5c10a836502d2057c5758b5d089203b413f8271058208745bd92e919522cbc8b9868502e627349df838d0ac611ec8488add1d692736053808b1c5e30cc94e89cc9c5f251c6d6c4f71ad130ce10a80a7011615ec4e684f71d1e159c27289f51486282452281df13d92736619892b939a24aa595c1a71d0a15ec6c68271058e45cc13e827f0436087407e8c0126ca483c65483d3089241647368b2b1c7e08548f181690a6202fc23d8dad071e424456e8f5a9b5b11ec1538d690b424d0427b81f915262b5c71790771b593d6e4fa84db143d3ad64fa84db148624b4a3c8a449657069c0b78169165527361d289cc927316943118c1f0469069e7368e851d6a36347ab82c32386029c1ca857b06aa08540af8aeb26d60ecc0d3867324d629f480c8e0b0726424427894b71ad1069e0458449055e05cc0c6847b034e24e4a26893687f7062c00b856307f5315e8ac8c569eaf0a0c4d74eb59d0a09fc1ca8e850af636347368eb501fa30049b28a3b0892118c65492e923c622ac6b48f5709e2424427b82bf04360e4c97083b3091615740b64f5789ee08541aa857b09ca07e42d0935b0a6615740b689471d9b28aca268a289d6b01a47424eb38a8628aa758cc690e124502755c71106cd3a962248d689d4751fc50249f59ffe27d47ec83dc9d3f159c4ae8a1f1a161ee413587b0928f15ec4a34e8f9d721c6408b91ec9d0b0d9c736c7110ce6112423187a3230e13f46b4c9e9137a28846b48a1c9b670ecc6d982c69c7f50a42b14e39822e1d824a3cc4f0a8615144a34e318d16409a715cbd70469386e2ff879f165e4ba45b48b1108ee4e4a70ad1030baa28bc1f44e0fa2b208d2705c8972782477204bc2cb012d36c607b80ef0409144628882349b5f1e8c5b4482f905e426a4cad469132936aea0883109b530cb477d4da38b2608543f788ab04a536863cf875c9b3b1a2408f4c2b98562cca6cdceb92555365e1be8312883b021420e4d91813a53126c7c37d0c75363606d898c9b172df439f863091bb0edc46e83b08a3314642ae4d859d960fcc7664d7f8f321a9c8a7914c9aef17149934d618e4e45026acd3c324d22a3a6a8c77b0eb9353e9a9907c98331de460c4d37822e125a698c8e903b2455a459c8b3076d34be1e08a809a5728b49dc4d27a5c644ec6074423851a108a68ec5a10b4a1b841974d198d6e2fc215dc0270576005a540c977156129360f9808920610e1e1c38119063128e61c8818514da0e324fcc18b23b1273651c89f9149a52544e64943862a410229fc473150229cc29f89428d77171435d46d78dae264a36dc6db0bc52436325890c9a273c446ea83251d81137e1e0820481b7036c26f86729a1f4e4c3ac4d0789fa2952668c02f0ae91bbe3778cd1080a10047b74cd7a552458a668ccfd07fe341a541c2250446166c5414ccf8b36168c35d4ccd8c4608d2653c5bd07a52b163c38ac50409325e7d38d1908063f0262ac21f16960ad45a84c519dd2337c2018edc96ab3ba466f82651c7d036e26f80db16aa118c02882a921be0894111859b00160fb438e4c359ace3b6415e8ec889bf036c62a42b18562014426f8d60983f174c3704b5581b6307a1ceca05073a28aa06dcb5501b60aa4656867296ab036c92b4aad845e2aec2018bc49087015c92240db96f6118c62880db00a20aa464b9109194e00c407680f5186a2cbc6548aad268a439c9f2859b07da0fa40fc84e5257a06b442183bd09b63832556c07b26462d545564c35992e) (ReplayFast.packedGroup 6 0xf2407b80db02920294110811325d232a48f0835313464502216c113079203dc06d81490d5e03cc2318d8d014e08849748ca906a6440c1608b7b071a0f5e7518ad68227036c0a48221022608f21e4cb2b01ed0d765158547125105b6906925481ef0d749b280db078628ec45580f70442044c6c692e9195247841a98da30b3616842d1847523c602fc9b28407072a0d5407e8449091a05b429a8ecd14490d7606d80f704424ba40b791e081ef088408980db01ee28ec11ec5bb18a6181a07bc11301b608f4335866d01de03dc1ae81a90b761a0a1aec1131b650c364ae835d145108f6110948501b629f408983c306a6175c82b8da28443036c1e18d8d044208f418680a5013e03b407980f520620d8c8b185030f690c3611087a316d2044c06d83c3061a4d946d18f7c861b08843d18b6901b6044c5bc918723aa3df211ecd8d01b608843d186750ce617e48ac830d0aad088608980db078636340a486af08c61ec49748b7b047a0c241eb8221014e029415782c523da08a40c6859b0b7e51d423f834112ae0fa40b4856309ca13dc2168a1f1b760f241de447f8ac6230c02a8ad708fe289423d83291fd111fe2b188b908f611fc57d422181b60f0c0a486af1b1a044c23187b125d232a411e830907ae0c2c8d891e325c2088401a9159137213641a08a9d23c6030410a93c5017e4d945bd8449090a0b1c82c829713c22462242c0c116f60afc24286271c7e24662d385310bc60fac27284f70a7e3a7a242c40b144a28744de8929090a28aa1ebcdb103124b7211ec14907860f5c052823d055d179e2f3912687af085448c91e3100202dc831892b0452003c18b85a307ad24ae05b859b07af27149628a25143a26f45108a290c860f5a48cc1490786018c6d8823d823208f411447b18d5e085408980db07863634335866d188216ec303915b0a1a1a0c0769117001e0c5c6c789da8e8b128454d8fdc8d5f044c317c6731b1a155c007911688ff362c52d442d8ac624621e4c25f0f610cbe52283a512590a2634a927f20c5069ea138924824b305c52d411380d2085457580db06be05240b88d8d0226029c0928503085a45da092c09f06be01a410a814902e2049412391ed2556141c0889072824b0d7c0348215029205c41428a2f0e89044e09280db06be01a410a814902e203e406080bf2556044c2ff91771c622c42089c0db042a01a407c80bf06be05240b880c12556044c6c6412580d2085406d835f029205c41e18d8d0f3e386c09280a5013e198c31794f2824b0d7c0348215029205c407c80c1017e4aac089c50720e6044410d92e081b70494089879f042a01a435780f926ca300440080c101b62ae461c8ca881b704946c68113065e069c03486af042a03e405f94cd01824aac283920d209e300451d936502421e7c49f873501b6034c32c82851a3e22ec5eb88970512086c32d851121e640e4993860d0eb20e541e4847f14b228dc4908a13161a290a23fc35913ce24844f989eb161a27b21e5c4b114510f2612c82bf1c1615845b8847f0c62025c1e483cb094615c474846af9b1a069c0928069299a0854089879f127e0cbc05380a5013e40bc357862f0efe0a34597822d0e8a30f427b9141264e292409b46af824a069c6c680a5014e5334089832f1b5a19ca317cd8d014a1e7c07682af0f6a291c26891890ce111fe12c8b7b057e382c5b88561012e16cc87b90710c5d025e04b8e8c82270cbc09281a71b1a11fc2fa86af014e027c052821500d22baca66902f148e2e4c08980ed055e2bfc3c290390e8a13dc27890090026225a3a2c507249a366a089cd8d034e0494034847f299a08542fa832f0aae2dac3a28113025a29f438c48b99eda3ddc1fb8d048d5f049423f85f5065e069c6c6821500d247e48f28e9511764d9407e8c011476413c05f80c1138a19b490692ab1892159c283821b207213c43c6877923d62a4c29f85db9fc23fc41fb8d44812f3d9c04b8e5088ff04940d38d8d241e19cc597844908fe029c04f80a5135e03b407a828522060b141608b7b2386533481787b509ee2b5c295c92b138d11fe9748125241e0cbc0d3806908fd123615f88b8865f04940d387a30bfe386c8c38125034e36342ff94f729221e8c19780a70bb60a1411682c50582087414692fb17b632a45b484110c8a12341738e8b01ea1abc34490f500262f7c2b3852a8bb717fc4d7432f834e04942ff92fb065e0a149b282150bb5382e72c8e971ef6025c76c432f80d204961979029024a382c2fc8d8d1cd202941144e69824a382c37e85f90be639a445d8c01081d39a60928b791c171e7c0d38bbb8ce22b06322864717750cbe6c6832f1cd22b026d6c2151b1a1e7c49f8a7d0aae382c81c812d0e312b061978ac116f20cbe092879f230e19c412881a716ba04943cf8d8d230e32a4197802b075a19cc0778449165e24fc11485bf1562017c3ab818b1b5a157a197d309228104960928d8d065e39a605291169ca704641024e4f851a098412d8aba9c5f0a345d2825d158537b67648cfb04ba393a6d9d173196f16ec8ad432f824a0cbc560c1a70b7626e2540ca290d4628aa4dcca3b218e458a2e7d3a1247241fa197cb790249041e6f68d7d1ee23c9c7468e511ee63d9c01081070c2a16c42e74125834e363409289b9014e26bc540832f05822dec9df90290ac6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16cc06b85708227421c0898b8f0d7e2a4c7cb8e5b1f3a3a647b287430596274a089cba51aee1d7c0894f6fa10e19d40208c8c9ecf2f5c845452389ce148a421d01b10853d866cd8b7c9e831e8c76cc0db1da7513c3384ac195821362746c42f040939c624d84951029292e3a587828f971f2c5254733870a1cca736d28b0ab935f6311934a92df036c32c8ccb08ca25ba6a7c2a91d96469486382bf1b9612bc6c049c980a239c48d290c7222e0afc4e4800f1afa126c3b08814999701447368e71234a431c15f85b30c3227241c18d4f199539e61338e8c948f291c1308e789d9f3b2c76d8ed3094620620a9cb17214103360a980cc9d27139452a4e8d84b632641958cc69cf333bc1958c9c9aaf01446ab4e3780ee311a6afcd5f0c5b18b48774d5f9ad60ad473e4d579bba370415a8d4c991b3b2c6af8cdc9393323412e8d56810f021c4e4409781ae025a6bece6d1e82332e665825d1c6d34069ed80d71a012ba66be838315d1033606694669ca3158421588199d96337476c88191d9d17262e488ca812f39b404b4d0199fa32349728d00999b2ad46668b3c9abf100476842ad9abe39e467e8e51055a3a3273cd0f71e9220dc30a888f1d26490474c4d5f991a35f46af801f1e7136067658ed91ace3d0473c42ad81ae0ab2574cd87277a36021c0c05104f20e0457485609eb71de48f94f579ede529467e4f4980464db27a0c0231e7318549b64f2781021082526c1fb14993b3639383ae9d6b07549ec875e9a074adc9df8d029d3f167c115439d873a262236bd3330dae44da581d33516053a5e4c98779256d18b6838862c8d731ac435c85a69d2b185c0564e918b8e12424b4c64b12d13a2e74580ac9d1f0a5c2d34e8b80fa0a643134e878062445a742c64b251139c66848e5904ba3b62736cecb19fa09747284d999b324932573c0571cda022604492f515cd39b614c80169cd3105c00b466589ae19941f847338c461cca6f8d1031be1394e3a28314986b014461a4e4f81b611a271fc5a7183e2c5a718c44708d138be2ea8bf08c33440430c8ed09c3714342d34e0b8dba0d426f8ca2f07d2319c2ee83509baf19546eb4def81b602c26ebc0cf05c536ee90f85a69007175c4014db3846a1adc3704ca180a23be476e82bd1ad51c0e77d8dcf064a3afa1c1c01f004a32820c7c383031d1be63f791d28d0f1c0c37c840f0b8a539a332c6870e92539a315c0510c5619926d6c745062d306e2b18c1b09b5213e577884f0bd6069a6d1cdef14551a6e34d9118977b1b545de4d9d9e823ce41fa8f48977b441c5de4d97925a29141cf8a08950b365c1f7445591de115450e4a1b94361454542441d831610725decbbd081d366e51583a51251365e86e86b69b1f459c22141eb83e607aa0e1c1c3036e08126c6c44123e2193428f4d858e9614326a2c1bf03660812682c7811645314e2cd918c93eb373477683251d7923561ee89c08e8b045472944ad955e418446a43dd93ea0f742568744982f4a1c2334c138f0a1ddc3894bbd849a52b25dbcdcf093a375a144c28925890b7e16f92ec8a4f149c71c4ba79bb63c841928ec48dcf076418b8383058d137e08c811509be0c4a2f6c6e70bd92e5658b84209727372c5bacedb064a3aea575c79d0e25255ea158aeb12ad2da6a4585c4962f187458b4b579bb60cb47904b119622239a54dcfef15352cae30e862105552c4628b83bc92db25b401280231a992c3638590e2842308449e24affa7862d6c32894d293e71acc207496393e6538a2f6c5ed12c52baea158b950956400a55cc79d16692a761e18bb693934e8c4e44a9ba14e08d254cd40d2565247e48f893494b32964790832b1bb529961c1934f0631296e8d69111201529661318a479b6a0cac7244a378b42167430249f3a56641624e0c9c112c127ae23384471393459c9459332938f1e043bd869716a526e67768dcd095e3b72085c5a3021526be0fa905493473b2c6e584a51da526560f781cc92db35ac0108dce92d34ab493d45ed8bda17a44b2491f922e0bb448f49579fca12b47ef42dfa606012498080c305bd250636e91f290e321c48238b5683d707ac0e648318f4620c249fc5ff162107c62d581f092570524a5d491980a2493a30dc20f0c3522ee028909687470e8c4ca48ab83fa304a44cc09d177921963cb9082901b167440640bd889a02f23d8c02314c91e56028931885ff014417f42fb80a20bea2f3c0350bcd1cb67278e2e8d5f1a4c6cb468385822e9a317c64d0e59151e06388648a670f14455448f88aa4702246c14711310e1e3498386890b0de42cf82bf0b3a2a641524423845a108a0eec18103b9065e06d819688af115c8c7447f856a3a1a1cdc39b0f2911d6028898c88cb25a44b64463a7f22572216cb750c2e1ddc33a435b93da0d6c52143c993922582110cf691be212bc7c542199b0a3b42089ca931db503de3458d9c81b7044c06d846501ee19cc77585d10f124bbc8c88f91043208845ed80411281088606d84650c5d044e06d846516f219ca07bc0db08ca19cc06d850501b64bbc23282190f4e3634a3590190c8a2de445d810126b6029c06080f702264aec8f694f32962123a089c0db28d6174492540f781b64bbc6c6946b16f222ec053821908ca0404322935b203249ac06091ed023a14cc93240db81b608848bb8d8d085a) (ReplayFast.packedGroup 6 0x17d449d8c3d05ca023c1d98bd7046a049410d9135057e1df415c8507139e307c2d28469088e1084036849b0cf61cd41548659020e2bec5b8939721ed0ae60a591bb1832139c02b811f1cd211a2092c5c5264e13dc60f408f857e4cac49d91350892036c1d48993175e0df45fa86c714da424415c874509f613dc10381251b4e0bd42b383dd1486023c1794125902a290ca0481250c610b9606e84ad05d20a6415f8c3d265644d42fa85fb055219ac4698171040e085c17288c31c2a10ac59142e58bea17ec335866d0892179417283b317ae08d436384eb07d2141c215849b0796036c32c881915d228a4680940912110b964c98baf0ef213ac3478db285330374174866d0cd64cac25683810bf617d41f28299145e384410b850711861b6489a847922ae0c5c83184db18f61b7416386251276418400a89e08533246c06d80dd0cda19ac17484ad0bf617d489a847926560e041f2893b20c2086c224877d13460a642e3865b082a0b941639333088e14ac4c844158a02161c50042e58a0e0b942348563015a1054583465b8296196a14cc0dd0cda19ac99584ad0702036c2fd85f507ca0ba489a847912361df44d1893b0436169c50a89c9058e0a643128623127240bc5738c2304692856995893b09f6085c2808587173628061ee8d97132127264e485a693232644195831f1bc126464c88e089393272458b8e3093931de474549a396fa2bec6c5947f1429246e06e866d0cd60ba425685fb0bea44d423c932b070224ec830891b22ae28bc46186d9062e004c98e491b8cda19ac89a847926561df41e5891a93230c7479a491b81b619b4335913508f20f9499582a90cb226442d385c7102a246c16382a7266600447678ae907de340427b8902923719b433585c7102a10b427b891a932319ac3368991085a24e4163499187ca13dc27288151237365c424447988f23a3c6dd44ada24612b2316c4d1264d138603f8b32895b12b406e82e9055219ac3368659265616ec74382bf0c0e28042e985d50a1a40a431684e106fe1c942b089c915f618c44b286a7055918b606e85bb140240a430385d50ba64cac25682e90cd619b432c8c49076642542b089c90c62259435189668ac3353c76d44e19b0a3cca256d12301ba42f4174866b12764184256924b0ba613647439117169a0b1a256c4ad0b762802256d32b01ba19ac3368c491276418462090bd05d2036c81484ad09c216ec74391170c0e0b1c006800f0ba60a9c84a8497102a0f242b044e181ba4cac335866d189224ec8308c41217a0ba427b8501183e3a1c88b82c7001a003c153909509323592256c5d5249510b606d8b6326390ba662182e9041e037406d913512764cac708885b1c5e10b481484ad0ac110b61078e110cda19ac89088ab085a44d4995893b10b638bc83080db0bf632b41158c5d001a161c9798453088e156ca7192b1208110b63ef94dc85d3310c4c680dd085a0edc1d78def0cd6136439a82e90cb201444b6862d22ae28bc7088379042e16ec11585070dba002c24d860d263a01446af84e08c5b0374028896d0cd6136439a893b20c24cac89a866d0cb240a42fd822b001a003c53690130546183468e84f709d6139c6bb84e1077a18b4381442d931a037449d9061265644d4335866d0fbe0ac42dd867904562f745fd85f5001e264c3bc838f14da28bc98e842c8fbf32b433c442d994201445ff84e1057a35b41fb8c8a880f009400f8ca285d303742dd922912764184115800b265619e42fa90e70cd619b432c847505d10e0662485c519fe4c9a174cdcb0ac20ba41f784e5112e0e044d18e5087cb42b43ac42e99ace3b2461a8199123503767bb83cb01ba036c30c88ee83f31e1c10281f90192005a105d1591dd5037620380db0fbe291c7bb82c5058240644c880dd041e028409581c7026606b490a92b7241a0c4428383e5150e082c9a88eeb0d7e3ca2105c56f17721e1a06ec991080e1f7c5238f770582421c06d8da7058a10b49a886751dd61e9c55e9293041603741748e5f1e620b2c19a89ac957b036c162901723bd10b64c8840701b617d42b788d302ca10b48ef4991880e1f7c5238f770582036c80c8a7d058a00c42fa85bb226a24ec72d8abd16b24d44775820b056e44ac5b7420b924a069c4c88e5681bb037422c93b304160ba41658cb896df315c8ff8d9909ee13944e6923496b317d406d8e5b12760aa4018856f11a605c410b912b01b619648ff8a87249a3c3c6ea8ef11e0e139401293bd094a3c223efc407148e0b141608b6f1ede1ddc3cf87a7191a2d643ef816502b610b46418133035a483435f8a930f0e18c2641cd9b16dd1f7e84380db226a396c55e85c9144a116464187de948f00c42dd822a880f3de420348d19cf2291a203ce870cf23ddc30c85bb01b6196488b9123001a003c89a893b2656418420394dd19962342203c61901b6233c80c8a7d0c3219642038ccb99963232203c0db1bda172423b91412042101a7c3d02f00ad3dee36e88c29ef340a47bbca7d11853d5e8148ba49d33289422c85c89cb702a4050902f22411eb603f87ac9b7711e46dd4cff89922e3a487c1110c75241e60794e323dd24161f483eb0b424e1a476cf571ef233fa472c4a90e7a18b2366c90f120623b447289050d9a241a4e9c6bf1aee1cd4117935715f22e945618c09170a)) (q (ReplayFast.packedGroup 6 0x1dd2156ce5b29b9015e156805705d31e8c2828ed885cb2d0442e8fd107fa3f9215cc00f002a31ac11342ad80ae17e42ff82ad0f463df406d84fd0a06141438382e50572431c88b89612656003c1749091067e1924335846518c90ba61de81250f72035c46742b980ae17fc38385f9055a431c46842ad855a015c2ff912306b2015c2ff85050a0613f42f98f330bf20ba43d180db0cb244d449d932b0572083c89094dd17e205148308561079220541ad833e85734cac49d835900ae17fc282850309fa17cc79985f90f46036c32c82b920c2445c2b0800b001e0f2498e8e71102a171c1adc6490cd625ba15cc93b00ae17fc28184fd0be63ccc2fc87a31efa036c1f291170016003c98e90610572205484884932516268a1acc0570bfe19e2174c2ad05cb00c402b85ff222d0ae64b088f30792016c66e42ad80ae1e8c33886491a0e23b214cc3eb11d9081e6549140834f34442018fb2834b395c5304125824a2e620bac9ed06b2290a092cba311e2367a08ec12b026206c48bc8b3282270d6c4b040dd83ea080468c4097a91211a202bc057050a025c8148057050a2d7204bd2e91185023e4a3896b1519022603b844680db01dc599405781b60374224866d0cd60ba4047820f00da13ec280845f0b0e4934089812b0262056c742809700ae0e9c1d681af038a1afc0448107078605d46d34107840a0cfc040878c811313ec15f80890402047202bc2e9011e037403685870226056c09884fb08be4934107810701ba023c174806d0b0e044c098812b1d0a056c27d845f249a19b433584490142483402b82010b763a1c16085f51d2e047631d91571ad1025e06e808f05d201b427d845f249a140404b83ad0d7e0492089c20f226a396c0e7409780da13ec06e845f249a161c047820f225e04c40ad8097020f210c0e9409781ba023c0368587225e04c40958e8502b613ec22f924d0cda140417482a90cd6036c32c80a1035a483402b82011aee0cfc3c68ecf08c60b04089406d811e0ba406e80db00da04cc2838a2f020e025c16381af075a1afc08e8da708d2033490680c910b605d65498bcd162a035c571411d811e01b409982e901b603742838107012e0b1c1d686bf224617d40e481af02b604c4095820f0cb204740fc8125952618c208ec22f26ae2e146048c03181a1854472409785d20afc06d80dd05d2023c03681330a0e041c517813102563a14107866b0cda11242f285bb224617d436b80970a6a06c408e84791b4e0bd4949820d0afe21dc4208469019a483403f885b088e04941ec840906362e8406b8af4824b2b1c5d480d715f9025e0e980972489047606e808f00da04cc283813102563a1417480db020e16ec336866b224617d436b82a9036211a421280cd241a01fc42d9357158630245d28af917f2035c7ba41078142483404bc0cd08d101b6047820f03220ba415480dd0cd619b422480db226a24ec9958e5b22423844229906110b607349e281cf1156126c717853521ca1544979844708164ccc2dd8097222e40bc2fa806d1c7e19ec0838da705ea08342bf887310d612c450d4107820e0e0c57d8b71108a43da04bc00d043642f4210408f81ba19ac17480970786023c8ab81110cda18ec06d84ad0bf6230c36e82970ef2189ca5f86d90dce086c09b90391666132c9719208812f0374224809709f6117c08e90871ad1047606e809708be19ac17484fb011e12b410d85f50bf619b406d82c1057e416481c85010b0e04dc5c78a7f1b36043c35f8a931b4a11e497f86cc812f0f2c06e8097011e12b412c82e90552196408e85070936132c2688125187a36041568d8727b639646848f711f3a3e54011803d00ba20d480241258cda0b1c5c7842d1ec1047604b808f01ba12b4174821b0bea17ec335866d023a30f481c84f7026e043c0888bb307662f5c09281750b4e053c2158a4882eb036c2d2862d211611a42098238824b17d42fd8c571832274c34b411d811e0ba406d82c709ee4dbc80440978796025c06e84ad05d20afc160808f055219b432c85070936132c2688b8f1b363d547b18d7b1eca3d7c87b90712481025e1e5814b01ba12b417482bf0582023c10d85f50bf619ac33685e501b6059427b8137021e11e408e8097024a24940d38a251afe365a092cec919f6035c6bd40978b92025a08ec10f0bea17ec335866d17ae2e3c5818b90812f2fbc1028b7d08662712047c2e901ba12b410d85fb0cd624ec14c82bf05ca023c8ab8a2f118638444638b230dba085c2838125012e136c861811d0832005a04bc08f145e037470882170a0e126c06d84ad0bf6230c36e860d05d20a6415f866b1646102c10386c722ae0c0449d82e5118e30f41ca821b0892179429a8469082e104c00b8309012e0694512857f10e6209415c82f30f320cac3ed81750fc605dc50641a591f2232c47a88eb11ee069447e4125811e28bc06e8e11042e141c06d84ad0bf6230c1748299057e19ac591840b040e1b1c8ab8301072a4cac89a866d0892179434c8c4921ca12e41d4905d024a289417982b9926e294c509853b105e1452092c8f911fa1e649ae87990dd9025e17482a90cb2360457d8b711e92025c67e408f85ca12b406e8299265617d42fd82e90cd619b42f2808f07662f5c11a81252116161c1e580dd0cda19ac99584ad01b60a642f282e90bf6) (q (ReplayFast.packedGroup 6 0x4b409a92e113d60ebc1e08c2a8907120c16289ea92732d6c57f85a113f1130e06d84e31c5e24e41424483a79e0edc1d78727090627ac018822b105a167c261448393d60b1460c89eb017e120a60ccc1913d601ec03c808b16f622cc4f28684906b0b2c48c43cd803e0f3441a805c9833120c4f5c9eb03f6306406080bf255651bc2819163018a13dc9e180ef01862dec60bc0db189527ae8f1806900c6308c02f8d2f02ba059c28084f718322dec10a93092392167c4f583c3116a36b41a787710ef21d6460d49eb89ee478c0348c23190647242cd8b5b0b3e085407f82c701b6018c02f8d2f02ba14048948313182e4b444f54c83a79e478a3f9c7f3118531eea4589a498b70d2c1a785df2329308e5f68c2318b605741e18db1183213dca5c853301b601a42818b7b1895316e5f680691846057429980db0a0613dc5bd821518b608040778c6b876a312e5808c4a98b72fb40348c2302ba14cc06d850318322ac462bcb011ead312e304836e98931cac60d4c238a024d940fa80691832085406d91c9218a2de42cf82bf20ae119c8d691a71a62140c8148b010bda3b5a60fc5030c1130660b78bec981b169449542e3a39a0b8c6eb8a5497ff30045ff4c099b52373a5ffd36507692a465488fc097f318242338b8097eb2d4417285b10ae115060c685408ae32d4410f857116952fb62808bdf842a2f720c7c1f703ea063a5eec0db17ba03f20c7c7452041020e1e188e90e8a020c0c74bdd9cc603e2261c07b09852f3e3bf8758909f0f045d4884f17892996102874514c9143e5b680c51b1a143c2234bb383f6047c3064bb19dce3c741918ec295a73ea479683251bf529b6018822884cb0994790482f905e09ac12f8cc0838302c40e08ab29393090494349a7943e3acc51249a5939229b21adc0b1005e0d6a254c4a9093a3c5a4c5d1af15a60b724c3c987134a269c0ef898a95fb2bf426d4baf84ca39125d1cc8b04ca35525ccc4a11ed52e463c0905496fb108c12b4b719f0a3da424e8f82946b1c6c51a4b6f9a2e0974730497187164e144b84b5d846a178c394412f825e106a5a1c12b0835282e5498f64928f3c4c2518f1c88330b4c5a143c9928e0f2220bc419082d0d761ae93b2925f24bc1cc8a0a96830c2450649a1a092478417341a984ba2d02055c1a90155202e4d0880a8a93156c2a4462d8e0e18b25acd0591a0529960418a648a2b194428a434d89ae0d32108c0a704212b9e30f8ae687f707a41fd42bb87820aea5a6c77117d903d607a8bde80130f040044b418cba2f3a591c751189502ae99580aa8f6b00bc3da4b17a9de1c7258ac07d29c12c1e3ce8d0e88f311e450f4b038122038a420c8410b3e447257ec1d102fa060c24c4a5b91a24a2c52d4af99b1e375a574c3150626046488a4ae785ae511a571c35f1c212a3689386c502921ba2475c241145d0bbe17788ea883708b4146841a823b0f1408e4a87841a514a4c8ca8d150d105620a8d3c9093264442447f38f021fca55ec0350ae92a9e7648edb06463aea546ca8d1bbe0c9c7764a8d86520cac6e64a879d923b6c1968dca94bb1d14188480b90162a32529c455144d290e9a18928947f424c3f14a1b84021e243fa40dd83da03721e4c3c9147d23364668d9494331fd4220865107dd0ecea3183b2942b09946da4a138f362972128d02b2016094248ac1d9039d244648a844d1221283680b801694030c5c28d4841a792060c42049e1848649ea422c84506cd011e0dd81af008d1ea62c687a893ab4b4422348e5a50e23921a2c34506fa08d2222c60d0889274e2528ef093930f0418849a3852223da472c8e5299125be2ec8b5a92d708bc55d83f717610ed65b683b4929f0f04643494d88c24fb249cc66116cd24de1fa8cf28a573ea47d883f71a351016295840507fe10046a449258d5223fea4988fe8cc346b433048c19c4a032c06783ea861f230418788f69237360c78c482f9a8609747394661905e440c2cd8660921313cc94648fd84fe4922271c0ed257d0506005911681371b2c0a084e3154e026a47ccf87002d23de8bc82da91eb097c1358cc691e720bc51648f19432077c54646f18f321bc23dcc58707b904963dc80d70249127e7798efb093e3bd2472d059211123468d691672015231e68584a11ba522ae05080a9002d21765b486c090a328241cc892c908b1b7428d484397b203149d24841a23a4f242d189d4905f46b488188c11be60b6a40cc8191bca0cb47a5481986420c8c7134409865e3a8c20483dc8fc7156c73d47db9a363f0c2018fa88efb07d40f681cc8db308b4146413b85ba230416d87810ef645e4088813a8daf45e482a4693a5c2478a333d427126d196e1e08ea2880b34a42028fe484a328b41278251009a111a306c0c929b517fe02684448b9324a42b0c399140915260998e7a8a77458496c8185204114ae7fc8fd7080634ea292c773291d146e62d83668a2b0f8c36d450f8a3e3a3226fcc2d01ba346428d83de887b1df44e6843d1b5506f60de81b1040912b694986c50d264ada23cc50f144911963929420885b34547d184031f79106670c8fdb093e3f9220bd0031fbe128c7fe441590a2348424f8d288827199c5224409a77e16041c6838b0d2249fa1e4d3b3277e15244a7853d12990e0e08d85248703137c18a435b83722aca1acc1c1036a) (ReplayFast.packedGroup 6 0x219c0fb877707821dfc45987590575150610a85410a0a2f722a0ca3b0a82335c5ef84fb01fa161c2a08169042a03e406280c30076036c8dc925f11be22fa2a0c21501f2030c60080fd0a82511c57385a10b3a169431186a306be2f7c27d858d11c51a8e10a8a3b2439150610a80f9018202fc51d936501fa2f7c27d858d0b0e15040b8904f188600d49ec90150a5222cc1d181a88a83085407c80c5018213ec1f580fd0b0e16340618c010076036c0b4827f107615042b8cb69096d150606d80d3117e01444cf8b51170e0b9410f85410d4600842b848bf91ce16c245cc3110626003c74f418d831a44421c4c389241522663a7874924150e261c48ccc87f3045c1fc483580aa005a37acb4d0469199e63d8314867b0cf4a4e45b194c629d453780bd14ed15a67b68f8d1be915064dd85ab0b623f9229dc22d051a384489a85a88a531d5c766875e89c71c1c30444db945e3df428343fb87ba287a1fccb9b29160cfa01fc59b007d0d762948b94851345b452542139c2244d41c088b281d30a24839403b807603a41ae8215014e13dc0348b7b01b6140c0ae821320ae2a248eb8c6a8427036c1ae80690a0618240ae803b01d2085409980a7042215241fd80ef25be23a4102902912b60a34603825f174903a6109808b06ba017c01d813316f6057426d92df01e2364407489e507f1136e06d835d00d2057410980eb07f600ec09988991a8a237c9848b2109332e941958bcc84270d74034803b0266085406d849920ae2a24a4282130a662db422585030c12237c2f68f0c89732304468449986ba057428180ef042a00ec1fd806901b64b7c558853311d2237c7ab43fb82de0d7601d8bed014e43a401d8bed014604cc04e882d014e2dec13f822b0b360d7406280ed138a2e021aecbed0076029c0518133013a20b4115859f27ca09fc1af94d909ee2dec37483130572533c1ae91551b2203a41fcc4b5023d0d76009849909b651f457082bb955a244c02889888573029c0e58d4511ba1ddc3bf8756807708544f5803b0786052430b835d00be018c03480eb01e6005c15d8745057205bc1a78b9118b50ae616082b886bb036c1fc85030c1212e410a803b09a2132c280812d13d60fec05283f916f6036c16282c125c2155c3af88e908ce46b4580891b18a215041ae44b993d60fec01d850307f205241e18b7b042a036c27b85010972040493580c5076a2fe225cc0db08ce02948d282c1260e46b4580847b88f63142241c6150e7e296a23dc5ed16ad101e580871c87f727ac87483f98076052410a89eb0786185c06d835f28de4aac12382851a3e29ea01dc0db007601a460f89eb07f60b044f5803b00d20b7c02f848307f6027c955821500c640bc28184f701d60aec8f680f301162dec1fc840703ee279408f93091d4612d43af440781e603ac034806300be085406d82051272312a1fcc3f9117a4f0c49c8ba916d90fee4f5803b08ea03cc0318b7b09ee0dbc07991bd15fd0f366a3825f198904d64dd81351fca16c47f141358b5616b47f3403b93d604d4052809f16f6036c27b85010a0600ec416812d0aae119c1e686092052036c476888129be2c021e6c9eb026a027c24180a5007620b4096855725c2134426585030a0213dc8178b7b042a036c2248121079a0b04045821d0ebe196c7518a25040a4efc52f817308f622fc2718285239a248447643cd8352535c4ec41a9850a473456b41a79e3e351c12e8e74807721345bd813509ee27ac04f80a5205e085401d8b6b24d603d61da827f170100ee06d8b7b026a05a4281850113d6027c24180a5205e085423381a7043a0b04138827f0076132425c83fb1d4603d40c7c77724e103d67518565079a036c8ce80ed040a063c0d480f5031615a4203865d1e9a0c8471640f580263ae41f380f5085629fa203cbab064233dc2018f4e879b1c7448d842b275a15a20d4c1a9079a197470983211e750fee29d90f50d790f365d583211e7906a66e783211d7d00ee241803b0eee1dfc3ac865a807727ac12c8b7b026a05a41aa85030a0213dc04f8483014a40bc10a81a901da081422480a5013e036c01d91ed07f606143af919d0aca14d4a008877115224bc37a8666807726ec076820501b6034c01d80131d7210ac21884070e6a0f3452e8369117220d41968bab1292371c1598e1e9293100c32e8c9b1292326241ac9bb106a3adc54882b31fed20d62018cd9198e352c41a8d3491731ea41968ddb080632723d4ccef08063c820d4c0d318121ea445c832d1c26371465281a91b7122e67338fe51a5206a475647a997560cb47f344078f523a8c51c818d18910f363af91610a9e03d20d3c50113d604d406d846704b22dec0b482a90906126c06982c104e209fc6288ad7192e10ac45c8407034e4ef432e8d170b660f3401e8e6094b716c431a907120d922e67d28d0d1cba06a474d44e3a9ae1802173c9c30e3904d617392a91886056c09a816913d60854142822d051a219a173c501090627ac10a803121d208ac2dd859b0b3e22e449d9163265620b495e88d31ca601f424380db08ce138c1428a5b05cd30664768b87064e2b5a45cc9eb0a0213dc5bd821502be00c4115859b0b7622e457dcb45170122e6018822b0b36036c07692bd10ce02cc23383ef0f12311a241c9eb058a120a318cafb0c621cf445c44838906)))) (q (q (ReplayFast.packedGroup 6 0xa6601d8085042a114c82780db08ce03145ee80650c1233440cecb011559044e30489cb0226270476b40f981de00ec06d9029261247242cf919f13e2270448f8127102a2ca424340f5a09240a414c40df86ae27b2042c03b042a05bc0af80df09fa1c4404280fd16d649ac90182ae810b037c38583630e1e1c4428284fd02be05a40b7806500f600ec10a80db08ce2f740629203058a03e40fb80f51602230432a808481f3085407c820481eb119c388871d03ee1c2c38787010e224734218852705560ef41c380f512c224b45d880fb033a2d521aec72715ed03ee6ed8a15193902163878701088e0aac042835c81f31dfc3ac865b122503d6290855e81bf019406f807b141e037c032816f007608544009307096e16fc01f800b0b4a1a2c129884481bf057c06f80db00ca18240b7803b042a03e490180fb09f603d45b582af876a2e0207ac0f901f613ec01d920302be037c29980db00ca05a4230858701e903ee03d80f9058a00ec901815f01be14cc06d80650c1205a410a837b16da0abc22585ed01f50dee3bb877f0eb22c04427432f89164e3207dcf0d1c463fe47e984af138103e606d803b02de03f410a8bdd01f64e9427d8169107622fc07c80c107d6057c06f853300ca18244e0891f024e2e1a0a7c00f1255037e06d806502d205bc03d803b042a20ec9b2926b058a0b0419784fb08c216342c3875f0812182406f814f0cc22b5a0a7c14f11a90cbe03d816f26ca0b0493580db08ce46b401d82c510760194304816908f6019406d8b0085773c841918ec48473185452d414f83ee07d41fc40f59602037e30485ed12ae16c2032c07b0076085406d8069029e07d40fd8201017e0304062806509fa14141b283b502e200d441d821d202a2f7423382c5058225c406f87071701037e2338b81056e1c342fb83e51d4501960a780c50186030405f820103f607d403d80690076085406d80f502e2019427d8037076a00d410e9015207208e406f87a510b9037e06080bf00d207ec10a8171006a405407e82c5058225c410e803b006e031406d8b81056e18042e18851056e3a8c39a919d1452037c244844d0732281a06fcffb1a720dec34d80de8473087406280c3017e08040fd81f501b61124076858d0b0e217411c89ab05e235a211cc21f11da1e3429680d304721cd43af9145057e0d3c5fa81750036105211cca931486176a032c507006a087480a903920e608e414288971356019211cc2572206177c38c40f5829e08040fd81f500d200ec10a823901fa480c15d84fb01e90aee034807b047203f401d920306be05a40a780c503f607d4283827f058a0b042ab8a49096e0aec08f84e517010aee4e68ae9277e159c29f8409085908e61af8169029e0314061820103f607d405b807b00d200ec10a80db01da08e427d858d0b0e2ffc13f883b043a09c42b888bf00820aec74885c716ba1de43708bd30a610aee1ee8a6f14ea27ec5d68a628473053c06282ba829f01ec06d806923060f5c2828467029e17dc38686fd0e0e13f48f180a5013e0cbca65803b042a334482489b720720f141e1877f263a1a5c12b8b8d187a18bc3ac82390a7e196c60e43d780f601a48f180a501b6053c04f832f299600ec9018215237e4c9c668877707821dfc146822f045a347c61e86010eb217547518c1507ee2b1a197c27f029f01ec03491e3014a027c01d8215029e0d94142832f2995053e034807b23c6029404f803b042a40bc0a78171050a0cbe36c8cd0829f01ec0349183029e161c23084fb23c60b14052809f205e00ec901851523da0fac4a7832f031e0f5a197c07b00d2460c0a7846109f614541f591e323da0b0413882db02d2161c2c682c50076480c10a80db022e15c41ee875f065e2b5a28ac07b00d2478c160827102d2460c0a7858709f60b14052809f205e00ec90180131d7225342d1803f092a1d7c1ee8409192e1f6c216873d1489053e03d806923c6029404f902f230600ec10a80db0a0e119c35191ed029e05c414286d90219053e03d806923c6029404f902f0076141c06d918308ce1a8c8f69203011608540b4814f0abe2ce40c3848b13ca047a0a7c03b0a0e01ec06d80692306119c8f180a5013e40bc35191ed129e0b1410e92030a2a053c360875f07ad145601d850700f6036c034918308ce09c428a835523c6029404f902f0d4647b44a782c5043a480c224842b163e14fc2168565233a3a8c3cd857d0ebe21dc34c85408d4701a401d9049019a09c48b14541915228a42f486f680f74f3c03d44c39b7a39bc2528e64890f00ec10a88b51a6d0aee06d846681673044839407b842a1504059807b02022dac24388670d4501ee2a090e90a8202cc03d85fd21cd01ee46e85410166141427e8215050a00c4116828d05762b8c116828d042a036c8b19135299601ec03e8467098646b4a5348dd8a8202cc433c36521d102ce05990e90a811a8e49d802f10cd02ce0598a470a810aee0178c2681670aec142822d051a15040188215188a0aec14286a309f64734116828d0a8200c410a80ed10ce056c05942139dca3b9c76e84d51dc102ce01880b300f6085401d883b21ce167c1098c188d4708542a082bb00620a14116828d0076141c0a5886685771504873859b2372085457d854121ce167c9f291b900620d7c10a80ed07024b2c0af8541042a) (q (ReplayFast.packedGroup 6 0x18a04ec70700f500ee02f81f700ca00ec04e92550116029c0518475175202940799269177208bc4f28c770fd20ffc15d40a580be01940fb809d24aa029c05184750076480c6268aac8147019402f81f7013a495405381fd007601a4a3783650efe0f043bb83c304fe20ec9f2822f0eb22ab4028898906ae261a04ec09d00d24c2404e805f02de01a406d877707861e141e28b790e26315a04ec06500c6028c0538d9300be07f410082b900c9018e600805f80ca00ec10a8063014603d402f806500c6027405180f11059017e02f80db11f9018e03280db014a017c07592df0076018c304821502de05740b38ab109fa1bf449e853316da1df405580bf25c247cc19e8633185a1abc08f40c182164c9a052c06900ca4a0405f80c1241a01940349281017e03049b2816d01fa28ec1278bd880bf019405280f1014a059c052803b24d2029403490c5014a01a498480a500c601a407680ef042a03fca42905700ca0844062805f0f6e0eb4061803b01b604041b740c5818a030c9e18d2b09ca27344cd4101917a27045478bc106561aa45b291a70cbe05e44bc40ef80ca02940778af281db05bc052c0eb01da029403280a7042a4d1c5a240f5825603d2076c0a501d600ec9018b8081d703f4052c0a501d603b4342829900ca029c874806502fa028c04e88350076029c06d83650202439c2cd894c814b03ac03280a5014e43a214cc15f01d60194076868502fa364475c80a704e243a207cc9ff1cd903ae07580f8849f019410a80db036e2db49d2419d8ee61dec3ac410188ce141c066924481f3019406d928126ca210a07ad4d925c21ed2075c065025604c434940a580ca2cdc01a812b014a1a4c0a38d90814b01940958131014a30bc34940a580ca029c349409f8f421d62042c6b707dd020e1b48ea680f746fc993406580f600ec06d8065010a020c05281f70eee08043c4877f03fa0dec5b5805f00c6059c544808b013e279416282c10aae047c07584fd0a0a03d42258a1911223f3445e8bbf0eba0f245d440f5851a2ff45dc825b12b903ae30480eb174a301c45e842881d70f0c81440a581060214032807b042a029407580c321aa04042ab867705820b7a075c0a50a0a13f404180db01ea017c031815d033a03ac558893901f2112c886871681f303d4041808501f20a620cec0a501ea05742828083010a019410a80db20ae2db4225895d01f32de416140f5814a1414041808500ca01ec10a80db01fa0404062844b12ba3a1c15740a581060214032807b0076085406d80a501863fd486a83d10202155c04f815d167248c42218ad9061a182454740a581b601943048083010a01ec01d821501f202949018299055e03d402f815d01d62ac41c184fb1272093c304819c870703e403d8065010a020c06d860905321374157c0a5013e0854817838301d64b74157874518b64c021c1c0a5013e40bc10a882d24d60abc2ab8beb0222316a127cc5b0e8a155a07ac03b01f2480c0328083010a085408080c501b6182407a86090ddd03e60328083010a03e427d80fd02ba4fa401d926902ce036c3048d592052036c01d821518b644ec12740f981b60194041808500760854283814b06f60e0c0b3905701fe2db422580f9182d0e0e04180fc86f700ec01b926922c50d5e61484af16590b0e8d382af946629ac78682631c850676980817986de2a3c134825b07e6399207cc609117a4f0c4e284e51baa3c342cd8f091396457c4e940f5a05237c45c04083810a019404180f501f22de49848c1281f3036c041850508ce03d4077815d09fa03e445a84b881f3036c041850501ea057410a803b24d203bc0b384fd010a019445a83df0abe14fc98483dd13823b5478e832b1bb103d6041850509fa0214032807b0076085406d8bdd0116027c0529203105a03d423383c503ee279407c81790e0e44740ce855f271a10ac580896a833b1dfc0fb852f0a7e300c5f0831f18f103e61e2819c81eb036c041850508ce0314042807b042a2f7404f80a5007633444164083810a019401d821501b603d41e1814901f2017c031816701de2ac404184fb08c2161c45a841d07be0c34157424f8c1217b45808d410b61020e07c80ef01ea05241e1808500ca00ec10a850709b641cc45a80b301061f9a07cc0f500ca021410a8e11209e03e42308df101b6182420382151c2205241e1803b1002030c3da40f9810a085407a8e1102920f0c06d803b08ce2f7406287b481eb00ec07a80ef02ce057406d8065010a085412784fb08c2161c07c83c505be22d482c83df20520abe30485ed1f263e046fb8a671f1d03e6127846101ea021401d926902ce057406d80650c1203e2127c06501ea017c0ae80ef01b6119c157824f007618240428299058622d42f68b0117890b0e304855f0a7e40a47c98ed504be3952157c3c5235a4a1c45a916704a10a66032895c81eb0b0c042807b007603d43968215055e027c05280ed05310b0e04280db01ea1cb401d821508ce114c5ee80c519a10a6681787b5105903d601d8065010a036c304829909f60abc901807b08c2027c05280f510590abe23084fb010a036c03286090076085451d8171209e03d214cc03b00f6021410a845301b6119c5ee904f0a0e052c032860905320f1429991ad250e19541618293051e40ac128850f15ae0e0c577923f0e31) (ReplayFast.packedGroup 6 0x121e3b8851a83af08d43c1926103ad112e392878280e701cc82d923924450fe639191f4855f1124225910b17ed03ae07582af0b7a13341fc42af855e1f8c41d42afa33203aa141c75f037a40745e740eb875a338c41d407b81d609fc1d6807b0ebe0a0c0e380eb0152028481782ae85070eb4075807b050611a63ce85f70bfa0f92141c3ad050603ac0f5827f055f0a048904283875a01ec3af810b213e338c1578033237e12fc2dd86010baa1c620a9c12b243501ee38382af237e054c03d862d1cf5054e157815300f7156c03d4153855e028405485b70c0246fc07583ad08d20a0c107862d225a054c0e84469875a0abc234912f075a0abc075846901522a8a234d1bf0c5903ae15784e301d5042e3b8945681d7042c1d6819d014e0abc24380eb10fa16ec4cc82dc81d7042c1d6875f038e427c0538469055e0aa40198735146e11c45fb90a101d5121e160810b8b76042a06fc0df12c1042e5bc83ad224607ac3be82af041e448437492c10e22180c8a3810b0ba6280223dc1f7132911a68d1903f0b7228fa230c74f0e92171470d43f981520f52157c79f075a0abc5c785fb0ab60f3c10a42af87f211848d182ae88c33a1c3f142af855e2de423042af81b600cc157846924a605060a091d288c30eb402b8eb118824c9c15783ad01b600cc234841da0324502157c3f9075a10742ad91a30b7608541578a6d0ef90abe1d683f90c9210742ad91a31dde0abc2dd879f06e6181c85e85d5088e2d8485082c6855f16ec3cf92fb18d23ac457b82af23924d2402b444d92061164539441d8c921e7c1b983ad0ebe1d7473d85b7215a2c542ea8aed088d0fe61fc919907d90fe61d6914117ae448a1f6d123042b09fc10a415383ea05f4a6b40338f4200cc0a983ed0e0e1acc356841087db00cc2ac87a10eae054c1ebcc691951054e2ac803302a61e843ab8ca90ab200cc0a9875f075a1e843ab8bd70cf10e2662e912082e70294881805682a7054c1c4925e82a70e248e883d70b1e054c571817282a747441eb858f0ab2019c03094e502a6119a0b9c03329a205cc27d8ea523a10e2601983d70f4215641d68e7b0eba32a45c785b714d905ce01991d107ae163c3d0855902e60eb473d80a9230e07443af8b8f0b6e3ccc62085d702fa53c20b9c0330c961e841e281730b8a19c4280932686f7003c0098ea929c90a260c78ea9062d063e48a81d482e715643af83ab00660f148a2847708f61e843ab8c930e421c9432591d129a20f5c2c78b7b234a08942dd8223218a073c2cd800b001e07d41f689091c720f7462a899680672dec1eb855923a2163c01981cf02fa060c0bf81f703ea05cc0ea83951cf6182c20e84610f420fe427f84f90512124c8a2837b07ba2e540c78389132d0fe627d850107ae15648e8858f0066073c0be818303ee07d40b981d5072a39ec305841d08c21e844bd8493131a11ec80f818f07122c8c63782e3086231521c4c75707ba1c5453a8a1713a249f448142e3807e16fc564418f85c6402a019d1d1083a0f5c2c787a10ab202240198373075a4f5c05481d10eba2c540fa9245088e0f9c1fc41538ab211340c740338a0215640a982b9083a0f5c8e887a10b1e074491f8389235a474420e84611d520f5c0a9886d0ab21e843ae8721092e2c5401983d723a2163c2ac81d1030221b420e84611faa1ecc10988c71c19054e9da8089883a00cc8e8846107ae1e842ac875f167645143ab83ad075611340d987250e423aa40a989090c761d8404484331a8a234c062c59b21e102262238031176500ce8e884610f42156424389df240600cc1d68b3b228a1d5c27989cf015e31fc3bf80c502a60222243c3d70ab20754978875e880f1d7c203875c88f70f5c8e8858f0ab20eb4214cb3d0851119e2c7802701e62ada229c02701e615e21f9c75707e61c8c3908b8c889b1e842ac877f276a1d5a21bce91100910a658981ce883b474420bc03b08d5105624f84a9128d10263068b3287af14141eb83ad0f4215643af875d09a2101e01f83f98b7e42b21f9cae50ead0f5e280803523a2163c3d0855907ae25d43bf868d07e604ac30643f38f4215644ba91d1188600ec654846a87af4f642ac875e87a71c2c95743c9924e48e498243b5841202448c24387807600ac1408d8887073d647ae8f5f09aa3d521bdc75f21fa3c021abc03b29350cf662091968313019c024822d051a0c2400b860d03122ac216fc22d051a27ca161c71122b50aee727846685731dcc6a842af8cd60fc46bb429da06e038a04bc6730f46025a14cc0db286d09de06d88ce80d700ec035424f8d42453ca0f421584ea0a0402b4201a05e0802108c1310256005c92284e084030a9415191790dd1069e2c38e4f274905e65b385ff04ad05b613b928682ab003c009806a81a30114068410189ca1b6a07fc415053a105a07ed02b04a2148c27840f58c52069a078cb6f04d6097c65c40ef8f523bea076c623054503ae7788f071e223754787861314b503164d983d2817f176421b40a5a10a13cc9e940a383d605540f584a680d3161c473406589d22e6a031c4d30e6608d202fc051131d00ee01d8069233600ec0b3806900ca00ec098911700d2019401d805f07864c54986902900c6029c23a8ba480d3019401d80690146029c621406980d2017c146822d050a05a401d40a380d2))) (q (ReplayFast.packedGroup 6 0x7060118846831329e45388a1713f61fec53740f9841e0e9c9e29143015240ba055c1810782141427e8503015604ac0988b3322f218340c481c901f22d6489d91ef0aba1e749218527042201347be86668313141401d80ab025606041e08b33026218348bc8503006e056c27e818906b6406c1d581c122ee0c2c89d8475143e409c20a41c1920235a20c4c0ab025606041e08b33026218348bc8503006e05a40b3820f074e444c20d8f7d00ae07040c4877b29161b141c74189874e06044d28b31031107063b782c1072106261d383c1134a08d46be945a8157141401d80ab08e20aec806820f0782060428180ab0a0a00ec23882bb0f4619240c48ab1019207047db81cf15be1bf433841c18a0a02ac15d803b08e219240c0820f074e148c0e841898a0602ac282803b08e21e8c0c4805713be468ca6a4189a242051c28280ab007611c410785031c22062429d8f8904a906263d185f30da245f45608c308157140c27e8505041e00ec29081c105aa0b5c05589ff0aba241c46092b2815700ec282852103820d6495980ab0e1e1e8c3828bf71faa155a055c5030a0a0b5c107852103820d641c9855d0e6200ec27e82d523de18bc95980ab03020f0421d84411efa0d8c0a48e110aee06245f9443b8b3e1a2c2698b3508761a12220c5030a420d640558315001e0f44296439383020eac2a99243039a401c155435985ae140c27e850503020f0410783590aba1e743938d1886b3070427e8181041e0f045f885a3239a3df401d85050a06148416a873124760e0216bc03b041e141427e85030a42070416a81810782073c0e8941d06f64b8c1d582d706b247345f88f7d26bd0d6601d8c7f041e0dec27e92b306b2428482685a11656187470881790a650d6663f8a190062183216bd2e305ae0d648b382aa86b34104414877b214210fa16bc3c1268e2fc216ac181078244ec4ff82d506f6124c24a8731181e473c2d18bf112c50b5689d83c10a32157428b839308860aac5f887870b42511c50c42ab887e2b9c22041c18a42140c27e8505041e00ec0e0913b05aa0aac07c42d5a27606040e7837b18fe124c1f58731181e258c8e742ab815614840e082d703f613f4281913b13fe14140c083c1041e14641c982d505564484934853085af13f428181810782083c5588ac51736167c1e78b808383141401d85210156140c0c083c1041e07042538ab111d2051416b81d1039a2d648f7855d0d06490a16bc3c103022b141d582d70aba1cc48f79059128616942cf841f001a08aa16bc181283a2e020e0c03b0a4202ac28184fd03020f0410781fb0382073ca0e8c7f15660fac0138b80838314840e083ab03f6141428183c10aba1cc48f780811fde107c155859d18c244820e0c1fb0a0614140c083c1041e00ec0e881cd16b207041ac91ef004e157449d872724860b5c15545218a0613f42828181041e00ec1d393c52286074407c80a9227640bc374852116b247bc2ae872720ea034457b870b1275148601d820f074e450c9e280a9205e1ba427e85030302074428280f922761564290855d0d064efa290c1810f3a154c39390070a4115663b9877b08764e6c8b687588157140c27e85050302083c38686fd01560e9c03d93c52286074407c80a90aba44ec81793bf23de42543748297087642a2055c181041e0f0427e8e2f0e0e1c44282803b01564acc48084750aaf37542a0ced106563c42055c5032346060410783c109fa38bc38880ab18ee14ce01d80571faa15ba298c4fd278614b623a836e8a4f1e8c1e08d610e921ab435986fb1c1d148e1078181039a1e8c1e085030a0a00ec8a180a915be40bca7b85792241148606e843e881f188c469840f0e52018c1784515a1da16ec5bc848a8a1f494444e44ff986609a41338d1689e3116427844f38e3e15b469644f18f32016c8fd44e989f628821accc7f06b202c20bcd1cd256605e2271cb7b0429138601d816502b63a5226ece3d223d13565268d0506a1133e13a8998897716dc9a644a989764472245c60922b6015a17fc6d515d5021e02e808705520b1415f8f531af23b1c744861505fe33e400d80d726761f043e4904b1126429414587951c9a0b240a08f5085ff01740438f53057e3a2430a82c51af23b1c5bc8f51259e1e54726888d234e412c966405d80ba021e23a8ec680bb01746bc80871ea23a1c76382c11d1209d472682cb0b762de401889bd091604ec49d82da810f3cd42458f2b05fe3cfc201808719f10bfe02e878b1af1017602e8cf91e6a122c795808782ce0c9c6f4405d8552122c79584d51ea63b1c06b8267010e3cfc2018f510b760174726827504ee12a202ec4d51ea6006c76382a9010e3cfc2018f510b763cd42458f2b04ce035c02c822d007a015c1fb84a91e8a1754300846905fe1f0c3de805c85ff00040c88d9a810f3b1c06b801b1e6a122c79590ed05fe3d4413a8e4d099e1efc3e293a1010e3d1a267c0d714d22c646f442ff89163cac13380d70cba0bfc40887c70002066426744d581160b1a0a0c2750281133e41d84cf1bd112a61fb86050baa3d12245c16f19f2122c7a8827f21da3cfc1fb84a8891705bc67c8403091512fe13f911689533d1424fc5bb04fe41a2245cb7b1e7d0e7e281915f0b364eea04cc0710ffa1f14447910501320e7c98243a5874a245a244c8f51ced) (q (ReplayFast.packedGroup 6 0xe36339887c85f34a1c2f092b2858700842628199000e04a200dc01b1c4e2dec2068e1684ef10ac0d3401b96f6385c00d838d195e0b0c13b8dbe85872dec70b838d195e100c71985bb045a106c00d82c307ee38742ea88d30c0229ec37e8ddf08ea0afc17c877b0c3e26fc2188e9311121a5c1f4828f13990be600d85bb0c021c341f28e09071a18145a382f90e5e4484751441b9b92106c6df8b7b1c2e0e346578ddf05960fdc70e86611379106e1c68caf16f6385c00d8277880638cc113c5bb099d01f601d8470803719641c68caf1c6a377c028807d1aa6006c06b82271c6619cc2d583fd1c3a100c70b903b0b9e3882113cddf00fa354c1c68caf01ae2dec10a822704ed0b0e1fb849f1c39089e5bd82150b76377c1c68caf04ba099c6df82c31bf101f63c5841b0b7638d403e8e210062377c028838d195e196470b82150b6641fc11390bb111a0b146e4904b20a20fdc70488531c3a166421291031b7d106e1c68caf1c661e2c20d407d8f1601f4719838d195e106e2018e1680fb01f41c68b470b7640fc70b821521761034713866d0836175421588f30c0e2a6c37f8056883740fc70b838d195e0fdc70e440d88020ffc6578b791c650e365bc8e3309ae385c1fa8e1d02de0e3406d87d302ba4ee46ef88bd1bf224fc1e5438d871a103410e8b791c66106c1ff93131c2d106e015838d04fa103410e8e2708362de4719803b0fa612b46fc80611b7e377c5a3815d02d6135c70b83f51c3a4ee421981db040a0cd44bb8a5d010d135e206838d043a4c4a20dc03b16f238cc23784fb2786106a256c03b250e11bc27d88c1083738741fa92b51c2d0e366ef8b791c6622f470e83f50719103623a8dde880f2214035438d805a385a1acc03b08c50d2ea229399088e1de4917424b8f4e521a0f4c1f5203e28620e3c5a30dba4b5c26c831682cb07d40f681ce82af20ec10a41518ef631b462c412f82a20d2a036c16902ce075c0dc81ad00ba48a487480891a3e1fbc036920c81433af4776831f1d9101760b480a1005e0e34268805c814301740968089168604cc0ab828500f6092a02ec05d058a05947648eed01420c7c75e40a1825a087416082c5005e02840978111025a02240179293062e071c33140a1822200bc0504165825a0b04162802f083604440f480a1936e02842568165080d07a620d82c5011200bc2068111025a00bc0f49293062e3a8c050866283d304b410e82c1058a00bc097c1e9035a0284256812f243e25020f4c12d043a0b041628089005e0d640f481f31d29106e02e82c50995103667184e087f3193c1fc438da6de04da02ec089038e04b4206805d23be02240d681b9014248343c3848c84971c1c35f412d82d20224017812d022229b42cd824b22fe2ccc096802f02220b1416085e714da167c18a8165029202240f48e94849704b40178111058a0b04536859f062a43b48918393233610343f98f7d00ba092c440832901dd059601780a1256e2d0c7ad412d805e445c1c982c523361034160812d15ca13f4281815b02ca0e3457b883b09ae017420d88c115ad135e62880890c2e1ed475181f50e3a1e1c906412d87260b148cd812d0496132e553831b0652021a125ccdf1d923ba4776826d0dd62592096c15b0112059430b8393058a466c20682c1005e01749c884cb083613fc096810d05b6415400b824b033a256a096d19b22f204b452086a71f8a2d3c7e144cb92e2032c287441b858a103402e919b058200bc20d88f705ba04ac0ce8ea288370224017841a881b10340b48089005e055c876841b00ad10360b4840d088302240178157050a106e5a184e0881b138c017911680bb05a402e811110fa087416082c5011200bc0ad81650c2e13840d684ad06b2101e3318316872702240ab435987220d6439586c486d734148f042b3926a525c465409fa34223ba02ec1d7209e02840d6809f10fa0b14044802f026604ac0b381691666483474e841b0c1a013c142807b11fe1aa4235809d056e18c418d805c83af02248ef81c780ee30fa0e2c7710ef21e040eb409f838e132c9b793248113022c2038441209e08bc4f2840d038a022426b803b2982132c9ba877f07820f1404f82b311fe3a7475186a918510ace5d48bcd17422dfc5e48bb50b6a0dac39f82b28113059c20381c70116413c0e289e50a2e14840449375051a2f3402e8b9d05960dac1c945218116413c0e289e5080e1482044c5170882103420380890116413c9ba89e5051a0f143a0832317422e0c02888ff0596029c4c145178116413c0e2937513ca08bc220828d07860f145ea8ac717522e2402882cb0806308417e8bef066a076c053897c881b071426b84cb0076135c28b81c7080e1dfc3bb81f729821d642064517838e00bc81c44d78116413c4f28441080e1dfc3bb83c5038a1d6c01d84d711fe148428b88ee8a4331e45f083231839145e1e083c526523fb4614873d1849135e5e68ba106462ea20e2c08b209e279416281c488831e243bb867108770a341168167163205a402b4407807610ec9ec93b50eee134438386bf080e01ec9b787ae8877059c8cd828d045a05a4142439387820f144da438fa332015a0e2cab503ee0714459438ba66e0a9a1adc3c103d207d40c08abc86b30e2c937830b05af169c16ac2491ef5095601a933d09ae16fc4db80ab255d) (ReplayFast.packedGroup 6 0x2d5483182bf06d21fe4664429f996633ac131829982d22282021c2a919d616b465985cb0cfa010c66482bf16aa1cfc35585eb02c5099609692a8848f33bc1328e4883ef496c12381f6851b4acca7182aa846f14b411b8ca3051a0a5e01d87d2851b381c6db8dcd0532370c165828d1c0a24646ff83f51bfa0ffc14b842b1c010a660448dcd046e328c6db828d1c0a0fd46fe88bd04fa00ac02585cb1c0e197402885b3052e4a1c1ff8e0102ba05ac215843327721eb46ff820514ca005c30984ff023637844468b771c050a5e6e6823719460a3470283f51bfa22f413e8deb00760ffc9888df112be4f0c700859b0b4613f427d810109ee11bc7018671083e4a6c00d428d846e2de46514237878e00ec02c83f7080610046fe8e051c02175424f85bb046e015c30286011b9a1c1c234801b051a23fc35485031d390a3694388c109f211ba11bc0890b76127c2ea8275044e162c8e6929f22b640ac516866d09d646bc207863284670224206422f851e0c3a110c44f08b62a520fec649099e50e20fbc297052a25020c2c28f0a8e0e440c2821b002e090c47b405f9da2088402f40a1899602820f7cf11065637520edc64b27a1029e14c847081132dec04480a7045e076c2018aba83b7029c0ed81671641076e05381db174a07bc9b3831d174107be053849903b705bc05380890bca2ab2053c03b078a1e243bb80890bca029a0e6c6cb0de1029e338809e811308bc1198089039a029c5cb9375161e0f141e0933318be30840288c7d03b61cd42b0807283b708cc04481cd014e0f046d18c20814f029c9ba830703de00ec596830517de076c5ea9367065630a20f7c3c1060e0e1a053c47517120b1c1e0808b13ca0db405385c8839b0224119828d078207bc0fb83c3078a2f145d48b7f03fa2ad4150829f17922bc42d28015057a0c645d0834d066a2e9417e81cd046e24721a6c2bd078626120fecba9069a4d8c0fe434d97520f042e4847b014e1a0c23d4307878a00ec21d809e83fb2e84182831b17490226143823303fa022416382b127b24d8c1838bc517520c142654307851a0f141658980846f14cc59041fd850e08cc14681fd060a2f146108b3f059608dc04589e506422f920fec28704660a340fe82cb046e022c4f28307165a2fbc18e8bd4860f0a34165830716520c845e84307851a0f0c1e28327135a0cd459241fd83fa07bc5e28b7902e108de0288233078a0b1c4c04233851a08b41198237060e16ec182803b069a08548e4805686db0c145c181db17090d3618281fd03de0f1443e828102e10cde0308067002d076e14683c3078a096c19a81db042a2562183c237164208cc19b830717410cde9b38bcd06560c145d24307860a0c745d2430584fe0ee211bc28d011208cc1828af1179216ec863825926c62e8417e8ba5066a48a415f8b7f16f22aec01e8237045e16cc30a8337055201c4200821500462aa43c4831f179a0d341b68307177d08de11b828a860b022401d9363051a0f0c1e285bb05fa48a48638b79057e08540ed856d0aca0c1419a8b83157e0b2c06b88d8860b0a345e88b85060a2b0a2b6c28d27022bd2182c3050dc908ce117823300462f14028828d078215b415f8c7d172e16cc85287ff20961f1c4468927262e4c122b6c475178908ce5e28051051a0f041e289e5161e2f949bd8b97058a0b2c119897e8acb0a349bc8be887730f0c755436d8c2a008c9b6849b01390c1e14682cd07820ee41e189e706da0c1c82987ab0e76222a264c4e5249909de2c384c9034e10c413b85070e0e1c143388356870f0e5423d85c884ef13242c3827709ca069c21884eb0aca2c1421989df007611c442d8b73070e015c24f8b2e870f1ddc1c386708acb22649ce42cfa676025403782ce8ab34c1c00793e68a7729b4163412d807604b21e9c4c907a50076010801d004a3242231c46320c24dfa299c199175114c613f924a8a5b2dec6fd4527995633d41928d4881471df405144a395ae0b941968b86883f128c0ba40818102183420f4523807601b2290d3d52241145e2ad85530b0108de81e82368a1f03ac8dc44ff8b6641fa1a6d377069912b63d084ac82a705140a9441981923c0a026c04d0831138601d8a8689bb16dc34344d987862ef226bc1190dcd133e2ea8d98869b19941a644ad8e4a1bca225cbdb0af60a6497d443780f6106e3cf8ed8881b1eb415143e599521e7c3ab86b108210e9615d8672873f0e944b3438d841e5392072c459261e039204dc65129a6110c04d8fd50ca210fc2ea86728137194421f85d529a6110c1c68651087e17543398651087e0f8ca69844301361414a2e911f0bba17841ec90cd0a02076c26e8e9d23ce1a9c434885f104622943b1886528da23fca7a8a108137194421f83e329a6110c1cf85e10bba43341ec945d14ae447c0ed84dd14a2479c04d885f0bd221cc96988fa873f19443fa80c903f607d421f83e307ce17542f094d31436110c2d185a10b360d94705828504360e7c00b850302ce3a741f2841b0896409c3c18705081a1c9c21b444b8036049c18e82b3010e02ac189441b8b42166c34c86a9157223fa1f2c651087e0f64a69844307c651742d0859b0bc21fd40fd8e0b03b6479c43488231d3a07d42ea8a1b0b464a141808bb30922103455c892507c91036225902687cb3dcc11083ff1f35))))) (q (q (q (ReplayFast.packedGroup 6 0x77c29e84f313d228841af87ba81eb1a9c06d88ef041a116417988c9049e0e6c3b489e906aa28147bf91e117c60c244c9839504362832078c0d701b228ac3c880990bca287c35386c714fa1bb422488af10f603c45128543288503c604c85e5143e035c35380d914561e4436386ed115e215453e844929d626f450e946509d1036604483590132179406b8a1f0d4e11d402180410f3e3bac04a807b17ae35dc36389290eae454c2c38a2481330d6402180410132027e97480948133010c1ac80991456287c2a1809f0242010c54980d708ea0d6402092e90ce219cc224839b288621dc40b88a928da27a4502835f23c22f8c10d830116820e5419840d7808628a204fc0db11de010c5148a1f15261afc00d81271252083c5158359013e2894106941f10ee22a4a3689e906be2b8c3e984da813f010c12583588133092c512409581121e7c715867080eb28d4948404386b2010c037c03b013d010e225803d8a0a289200fc42b1209001604484e51d5d0006000802d0002007c01581670009008e99989d4803f09649848000800b001412c8001007629646c48b1680330224559400580020964015803b00d601142314003841e1eda000c2590006014401e80190046007c021800104be001407a865d1e7232c415f92a924be089464c8489090a0c9465a40058006000412f803d0b5e010c00f80190046014412c80f101ea197487b8f49277a20cc41c88371e72165c65e8857112a223c658826302c612243a1919b260e20bc64c800f097a32fc28484808003010c00f8019007a000c03783cd01e2330c045805104b243dc419883d0fda1f2403a848923364c1c655914b001e1314000800505d60bdc7a483210b2a33d411f8333204101d687b8837111e20f43e488330fda008c0288259065a41ec868832319560bdc176859519ea431c04a859f000a1b14199823e80df000c0218cc3003e006401e825901ea43dc419904b214a335415f92a924be089424285268087007c01e80190046000c028825904ce09ac06b825d114201bc244925f00860afc73a8e3b110e43da021c26b04ba035c0218dbd00a203c40cc8e75159643da037c00304d6097401e8019003e035c13388a1008636f4028806f065a03c2037c0231cea43dc41e87c926764e8471d8e6b057e44441bc83251c95010e044802300a2096401a919b218e4aa473a84890b3a43dc41e87c9267600049d08e3b1cd60afc078819f064620bc725851f022202040ac401f807a000c00f826704d60974450804302d236f2021c3c7024212bc26181f10911007e01e8003003e330c12d88a102d232ac25784a5091207c469f401f807a000c134825f1142007c0b48c98803f12bc252848903e232fa00cc03d0006096400f801900de097c0218c89095e00c4983848880df006401e801f0006096464a8031260e122429184af1955006600c803d8006096401e826b04ba43b4732403d8006096401e825f21da32ea01ec25921da349200fc00304b2006401e80f1003e010c64a82651955010e001825904be32241328c98807b000c12c803d04be4694644403d84b2469464a401f8032000c0288259003e325401880f5260e122403a873f0472335200fc0190006014412c85af04be1d9c6448837111e01d407a813d19610066001805104b2356c135825d006246947308e7504464c1c03a84891c761cfc30a812d14b636f2001c259003243b47208261000635cc8d28075006243a478f8b551d064c1c1548615048e1cfc0968a5b01f5000e1308f1f020a2d5400c82611c8e00f45e18bc704b243b47208043003e16cc15e90f7106620f441c88370fda1f5c3e48895111e026416180fb218e466c2cf82470e7e43440b183230b2a165c30786111d8a1aac3628797066608fc00180d90b99000e3e4800100060b3c04a8193032a2024403806f03ce1db43648142820b022c1308e47003209648768e4100863c7c082826d1d0622ec118426d84b20894954925f04c212145d34231a1ee20f43e4801f00b64cea082d0f7106e223c41e87c91066412c2d9803d17862f1c00f82a9057e3a0c43787f90c2a0a2c79c9305258e0da438d82cd04621e4c08290530fd61a0433d83171d89098e39f90d102c6165c2f586aa84c3006412c90ed080639020f8c68915a1010e24d801904c2228413180fb095e129412381f10085098e00c829904c309b41308e4680872ebc78a401984b232cc6758263114243b4670804319de466c07d80190936129467381f18d1212da00ccced19d609640218cef260e00c45d1925f055200648cd80fb21da33842d790f7106620f441b904b0f92223c14f8b55057e33243d887f91e720a2c99d930503e208240cd871b21f602e43e6429f84b243b467090f7107a1f243eb925f05520b0a021c25919d643b4670829f01f612bc021800f00622e8c67690f7054220dc2cb867b0cfe19f44478cdb19ce0c5c1b487f9199221645aa82bd21a10a86675829f01f6010c0188ba304b232cc8768ce1095e172c87b8833098233241558225064a336c24282a0808709648768ce104460aa4676804319160b041628cc909062d52021c259196633ac676822321da338425785cb21ee20cc02184c119920aae15f82a1865a2d52021c259044633b48768ce121ee20cc41c8895106e223c0218ce70552165c33f90d119b6) (ReplayFast.packedGroup 6 0xc0c0bb839901ee4a1407a81e5027e03ec415885501a6002412c8041059228a451092f7045a4a1c50e810524c61e6401e41058c7a190417d87f10475034e0448303250a002402087690e2a1c7c19c8a2914462884116880d01a6192c3cf809f0bf61442069c041045a4a1c50e80d3144e123c2058c3708d6485c51240fb86064a141cc817700820dc494b8375050e1da419c8a291446288411682dd05b623940fa84f7149e287c8588a2481ef0c0c02082c900a2208440e8855104e0dc494b8375050e21c43b591ad143a00ec477848f0176289c213864b08923baa07ac33b145103c6037836500110366004835f00dd0266044820f155501be03780090082138c04c8273250e3e2412583a481330024020806f1f120262059c50505750266028898d16f60264004804100de138c14282410486192c04f821b008600540a28a031b36092c15d91ad057e06a427b83cb0d7e282a04cc00900de01d6271867280df01d401d846b00de059c23a80090082086c82780d9013200544d1409980ea01bc0b3803b08d6413c06c8041001211d404c920d255602ca06cd103044e2e02059d04f0012086c10e8041050a08bc04e88970b9204ec15f82b68133086c10e8013091a090c0218d0728f501d60378167011201bc020803b08ea46b41488009250e090c90691df13924aac1228293019e195401b807508e22fdc959844302f22ccc27e94c70796147c30c8b71120501d60449287048646b414892ab241a033c10b821b0ae901be01d84750012010404c821700ea11ac8d6829100de4be40b8406f807601d4037846a80eb026402084fb118200ec03a85050a0201049598a930d7e2884529943f1439026601d847100ea28ac00480410166035c5138a1f134e2894869809910ee23ac45489e928da13f451440d7807623ba059c03b144e23bc0598a2480eb00ec03a8501144e23bc5128471016713dc04cc041144223048a492b3143901d60448075008200ec23a91350be224ec004821d1076471404c86950d161a3c9e58a5d0622083c9b78a1f024a23ba04cca2708ea010403a893b001208748e2821b226a17c404c91ad0caa0a4415f82c1008640bc92a80f70b92212204cc03b00ea24ec41d8475001201042358455013202745c091030509026640c884918ca0afc377827505b501d601d8475001201040338a2700de11ac22a8099002a051403a81f50be2035c059821d050209cc08f880d01b2319481240d981121a240e285a7220e178c08093c281af0904406821d128102ce9348923139a0a044608d5916ca0cac5e0409980ce018400b829104e623da03ac089008249a4513806f15b200ec22a846b02d61d145bc8a8f1b3a0c745b2406f8012019c0308475008246b432a8291052625cc817816b0112033c32a803b040a2ce44fc84b90fea13ec238404393c24a2201ec4fb1449002602180990012010401e82bb211d00f604480db12ba010423a91ad051e28140048a25007a02643cc864b211e112403780b3145610dc270858511c221d411a8075125242bc3928a1f08e651da059ca050e6a1c6c6d188ef00ea3dfc50f409992ba01bc0048099007901be037803c8133036c512807501b62894477820d0f3e28ac50f85ef049d01d6477820d09ee28842f794828013010432580090056101a004c0410f4e192c33885bb008200f437180090f4e192c3388c6306ce122a004c0410f4e192c338803d0dc600241b48c41217a16ec88b915b0dba053a004c04108ea1e9c3258a05051e476c16e81f503da07ec00480410c9611d4502828f05ba1e9c40191868013093400487790a16264a004c24d12a60d24004406f8dc60c3201ec95d007623bc04c806f145200ec9bf85f30bf21e8c020864b0bca016c01e86d50aee4ab44188729140a288c03a80d7143a225c38880d9144213d405940d9a36a20fc43588610a06287a06bc0890bf217cc3d1864b0aee1ca436a91ad11a21c44207407580821124800403d808200f4224844f1532287201ec041007611d49bf864b00de28a42f9898b051e17e414986cf0e52288c38a8287013201d401e8a0502f6083496a8873104a368c1bb4099945601d601d8a2900de010423a937f0c9617e42f98c690d9e2d24149898a80df28a401d937f293e0102021c03b26fd010603780db0132140451288ef08b2036c020879f14561dc4477809901b224a42808a25137a02e406b847500860d64540820d0266083c46489e906be2f8c571821b00b249148d588e901161df41c693c5072a14d42a88074808302642808a2501ae0d64021804101e2025427b8a210d9219c406d80f511dd03c602180db11de026406c89290a02289406b84750d8e10dc07880f58bca2a0417940f186b2010c020867081b30264078809909ee036c06b879911de4b4c43b886301b20f641ac8a21239a03d48f390cd13d1036606c80f5a5d2138c1ac40d981b623bc04c80d706b2010c020809514561e4406c85e50a0228949698877115213dc5108a8125d5036606b83590086010423a80951456026406c80f18a02289206cc0db11de11642bd8095150251e4973869f06aa12c45118a0504362f8c8f0867306120aec20c80168133022450f80d708ea0d640218041013217942fa85fb01b228ac3c880f101ea28943d394eb046a264c39489bd143a281451183bf0c86)) (q (ReplayFast.packedGroup 6 0x12c0b8850100160f440cb85050b3e436c130835f0d7e49241ee89cb059d006627d8501041e006408380a5283a0f441e781f502fe060c005859d0842286200cc01f09f6083c01d803702ba012c5ad93c30b4207a40e781d1004e0b1400c4107841e16443b984fb003e14142808033020e079c0278183032e05cc3fa901f01032c7404041738a02041c02784fb041e079c0c18197003e141401983e9199e0202083c4fb07d60fbc2d081e90a0a140401984fb07de333c2d183eb02be083c2c8876f003e049421c945f092202061ee80658a02287a01bc20f0b221dbc00f84fb0a0205c449d9135028e234c62e8c670b42168c50c80650a5e428200fc4fb0a0a1404019820f0076059c0b48131006e1afc04081f5036206b40c0817f035e060c9228197020e473402b801f0b221dc45498da323e62334366401fa39a06bc0c18181036200cc35f858d003e11ac218826d025e2a4c6d183831f7e3eec7d4849d02e9041e04081af030200dc0b385050a0200cc0834081826204ac27d820f047218341648080820f1afc5498da30a5502060b380370102161c11f4081841e13ec04085a10b3a04c4095823922f200ec306803702d2059c0ad850102e611ac2c680570c8a089c026817b020e48340ef81d3272a0dac593819482e7083c27d80810b420904282803702ce48544d58b80810300ec28084fb025604c411c80810c1a00cc282803702e6485435f8009152610541108f10847f00242b74173807604ac098823905be45e4306803702d2059c107846b00ae05cc11382e3047e474c2fd82d685c700dc0b382e180121c7216fc03b0a0a059c0b4812b026200dc11c820f09f6168c12082df0b3e45e4306815b05c211ac2c6805702f60bc418581950cd64d4438e42e1806e059c2829215237e2e0216fc59f218d020625488410b4a020216dc027036a05e2167c6bf12ae287a166c06700c20262165c4330096026201bc133006d0b260f383ea8463089c11840c181821e7c134422184422442044c089081d071604481c4808f022402342c381121eb2155c08905c50a860448460853f022422942998112119a051c08901450216044808481fb022407e421181120842149c0890de90196044806480c70224031429181120d12147c0891d290a2e04484de850f022421e41bd811206f2136c089121d09ae0448e9084d302246bb41078112041a133c08915c107e604481f884cb022437c426381122a12130c0891b65097e04484dc84bb022419f425b811236b212cc0891c5d093e0448b94849b02243a241c38112070a125c0891a89092604486ba848f02241bf424181122fc211fc089187108ee044853684730224599423781122ac211ac089171508c60448ad4844f02243f742058112204a0f3c0890f0d0796044878283bf02243ba41a981121a320cfc0890d09065e04483de832b022431d4193811218da0c2c0890b8105ee04485a882f302242bc416d81122ce20b1c0890ae50566044850c829f022475741458112134a08bc089022d050e044847c827f022423b413d8112358a09dc08907e10436044810c825b022411a41258112081207ac089173d03c61cc823681b302243d682a6818703c4061803b1efa03641b186d501ea13f48e6850515d61acc8bb868b024a092416b82df0c9a11bc8088efd13ba3c341fe8ce4824b3df406c83630daa03d457586b322ee1a2c27e91cd09b22a0a078c0d906c603d43ce8bba81b303648bb80f127ce04160078d9281b30364078839d09fa3df41b186d501ea278c09280c3020903c60788125852e3df2078c0f101b202ac1d18f7d06c61b5407a89e3018613f4082cee919be47341fe8ede81eb03d47be40f1a2ee0c2c2df904481b303c405583b706c63df407a80d905fd03d613a867881e305248bb8363020a1dbc3bd80f501e104160a48f7d06c61b5401d83b1075e083c3e99121285e1e744ba40d9a2ee1a2c01d80d90e0a277c383850502920d8c01d80ab164e0edc2bb916d08ea029c4a240d987620ebc18b91270eaa036207ac089159a243a078c08922ee1b5401d857706fa0ec41d7863b06fe0366107837a818700ec5578f2f1fa902ee00d8087065a378c64f84031bcd006e19083230035027e044812b026206c4204406f8a0a52aa020c0890c6500f6384833c801301444c680bb00de03644f4803d013e01ec5158a29008203d400440bb80de1c4404fc0f100de027c51580090082036407a89e8813f00f4004804100660eb483a8a25140a15ac1dd809f00de289c1aa80c30f3623bc602820d020a1e0431c87730ef6194c32a864f033a0ae41b98b07143a1a6429a8a23145202ec34e90d3190a05ec510887310fe0f643f2886b027250c428941058082002404f803d0066289403780c3180a289c06c89e9024a0414078c0f11451049600680150085041601e8033144a010400480c311de083413886cb007a00cc512879b008241d450283bb0ad60eb494393a305c2287451880cb0c7a288c38f888310e6160c906853515d9027e325809e81f7234415d40f7951623c44fe40c3818634cc0b68196807b24a407b8735007903de0378009008228ac06c89e906ca28a407ac1df140a09c410e821b045d00f60048041145600f41d48727030900f65028a2b007a03644f4403d866603c41e5803c81a7082406b403d81ae) (q (ReplayFast.packedGroup 6 0x24051801f03ba0eb403d820701d600ec019873503221d7c02382c716c2017c238807280bf404404f8990808f11044c8401f8126028c01d804700be072400f82111fa9007e023805f0392077405092290b3e167400f912680bf011c2ad803b0126022c7ea81dd107600cc8878bf703de017a045c0a30f3e011c2ad803b0066055c7694047808e024c0ee80a3007600cc063875f228a2cec08e83ab03ce22e47ea8b931b4e0bd40e1808b21ce06fc0d9859b02f6347c02c8237016e46ac50980e4818f011c0ee80a30ebe45141d581c321ce167c8f08317029a1482023c093007600cc063875f008e143c91485bb1faa11bc11d836e808f1d7c0808047035e03240b141018ebe06ec0d783ab014607748a280932452166c2cf8d1f224e47840bd40c981924832063c0a31ece2cec58440938126083c08080a3075a086c292804302fa48da049c10103ba028c59d809305ba415412181fb018e09cc501409381460774080819d0ebe083c10c84290126070a10cc1af025604c48bc8238833b083c080818124860eac14d819d03a2403c90641c3841e073c62e81f5059a44d20cec727154104763ce83f2820308649298219023a110c08081c30ab600ec01987350322404441d819d00e700247838ee31de23c3c6b782bd00e506760188ea90d0645e40ce9054823b154c5b091ad1261040608e80a303ba086c10781c30ab6154c156914302ba0b340309231002e033c83a81dd00f6028c019819d021608741fc927915d6141c4e68a4902a6169c12281008433070c051803b221e08466499140838700ec019821103b6091c3a687530aa600cc15d91ad250e234425c84ef038508463a981c907560eb40ee803b0066423c94190110012155a100cdd503f30cac76841e7848e3d9c58441dd814609fc0ee879f03ce081c669867083cf07743cf80a304fe081c3388f23075a11d459d855b28922fec0f341dd807600cc23881dc83cf143c0b48a1f131a0ef413d8d570a2e12bc38141dd814609fc13e8b7b03cd051e09880988147028c0a392a88147051c33c80a2827b456c42240a383ba028c1d58147027a1dc43b9879d0ea601448d28223044a0034007859d0b3e0a9418b8d5704f60cac0ff851b041e2a0c4d781ce827b077402881472372088c112800f0b3e04f42a9855b092e06c61de8a1e827b051c111800f01460eac112859f062e00342ce82a50b36002c0d881f903ba014401d803318ba2cec8a2867106a604f48d6901108da344a0e1c2d303861d5a0fcc1f7028e2c2a0fbc00112b907a61eb804083bb051c4c640a3841e067405181b10efa41540f5814723020b0c152859d044906c60a390e88147051c874814701460ac433c8a8300022542051c20f0145051e1d6807b040e00ec0d881dd03d221f4098812b22f20eb40ce8283028e49ea0f4c1b100f603ac0b3874683630eb403d820701d600ec01981b108e2079e004874683bb00ec1d6875f00f6081c88741b182de0eb40ce875f041e450c01d82ad036207ac9e292c1058e4724015859d12e603620d8c2ad041e0b6a03fc8c7176e342a026c4d10b7e071407d919b27b207ec01a919902d20d3c0b3804d209204dc00a82c700fe0a1402b809c80ff07d416982570716446c618404d82ce00ec26885bf01f605a48cd93d9006a04ac0ee860d22f207ec0f682c700fe4b4406c804d244249840208284830b10cc092417380f23eda0b8c433033d051603c80ae822701e4079c0f3004e40bca03801905960aea017c053002600bc0d681b903f101e603b8079046d001627293c308660012083c4e7025903ee99e868b204616fc8cd93d9006a409c1ad92af06c207dc96c40f98b6e19b409d81590c0d03062178236814b129c12d40818a9e03ea032c0c10d7d007e098812b13fe490c546807f04010046008821080332dec00c803b041e140427d858d00ca020400f850500661afc3dc8a1e8103065c135843508d6192c05240658032007c2c388a710da00cc04085870b1a13ec280803b00c9020600c8587003e229c162886c80cb3aa41d88d2725c619a49e3825c803303e4280926900321414019806501f2020428282810c1103e628080f92346006411f40f980321404062c83b170102060408672814b0f84a1684928103020490a8019232208fa040c0190a0a14040ae816f01020a0493487a70cea52cc00490290431026e004836e8103140493480190a0a00cc032c6bf15262f0201bc23700ad006610784fb0102090400c8587006615342c48037014a10e404d85010b360f3c2828ccf0516007c1de8064814b140410784fb010209042cd83cf00321624019854d03ce098c2828ccf04b2161c8e6803715f20a2c00f803b0dd2067c11b88e901f2015c7ea83bd050a044a040c01f041e00642c484fb006615340c08263001642fc280828b0012141428080650d7e0ef201bc2c907d206140c090dc803313ec1078019006e07d421982c8806f13ec00f820f006e073c12080c503a100de00c858d09f600cc0c08183006e0fa486e8184806f007c10780190b1a13ec01981810306098c280800b07a2065c28280810032163427d80330302060c13183e70862007c0f9820f009605c41aa850100160f440cb91cd0a0a00dc2d38249028a0f7454b8188806f0064218845f003e07cc107858d09f600cc0c0818304c6) (ReplayFast.packedGroup 6 0x86081807b01d63c4426685bf02123c3438380210916040c03d80eb1e2213446ea80211da213340848f0d04ea138c05f8114804301ec08180eb1e2213340848f0d04fe0082075c69902062dec0848f0d0232375408181091e1a0bf476880350b760c7c0c4407b81d63c44081807b1baa00d408881091e1a0bf42dd812103133b0411489d709c602fa090c2fd063e3b42088c07b209e375203dc0eb022220ec08c402182d237542df8a6d00f60082088c1031e1a20ec08440eb820633940758f0d08060482075c103234603ac2b7410382de3b440b38dd5022a059c6ea81111e22040c984411182ce080205fced10b762de42b781890b76175406880fb1e221c3408c8dd5006a48a408892930d8a0aa44d28369045e169405f86571e0e109419488a31dc60afc73f41898ade236c53d41099de2100c67240219ade008438581f11e1204240c48f0b0942277c78585bf1ade3bc478790ef0f6224a44198e7f00221ce435e8f07251e459a0c4c5bf07a64df476083211dc5048641d8ef080f735bc090807b03323c2c9be8ee282332de478881190ade16ec2ea80fa82331c440fc4115863a3b02081c27d024209cc01581030aae3b442df811515ba00dc1938ee2820709f4090818903221a2c2df82731efa0c5400a81190076040c11b874900e607920c8c27d0a81045678581210d16364c1938ee3276a0afc6b7807b1e1e39fc010847f06d20c5c1898115291906262ab85bf240d061627089551265058e01d850517ed01ce8838072805300a409b41578ad23e345cc40658bae097c032407b80f635ba0a9c5a10b3a03ea031c0630e6206520a6d0dd02b105160ac80fa823f1e744e7411b833624a2089c07901590416008855c8203046c8b440fda626166c5ad40fb8c0e138c30040f98a0613f424a40f398764dca075c5d501a103962cd85a105a9034625d84e31e6503360048dca8197138c07c40c98b0e4e6a063c7490e9e04b2059c09111dd028e8cb85b70415014e14e890a805f036c3d1802f09c6014a044c0091b46084a017c02f05d1014e2828ed2805f1c4401780b2809f036c3888096805f00bc3358e37207e17e46d787a300821bf439480a311a2111c0fa81ed053e099402b402f81b61e8c027904f072600bc02981b9035a08143bd8a9f00ae473488184ed0309014e02780db03ad00be36880c7005e2d8a027c50301b6480c027801500264dbc07989c325f61e8c00980c7025a003c9228daf002219c446985f90e224c7c3948057023e018c479404f809e480c3d189c3018e04b4089805309c617cc2fc88970e224c74469805701fa022447940538f46013c4e18670809f036c3d18053009e012c02a80c916c5010e02a804b0085032612582671efa141489080ab24061c2c27e819f06aa029c3af825d03060f740c440c78ef21b4c04240a3825a1ca4127409f8aaa2402013c0270289024e03c940680e72d4c0684043819a0aea01bc03b0d1600dc1d48317001e0454049809f03b21d443a580c90086093411b82170b7e08a405182d700e60d2413a80470c9a0024236874680e752340c9828480871d2c3a8868b03b2027c01b83a901920c5c08a81ed00e6031c15f804280e7027c039803707521a2c18b811501924cf449d80cb008e0d2400787552866024c9dc85bf16f20afc26a92090135032e3c093d517e503261af8558818f0d2416c40a3842a104201bc0a3013e030c00893dd075e16fc049809f0d1607643a8874b0d82140415d80a708e2011c54e82910c4e0d242178036814716fc115800b18c2024c04f87510e96002434580c30d8213dc042856e813f1a2c491831507520412049c68b01260c5c0078ca681271a2c04f800f075216f400880931352484a04fc3a90d160c54061868b0b7a024e26686c080f7066c6ea4073802201cc1d480b080e71a2c00894588087512c1a8401f8846094a008c0430022497c00f405fa25e44b457682cc808f1d443a5812c8087007c00893e50086083c008801f00764f642df850f1d6a070c0e7822b07561d443a5835520d609c40fa817f03e2002c900804709ee0f940428fd5162d011e9ec84750115010e008801f0eaa010c10793d924aa07ac3be918102fe0b34a6e82711f8e0ac44c64043803e4f94008c00901d60eb400f803b00661cd40c8820f008e004402182030a92075416381eb2302459c3a7926105560364325865503b640440394043875a083c0089143008e01ec075801f007600cc054902f0b7e010c02f820f003e07442a9855b24c24282021c01f075a083c00880470086024c0e8855b007d024e00f83ad0b7e00ec1078011228602a4817807b01d600cc02fc1f5036a0ae45848229059a11c43a3404380be007c2df801101d61ae42d38689008606d4045c07f143d010e0548011075a007c2df805f0b4e083c8a186890d16054c00b902f00f603ac021812480bf007c1d682c10b7e00ec1078011228602a4817807b01d6169439183f90c4e0ae45a981b504ce010c0ef405d8ab64982021c04f008a1c72008c047003e00ec099926100ba04c40958133075a007c163919b01f627fc008920d205e0a9c06581bd0572010a008c011058d011e00f870b003e1ab403d879d0d6610441ab801f0d5a01ec3ce803b0d6610441d690a30d6a00cc5fb8ed11dc611e4785831b064e3b0412a8dd4803f)))) (q (q (ReplayFast.packedGroup 6 0x4fe5bd80690f4e04fc271866f276e026a09fc0690f4e1414814815d296619d2034c1670a0206740048a1f00d2161c0ce850102ce13ec50f8009027e2b3c03f413f8f4e117c2c3858f033a14040b384fb143e002406d8155027650b40a7807e806300c425f413d96f63ba463a8ede8277138c8c3413389c63c8a096c0550711046602a88a6820f019c0d640fb9a463a842019434819704b427580ca81a30aec05f40658c9601948c340af82aa03e204fc3a906b902761d181810739025e1958f1c810f066c647407b936a0bbc508401b95a6006c043832d1bc5018e0ab80cc807b00ec04b803d00c6140404e40638e0e018a01ec707007a11c4031c00d00c500f6057803d00c703442eb8132808311b4031400b81f6175c005811900f61914098400b89c6002407d81070f3e002c8ad85b9027619d2005c4e3001203ec2eb810701b617e46348aa50082192c407813b0042002c1ea8649013d04ee271890d0b1615ba099cb7913be015a098cc69027504ae28f8f27033d03ee095871102de041c3cf86750c8e03ec2dc800902d2041c3cf867501b61914323811916764194010856f013e13240d8412b820e1e7c33a86450c8e046459d8b792322015a08cd39300f5041e08c84e3020e145208cc119020e19ac27183670292054c27191170a62003c0e34119820e138c65b41078cd607a2080d16d008d03fe02a912081d3091494340cb80960212047c567011e33a2062c1f5244d030e2df8a6c814705ac16183368103020449b8cf481030fdc2018f4280c7404405f402994a6008200fc05500510036006815309c616ec09e400d89c6310483584bf001a3a1c298800f0f4e05644ed8316801b1c442718e8700c605042dd90ed05fa2de400f906b01b6054c62085310baa003442284d724aa02fc74c82b6801b14c42e98153097e00342718e87028216ec835866d058e051415383850a35018e00f906b09c6192c38880810cda054c25f85bb0a623a1c007905f028a174c163806310890206388808105f214c2040d4b7017d00f601e801fa0d63ac42718c410146054c3cf8011003e51d44d8875f097e127c743800d0102514200fcb7b0012007a051c0a30839007e00f80c30f3e1d7491f870901b61c9c2718c410b6e417c008836726de24aa061c79f0b6e1c243a48144803f00f43cf85b70e12007c3a58144803f0fb400f866b01861de406540c3802204fc0dd8198803f12fc005879f09c616dc3848a7d2032494c051813f003e1a2c422403d89c600f2055c519020d028602a820f03a102664ef84ac812f1c1c0688c530ba61744023408980322892036d43d14c1015605580a1012e04ac098820f007608a4036859d00aa056c06140558142004409880970452167c2ce803b00da43b4055812b0266015404c81af02fe060c08082c7054e4a2494381510111026601d806d041e074c099812b012e43b4891919b026208a42cf8169014202ac2f3805522ae0afc47b80990002004401d816700ae21f47148966813300ec81480df181603e443e841480ab04c404b82290b3e166c8cd912321da04ac099820f0b2645fc09280990202012402a80ff143d030e0e481bd058e45e406c40ab82d202ac05083a7030204ac098820f22f20b4445b88e90e560e02055c0a1074e00ec06181330156004435f80a10302025c0958019041e00ec14a920d0286089c074889f018a21f4876805681d3448c00040c59db6136c81440a1a552025e0b480e902ea03a408c80190076028404b80e909fa06bc107803b025604c409981a90c1a0b240b38119003211bc06240a182da03a40b38119002202ac09980a128c220ec97d8173028e2b5a0b9c1670266104c3548173080905b6074816700760464008812b026604c400c820f02f6518497d88ff02da20ec0d28173080a0ca437741a582ce05cc352416d835218340b6417b81d202ac99e9177026604640088c3102ce083c05081af02f60a12050c0e90156083c0ad8133007600448bd80d90142030e03682c6814303a400880ab01860ec494993d908ea02820bac15b09fa23040da414782ce046414291cd0296051a074c1670266004435f811900320a1441d815b0a0e051c4768b8105ca06fc11c80e902ea1aa40d241bf825604c400c860d0575051e095813100aa440c3068146836b123430d4173803201f208cc4e3003200ec23880af97ee02fa03bc0db0162002401880db03ba04643ef806d002208ac9f282230b3e32a4754938f015e1b5c03b81df039606fc820824b02e606d20efd345073a0c5c4fa41dd8fbe19ca08ccb7b0fbe04620dac1b526b20d1c1a182848233036c63f867308ea1dcc76982990231076e10684f082130e64084411f8d6a047a08ac0db022903961af80e48347014404882090345071e2cd81c683b31e044d041d7856a0f220e1c0510769061e0c3832e837716dc15041b996b6473402b41b5a24e0a220d6c9f9046d0676280926881e7066c079408f811e313a0cccbcb125106560048bcb03aa24a20c9c3b100220eba049c03b0125032e33580ca8323138c5844189944e116c477416d88de4044010412188e2008208cc2e70e8d04563258649285904460088928821305dc94a4103a0b2459c21c816c81d7002477440bf8012008203dc5b701f5004e2ea84e5263e0fa400984950b3e1a44620881b0081) (q (ReplayFast.packedGroup 6 0xd5400c84e306be0d94166804516f622ac03a8ed90f1e112402a80a102fa0c440c18019011214e42be842d01f621dc03680bb008622a434c81cd258627ba00ec05100aa017c03583ad0052059462e801d06be0d94166804b16f6002454080ee8097046400c86bf099a002448d853901ed007602a806b0052059400e82bf235d007602f8061003a008e1a081f6803b0064068806106c601540b7806b005231740b2820f039e0eb402f80510c92012c0118447203e4d04876801c80970d8c02a802918ba28b4025406180aa083c014811902ca0d9c426870b09fa065c030406b80a2064a030cb7b07f5017e27180291d5601541078c5d09c60d8c620818f0479014602a820f030201440e84045808a0e5404e80a0808b011402a83b1041e0604028c029039d01160b780eb001203342018b7b1db9010622e943a80770004142400b80162c22018d10703c900b603e92b280530024018802916f6021c0d9802b8ce60d5400c8b1702e20342014c0870032028a009c49b00260ef200bc03b002d009e01d8188804b00ec0c2401580760b6a003c03b0899001601d804080071e8c208400180120004002808d16f205ac0b38003000e13ec28085870b12287c00a8ccf16b6026a00ac3bd0516026a003c0070145000e01d800701250006003800500764ce40038009004200ec5fb82970076001c00a8001001200a4943815d02d605bc0b3802b09f61e84001898d1b260112001c2c324ce0a3407680dc8003001c002803b2672000410e8005011a01845bc829700060ea43aa874d0ea6026c0b5816f0dbe032c042823509ca0a1c4e34003802a00140468b7902de059c00480030135005e1598e9d00f6049c07840158076009c01d8079000e001499c940700320abc05f4007800205bc00b4005801200045bc816f02ce00ac01d800500c60144045821d002a044c0034015a6261d92003c00116f205bc002808b00c600540038ed51dea4c6c04b400796f20004002816f011600b40b78063000d00561e38adb000f046c6474005800e3c6c0b38001000e2de478c816f1daa0254015816b00c22dec02f838d00d60ffc010801500fe001456d40158b5e35c46ec8767106e223c00a8d9327120aa474087f901064c1200acdd9064e3b9a003c09500be01ac5bc8167052e00540ca84ab00564e240388e831aba066c012800700ed01c60158d93055212ac2df80711ae635546ba85af0ece172c30a8833106e1fac447867b0c6a1cd481385030d7901c6255819b00e21ec403b8f1e802b025401d802b02d600040308b7b00be059c4b6838d00d616fc5bc82971a9a376c6ee8db50b5e172c0538d9327120aa46e08be70cf602b424d807f038a1b0c36080f9022e011c00a8072815b185487787f9106e0da44478c80814f059c02f819480ef16bc03b81c0812b00ac000806116f6017c0b3838d00d63bd40b38dcf1ad6066c5bc8ef712da00ac04a93891cfa3be4639847f0106075a04ac1671b9e05bc76583271db9017e035800102de059c015803b276a01e402f80ac804b009409487d510721d9c8778f1e8127141404a406b82ce2dec47380a7143d011605981fe80032de414b8001001200ac114859f261201ac022816b00764ffc5bc815d02de0a5c0578093025e230c69880a502160e7c09e40afa1da00ec9ff8b7929dd024e01582290b3e43b49848167007640a428180af077a037a025c36725d20d4a001c02d0056012c01d800300424ffc140867301262fdc0b184fb16b625bc2ee80db29ea140406385c91372287a06dcc531321024e0ca80db00be024a06dc03b27fd03360048cde80cf019c2718e8680cf19cc20d80671e4a069a033c0670ebe0ae401e8b0880cf036c00880668103020479d8f3707fa33c200ec659026a2e1c07d8b511696087c62a801d01e503060a4806301fd01766d0805d228102c6271841a814f1404051c03b012b2fdc09040878076019e16280b0802f138c045806700c6036c00b800916f624a456d816702ba05ac3b2828f010d005e06d84e325d201d403480a7012a0344654808b00ce018403185630316106400b80c10245022e033806109c64edc0518191011601d403480d10856050403180091252366c1e58ec90a0e033425a83b28117018c03493cd16f600240b384e509ee022a066cca91daa2c6c40540a384e61b7a031c063014601840339245028608da051c06309c619cc051806300c2019c03480d1248a10cc11b40a380c62dec2718009162d018e03480d10c92036c107802b1b1205e4062859d239101464c6807700c601440b380a3016709ec1958d56814705ac0ae8297055201a416180a305464a1c06840a38b3a0aa46304077855231ba031c2a900ed014606d82a9004e05ac02880db00c6028c2718b7b125202cc4fb40a380c601a4068864901b605540ae80a300561832051c2a9088e049413c818d22cd018e0b3802b00a20aa406d8d8904f2018c07e81b90b42028c0f981fb046d028e460823280c701a4068814b09ee0f8c051926916be040c0c38a1f0abe018a028c279005601540668051055205140088d9327c62dd20a2c077186905065bc814081a352dc068414383f6138c0a092e927aa0f2a0a0c0691e8104fe05f90cb296d01a6282813f16f6036c03484e3188205540b384fb0a0200f406684950fba287a034c0690ce5) (ReplayFast.packedGroup 6 0x289c01386a70c7d000e0038a21000200342808a1f001628a401989290012138c792819100ea287452a844907b61a9c0938d691e0a37441af8002801b001c00080d7001200343d3813b09c63c9450e844f1ad203941af83e900d231c2006c0010af600340448928801b289c515800b004e2a04004800b1452001c51080bd143a17a4432863f114a22b44de8825113618ac4c69277235a491c502400b8a0a0002003c4fb000100163d3813a8003002405180d7000a00045158a2508b2083400480d10c92001c494902d10f21f3c97d895d00b6038c07380b70172002c4de4007800a034432492fb000a289406b8459017e00bc06887a30002083c02a801516f60304031812d00ae44d403782510a3a08c2002ca2501ae11640048a290f3200344ae805b03b61f640298737000a02dc05c89e9143a19244de800b1252001c060400b81ae1164048898d23b6002c502869f1455003600480a3144a28a40688649001a0d54003892928f20644515400d81ae00245128459001a016427180bf16f6015c0688649161232a438e94c724e6473427b80c9134e246a006c0d7144a28a422c890b10f21f3c43b881f0f320834004873701ce287405b81e3017226f400290d720c227a4116800d06aa4b22006d061048603a427191af00122dec006900b0e3a1894083400da0c2090c099808b0372235c27b808e800b035c5128459121621e43e7820d0012039c05c89bd0f321cdc50e8a2708ae0f6401640038d7e1e7c0018161003e043408a82691611000e9ec838f20921afc3cf803f0006019412940038f3e04ec0c8821b136e0762000c505144a0044012800308b2005c00083a90a060014006853e800b140c504857f10e62094006800f0e3e004a000c009000a116400b811100220094000879d0a5214d42bf88790f9e140c4b0898f00b62c0a002c0b10009005e0888011004a00042a281270afe21d443c90af0f9e51dc0d18018800b11640888011004a00142818a1f0a8a47f4a3b4005800a116408880171dfe010443a887903c242bc3e780e301220444008802500060e54000850306ca047429a8a0521b2027c4c7401780060e540008a110a06027c50f899d0a8a049c04881c303c20382002c459022200440128001000a140c50f8545024e15fc43a8879215e51dc508809f0f9e068c4c64005800200140888003072a000429a91c7002e0066502809f1319005e1b285351dfe21d48578873104a1e6c0888011004a000c1ca83bb02ee51dc25980d5118a04e4006800f21364a5c180884b13d1003e2818a3c801b047c50f400586ca0472001c5050012000457b83d70145000601e86b51076001400d879d0eba1c9c002801b0d661ab4385800d001e08a411580030002006435a8011127613f48e28465002e01fa006c00f0d6a004409b810f001a08e2002c6b3001e08a435686b500221e7401b874b000a41241b2803b22ee00c45be40058d66003c3a582290006000400d80190d5a1ad437d80470202441c3858397016a0024002807f09f206aa007c00f0d5a03e400d8039001200d403f801880371ab4359801b22b22d4c282800480371d240f240038d5a1acc8ac81310005006635a8a1e802721445048a3d0026426c22889ec8027042494b894a801b148c0264007803203443248015003a015400d85530aa21afc0148009001a02fc33980072346004c588843e801b006400e800d002a006c01481b7041e0d9c47480d10012154428385530c9210bc219834b015619b40114029803a00340db800909c6008e5bd802a8037006400e81050036008c835816f0032034400e8029003a00340db819e805310cc26382e0804700341d3801d0ab6005400d81b7098e0024015866d029a14c200dc01901a2005400e80110aba13dc3398153025607f200ac019009d003600e8055001a004400a802f24aa060c0374015801a00648ba80d0801b057c00a801b0032034400e826708660034339401b82de0034014801d0032034400a805524aa2dec28f877d23fe09dc02183670046006a021c055041e460496084e306be0c4400d402980aa07ac3be9255002a00640688649003a083c2d28153014a00a49aa813f273a13dc8e68075090d00a610780550efa07ac2d280a502a600545bd801d04ee006e05d801b01d6100c066401580320344324801d00aa00540149255018a16749d74029802a504c00e40158032034400e801506ce138c014806702de015458684a28053138c3248055041e4954960877d02fe031419b84470c4a188456b82c700ba027200ac01901a2192402a820f0292005492a877d018a111c2d281530c42029402e934102de020456b832305c900561af801d041e0054004800d0e39007602a8051003a0754050806702fa00a402f8363001a011405488ab12d2010c0248a2d16f6368c56b404380a20074050805515da00a402f820f00320d8c00681d500ce011405480d102fa25a40308649115644b4025844716f6010c283806b01b201b42cf853a80db07540618afc80d716949a08afc8097014400e80a100aa2bb4014805f00320d8c00681d500ce011405480d102fa25a4030817f0856012a030c64902fa4cb422291ff145a303480f405f80be1c443d18055003a07540178019027d017e0148366809705bc47c4029803a02840be805503aa019c8968aed00a2))) (q (ReplayFast.packedGroup 2 0x1f2a002c0d7001628a4000800d0a02287c513800714420024019892901a6000c4c6802701221a9c09383a110ca22bc3f087d10341000e0038001001a140450f82170f42002c0048003000a009c0108417019e19544e490c901ea152c392809905261052001c007144200042808a1f001628a400489bd0006) (q (ReplayFast.packedGroup 1 0x1fdc137400580060004282830c80070004006803312521e840038a21001628a436480d70012000c4c68091000a04ec2718f25137a287405c83db089e) (ReplayFast.packedGroup 0 0x6b800312ba016c0008009000a14042828a1f145217bc35386f71162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37982 : (runProg 6 (evenMask 217) (s37982,get4 s37982 0) p37982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h36 h38 h76 h82 h88 h90 h96 h100 h102 h108 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4517 u32 32) u38 38) u96 96) u102 102)
  have u81 := (R (R (R (R Z4518 u32 32) u38 38) u96 96) u102 102)
  have u33 := (R (R (R (R Z4519 u32 32) u38 38) u96 96) u102 102)
  have u97 := (R (R (R (R Z4520 u32 32) u38 38) u96 96) u102 102)
  have u26 := (R (R (R (R (R Z5533 u32 32) u38 38) u90 90) u96 96) u102 102)
  have good : Claims4 f s37982 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,Z7841,(R u1 Z4 1)⟩,⟨(R u79 Z754 79),Z5636,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1831 36),Z6472,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2694 u100 100),Z7121,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z1012 82),(R (R Z5807 u38 38) u102 102),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z2108 u33 33),Z6706,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u49 Z2927 49),(R Z7407 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4868 u38 38) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1235,Z6062,Z1235,Z1235⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6821,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u108 Z3107 108),(R Z7536 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5316 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1482,(R Z6296 u88 88),Z1482,Z1482⟩,⟨(R Z2477 u44 44),Z6974,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3257 127),Z7664,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z909 82),(R (R (R (R Z5719 u32 32) u38 38) u96 96) u102 102),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6522,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u113 Z2743 113),Z7151,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z281,Z3847,Z281,Z281⟩,⟨(R Z1071 u81 81),Z5867,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2143,Z6736,Z2143,Z2143⟩,⟨Z2977,(R Z7442 u118 118),Z2977,Z2977⟩⟩,⟨⟨Z459,(R (R Z5116 u32 32) u96 96),Z459,Z459⟩,⟨(R u26 Z1294 26),(R Z6114 u88 88),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2331,Z6842,Z2331,Z2331⟩,⟨(R u127 Z3151 127),(R Z7565 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z692,(R (R Z5389 u38 38) u102 102),Z692,Z692⟩,⟨(R u26 Z1517 26),(R Z6350 u88 88),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2530 113),Z7006,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),Z7690,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3654,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z948,(R (R Z5735 u32 32) u96 96),Z948,Z948⟩,⟨Z2025,(R Z6562 u118 118),Z2025,Z2025⟩,⟨(R u63 Z2823 63),(R Z7310 u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3883,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u82 Z1108 82),Z5980,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2170,Z6775,Z2170,Z2170⟩,⟨(R Z3015 u90 90),(R Z7494 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5160 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1369,Z6160,Z1369,Z1369⟩,⟨Z2358,Z6873,Z2358,Z2358⟩,⟨Z3196,Z7598,Z3196,Z3196⟩⟩,⟨⟨Z712,(R (R Z5457 u32 32) u96 96),Z712,Z712⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6388 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7068 u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3372,(R Z7730 u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3718,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z978,(R (R Z5752 u32 32) u96 96),Z978,Z978⟩,⟨Z2065,Z6620,Z2065,Z2065⟩,⟨Z2878,Z7350,Z2878,Z2878⟩⟩,⟨⟨Z375,Z4812,Z375,Z375⟩,⟨(R Z1180 u88 88),(R Z6024 u118 118),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2212 u44 44),(R Z6796 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3068,(R Z7514 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z5261 u32 32) u96 96),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1429,Z6260,Z1429,Z1429⟩,⟨Z2397,Z6935,Z2397,Z2397⟩,⟨(R Z3229 u118 118),Z7640,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z732 15),Z5504,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1783,Z6434,Z1783,Z1783⟩,⟨(R u113 Z2636 113),Z7096,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,Z7765,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3542,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u15 Z760 15),(R (R Z5656 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z6486 u118 118),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R Z2698 u100 100),Z7127,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z244,Z3774,Z244,Z244⟩,⟨Z1025,(R (R Z5811 u38 38) u102 102),Z1025,Z1025⟩,⟨Z2121,Z6715,Z2121,Z2121⟩,⟨(R u113 Z2946 113),Z7422,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4872 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1273,Z6076,Z1273,Z1273⟩,⟨Z2295,(R Z6827 u118 118),Z2295,Z2295⟩,⟨Z3112,(R Z7546 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5354 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1493,Z6306,Z1493,Z1493⟩,⟨(R u108 Z2492 108),Z6981,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3261 127),(R Z7671 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R (R (R Z5723 u32 32) u38 38) u96 96) u102 102),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2002,Z6530,Z2002,Z2002⟩,⟨Z2762,Z7159,Z2762,Z2762⟩⟩,⟨⟨Z290,Z3860,Z290,Z290⟩,⟨Z1076,(R Z5899 u88 88),Z1076,Z1076⟩,⟨Z2153,Z6742,Z2153,Z2153⟩,⟨(R u26 Z2984 26),Z7450,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R (R Z5139 u32 32) u38 38) u96 96) u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u26 Z1301 26),Z6122,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2341,Z6847,Z2341,Z2341⟩,⟨(R u127 Z3162 127),Z7571,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z696,Z5411,Z696,Z696⟩,⟨Z1535,(R Z6358 u88 88),Z1535,Z1535⟩,⟨Z2541,(R Z7020 u118 118),Z2541,Z2541⟩,⟨(R Z3316 u96 96),Z7696,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z952,(R (R Z5740 u32 32) u96 96),Z952,Z952⟩,⟨Z2030,Z6572,Z2030,Z2030⟩,⟨(R u127 Z2840 127),(R Z7319 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4755,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1129,Z5988,Z1129,Z1129⟩,⟨(R u108 Z2174 108),(R Z6779 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3024 63),(R Z7501 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5166,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1382,Z6168,Z1382,Z1382⟩,⟨Z2367,Z6882,Z2367,Z2367⟩,⟨Z3209,Z7615,Z3209,Z3209⟩⟩,⟨⟨Z716,(R (R Z5461 u32 32) u96 96),Z716,Z716⟩,⟨(R u36 Z1726 36),(R (R Z6394 u88 88) u118 118),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u49 Z2597 49),Z7081,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,Z7735,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3724,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z988,(R (R Z5793 u38 38) u102 102),Z988,Z988⟩,⟨(R (R Z2078 u100 100) u102 102),Z6640,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2885,Z7367,Z2885,Z2885⟩⟩,⟨⟨Z379,Z4837,Z379,Z379⟩,⟨Z1186,Z6032,Z1186,Z1186⟩,⟨(R u108 Z2219 108),(R Z6802 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3082,(R Z7519 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z5277 u38 38) u102 102),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1447,Z6268,Z1447,Z1447⟩,⟨Z2401,(R Z6948 u88 88),Z2401,Z2401⟩,⟨(R u63 Z3237 63),Z7645,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z5599 u32 32) u38 38) u96 96) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6442 u118 118),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u36 Z2664 36),Z7106,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3465,Z7779,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3550,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R (R Z5660 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6494,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u49 Z2705 49),Z7133,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z261,Z3816,Z261,Z261⟩,⟨Z1052,(R (R Z5815 u38 38) u102 102),Z1052,Z1052⟩,⟨(R Z2130 u97 97),Z6721,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2955 113),Z7428,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4876,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6092,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2312,Z6831,Z2312,Z2312⟩,⟨(R u108 Z3117 108),(R Z7551 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z671,(R (R Z5370 u32 32) u96 96),Z671,Z671⟩,⟨Z1497,Z6316,Z1497,Z1497⟩,⟨Z2504,Z6989,Z2504,Z2504⟩,⟨(R u63 Z3265 63),Z7677,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3620,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z924,(R (R Z5727 u32 32) u96 96),Z924,Z924⟩,⟨Z2009,Z6538,Z2009,Z2009⟩,⟨(R Z2776 u38 38),(R Z7170 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z297 u102 102),Z3864,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1084,Z5956,Z1084,Z1084⟩,⟨(R Z2157 u44 44),Z6764,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2997,Z7458,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z5143 u32 32) u96 96),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u26 (R Z1313 u18 18) 26),Z6130,(R u26 (R Z1313 u18 18) 26),(R u26 (R Z1313 u18 18) 26)⟩,⟨Z2345,(R Z6854 u118 118),Z2345,Z2345⟩,⟨(R u127 Z3166 127),Z7581,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z704,Z5439,Z704,Z704⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6366 u88 88),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2546 49),Z7035,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,Z7704,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z965 u81 81),(R (R Z5744 u32 32) u96 96),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2038,Z6590,Z2038,Z2038⟩,⟨(R u127 Z2849 127),Z7333,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z349,(R (R Z4775 u38 38) u102 102),Z349,Z349⟩,⟨Z1155,Z5996,Z1155,Z1155⟩,⟨(R u108 Z2178 108),Z6784,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3049 127),(R Z7505 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5197 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1392,Z6244,Z1392,Z1392⟩,⟨Z2381,Z6895,Z2381,Z2381⟩,⟨Z3216,Z7631,Z3216,Z3216⟩⟩,⟨⟨Z720,(R (R Z5474 u38 38) u102 102),Z720,Z720⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6402,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2621 113),(R Z7086 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3397,Z7740,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3756,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u82 Z998 82),(R (R Z5797 u38 38) u102 102),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6668 u118 118),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R (R Z2907 u88 88) u118 118),Z7387,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z390,(R (R Z4851 u32 32) u96 96),Z390,Z390⟩,⟨Z1194,(R Z6046 u88 88),Z1194,Z1194⟩,⟨Z2241,Z6808,Z2241,Z2241⟩,⟨(R Z3094 u44 44),(R Z7524 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z5284 u38 38) u102 102),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1468,Z6280,Z1468,Z1468⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6955 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7650 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5603 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1817 u97 97),Z6452,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2669,Z7111,Z2669,Z2669⟩,⟨Z3501,Z7793,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3570,Z35,Z35⟩,⟨(R u79 Z793 79),(R (R Z5676 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1917,Z6504,Z1917,Z1917⟩,⟨(R u49 Z2717 49),Z7138,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3828,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1059,Z5833,Z1059,Z1059⟩,⟨(R Z2135 u97 97),Z6732,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2965,Z7433,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5064 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1287 u81 81),Z6106,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2327,(R Z6837 u118 118),Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R Z7561 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z688,(R (R Z5385 u38 38) u102 102),Z688,Z688⟩,⟨(R u26 Z1506 26),Z6340,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6995,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u63 Z3270 63),(R Z7685 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3637,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z939 u17 17),(R (R Z5731 u32 32) u96 96),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2016,Z6548,Z2016,Z2016⟩,⟨Z2806,Z7296,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),Z3875,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1091,Z5972,Z1091,Z1091⟩,⟨(R u108 Z2165 108),Z6768,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3008,(R Z7488 u118 118),Z3008,Z3008⟩⟩,⟨⟨Z512,(R (R Z5147 u32 32) u96 96),Z512,Z512⟩,⟨Z1363,Z6144,Z1363,Z1363⟩,⟨Z2351,(R Z6867 u118 118),Z2351,Z2351⟩,⟨Z3189,Z7590,Z3189,Z3189⟩⟩,⟨⟨Z708,Z5450,Z708,Z708⟩,⟨Z1553,(R Z6374 u88 88),Z1553,Z1553⟩,⟨(R u113 Z2570 113),Z7058,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3327,Z7717,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3701,Z141,Z141⟩,⟨Z970,(R (R Z5748 u32 32) u96 96),Z970,Z970⟩,⟨(R u36 Z2048 36),Z6604,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2859,(R Z7341 u118 118),Z2859,Z2859⟩⟩,⟨⟨Z366,(R (R Z4802 u32 32) u96 96),Z366,Z366⟩,⟨Z1174,Z6016,Z1174,Z1174⟩,⟨Z2182,Z6792,Z2182,Z2182⟩,⟨(R u127 Z3057 127),(R (R Z7510 u88 88) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5236 u32 32) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u26 Z1398 26),Z6252,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2390,Z6921,Z2390,Z2390⟩,⟨(R Z3225 u118 118),Z7635,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z726 15),Z5495,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,Z6408,Z1765,Z1765⟩,⟨(R u113 Z2632 113),(R Z7091 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3430,Z7755,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3761,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1005,(R (R Z5801 u38 38) u102 102),Z1005,Z1005⟩,⟨Z2089,Z6698,Z2089,Z2089⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7399 u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4855 u32 32) u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1203 u32 32),Z6054,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2274 108),Z6817,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3099,(R (R Z7529 u88 88) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z622 15),Z5311,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1478,(R Z6288 u118 118),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6970,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),Z7657,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5607 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1824 36),Z6462,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2684,Z7117,Z2684,Z2684⟩,⟨Z3517,Z7831,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,Z7850,(R u1 Z5 1)⟩,⟨(R u79 Z755 79),Z5648,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1834 36),Z6478,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2695,Z7122,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z237 65),Z3767,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1016,(R (R Z5808 u38 38) u102 102),Z1016,Z1016⟩,⟨Z2110,Z6708,Z2110,Z2110⟩,⟨(R u49 Z2932 49),(R Z7408 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4869 u38 38) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1236 26),Z6064,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6822,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3108,(R (R Z7537 u88 88) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z648 79),Z5326,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1490,Z6298,Z1490,Z1490⟩,⟨Z2478,Z6975,Z2478,Z2478⟩,⟨(R u127 Z3258 127),Z7667,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R (R (R Z5720 u32 32) u38 38) u96 96) u102 102),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R Z1923 u97 97),Z6524,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2744 113),Z7155,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z284,Z3854,Z284,Z284⟩,⟨(R Z1072 u81 81),Z5872,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2144,Z6737,Z2144,Z2144⟩,⟨(R u26 Z2978 26),Z7443,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u26 Z465 26),Z5126,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1295 26),(R Z6116 u88 88),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2338,Z6844,Z2338,Z2338⟩,⟨(R u127 Z3152 127),(R (R Z7566 u88 88) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z693,Z5400,Z693,Z693⟩,⟨(R u26 Z1518 26),(R Z6352 u88 88),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2531 113),(R Z7007 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),Z7693,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3656,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z949,(R (R Z5736 u32 32) u96 96),Z949,Z949⟩,⟨Z2027,(R Z6564 u118 118),Z2027,Z2027⟩,⟨(R u63 Z2826 63),(R Z7313 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3884,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1110,Z5982,Z1110,Z1110⟩,⟨Z2171,Z6776,Z2171,Z2171⟩,⟨(R Z3016 u90 90),(R Z7497 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z5161 u38 38) u102 102),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1370,(R Z6162 u118 118),Z1370,Z1370⟩,⟨Z2360,Z6878,Z2360,Z2360⟩,⟨Z3197,Z7602,Z3197,Z3197⟩⟩,⟨⟨Z713,(R (R Z5458 u32 32) u96 96),Z713,Z713⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6389 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z7071,Z2594,Z2594⟩,⟨Z3373,Z7731,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3719,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z979,(R (R Z5789 u38 38) u102 102),Z979,Z979⟩,⟨Z2066,(R Z6624 u118 118),Z2066,Z2066⟩,⟨Z2880,Z7356,Z2880,Z2880⟩⟩,⟨⟨Z376,(R (R Z4827 u32 32) u96 96),Z376,Z376⟩,⟨Z1181,Z6026,Z1181,Z1181⟩,⟨(R Z2214 u44 44),(R Z6797 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3071,(R Z7515 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z5265 u32 32) u96 96),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u76 Z1430 76),Z6262,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2398 u102 102),(R Z6944 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3232 63),(R Z7641 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z735 15),Z5505,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,Z6436,Z1808,Z1808⟩,⟨Z2645,Z7097,Z2645,Z2645⟩,⟨Z3458,(R Z7766 u118 118),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3545,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R (R Z5657 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,(R Z6488 u118 118),Z1871,Z1871⟩,⟨(R Z2699 u100 100),Z7128,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z247,Z3794,Z247,Z247⟩,⟨(R Z1046 u17 17),(R (R Z5812 u38 38) u102 102),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2122,(R Z6717 u88 88),Z2122,Z2122⟩,⟨(R u113 Z2947 113),Z7423,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4873 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1274,Z6080,Z1274,Z1274⟩,⟨Z2300,Z6828,Z2300,Z2300⟩,⟨(R u108 Z3113 108),(R Z7548 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z659 79),Z5356,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1494,Z6308,Z1494,Z1494⟩,⟨(R u108 Z2493 108),Z6982,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3262 127),Z7672,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3595,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R (R (R Z5724 u32 32) u38 38) u96 96) u102 102),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z2004,Z6532,Z2004,Z2004⟩,⟨Z2768,Z7162,Z2768,Z2768⟩⟩,⟨⟨Z294,Z3861,Z294,Z294⟩,⟨Z1078,Z5914,Z1078,Z1078⟩,⟨Z2154,Z6745,Z2154,Z2154⟩,⟨Z2986,(R Z7451 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z5140 u32 32) u96 96),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u26 Z1304 26),Z6124,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2342,Z6849,Z2342,Z2342⟩,⟨(R u127 Z3163 127),Z7577,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z697,Z5431,Z697,Z697⟩,⟨Z1536,(R Z6360 u88 88),Z1536,Z1536⟩,⟨(R u49 Z2542 49),Z7026,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,Z7698,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z960,(R (R Z5741 u32 32) u96 96),Z960,Z960⟩,⟨(R u36 Z2035 36),Z6576,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2841 127),Z7329,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4757 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1130,Z5990,Z1130,Z1130⟩,⟨(R u108 Z2175 108),Z6781,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3025 63),(R Z7502 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5173,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1388,Z6234,Z1388,Z1388⟩,⟨Z2377,(R Z6883 u118 118),Z2377,Z2377⟩,⟨Z3210,Z7617,Z3210,Z3210⟩⟩,⟨⟨Z717,(R (R Z5462 u32 32) u96 96),Z717,Z717⟩,⟨(R u36 Z1727 36),(R (R Z6396 u88 88) u118 118),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u49 Z2598 49),(R Z7083 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,Z7737,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3733,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z989,(R (R Z5794 u38 38) u102 102),Z989,Z989⟩,⟨(R (R Z2079 u100 100) u102 102),Z6644,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2891,Z7374,Z2891,Z2891⟩⟩,⟨⟨Z380,(R (R Z4838 u32 32) u96 96),Z380,Z380⟩,⟨Z1188,Z6038,Z1188,Z1188⟩,⟨(R u108 Z2223 108),(R Z6803 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3086,(R (R Z7520 u88 88) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z5278 u38 38) u102 102),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1452,Z6270,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6949 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),Z7646,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5600 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6444 u118 118),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2665,Z7107,Z2665,Z2665⟩,⟨Z3467,(R Z7780 u118 118),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),(R (R Z5661 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1911,Z6496,Z1911,Z1911⟩,⟨(R u49 Z2706 49),Z7134,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z268,Z3817,Z268,Z268⟩,⟨Z1053,(R (R Z5816 u38 38) u102 102),Z1053,Z1053⟩,⟨(R Z2131 u97 97),Z6722,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u113 Z2956 113),Z7430,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4882,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6096 u118 118),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2318,Z6832,Z2318,Z2318⟩,⟨Z3119,(R Z7553 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z679,(R (R Z5371 u32 32) u96 96),Z679,Z679⟩,⟨Z1499,Z6320,Z1499,Z1499⟩,⟨(R u49 Z2510 49),(R Z6990 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),Z7682,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,(R (R Z5728 u32 32) u96 96),Z934,Z934⟩,⟨Z2010,Z6540,Z2010,Z2010⟩,⟨(R Z2777 u38 38),Z7171,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z298 u102 102),Z3866,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1085,Z5960,Z1085,Z1085⟩,⟨(R Z2159 u44 44),(R Z6765 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3002,(R Z7472 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z5144 u32 32) u96 96),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1341,Z6132,Z1341,Z1341⟩,⟨Z2347,Z6855,Z2347,Z2347⟩,⟨Z3175,(R Z7586 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z705,Z5440,Z705,Z705⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6368 u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2547 49),(R Z7036 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,Z7709,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3684,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z966 u81 81),(R (R Z5745 u32 32) u96 96),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2039,Z6592,Z2039,Z2039⟩,⟨(R u127 Z2850 127),Z7336,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z353,Z4781,Z353,Z353⟩,⟨Z1167,Z6000,Z1167,Z1167⟩,⟨Z2179,Z6786,Z2179,Z2179⟩,⟨(R u127 Z3050 127),(R Z7506 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z556 79),Z5210,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1393,Z6246,Z1393,Z1393⟩,⟨Z2384,Z6900,Z2384,Z2384⟩,⟨Z3219,(R Z7632 u118 118),Z3219,Z3219⟩⟩,⟨⟨Z721,(R (R Z5480 u38 38) u102 102),Z721,Z721⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6404,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2622 113),(R Z7087 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3412,Z7751,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3758,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u82 Z999 82),(R (R Z5798 u38 38) u102 102),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2083,Z6672,Z2083,Z2083⟩,⟨(R (R Z2908 u88 88) u118 118),Z7392,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z392,(R (R Z4852 u32 32) u96 96),Z392,Z392⟩,⟨Z1195,(R Z6048 u88 88),Z1195,Z1195⟩,⟨(R u108 Z2269 108),Z6809,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3095 u44 44),(R Z7525 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z618,Z5296,Z618,Z618⟩,⟨Z1469,Z6282,Z1469,Z1469⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6956 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),Z7651,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5604 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1819 36),Z6454,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2678,Z7112,Z2678,Z2678⟩,⟨Z3505,(R Z7794 u118 118),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3572,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z902 82),(R (R Z5678 u38 38) u102 102),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6512,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u49 Z2719 49),Z7142,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3829,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1063,Z5840,Z1063,Z1063⟩,⟨Z2136,Z6733,Z2136,Z2136⟩,⟨Z2968,Z7434,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5077 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1289 26),Z6108,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2328,Z6838,Z2328,Z2328⟩,⟨(R u63 Z3128 63),(R (R Z7562 u88 88) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z689,(R (R Z5386 u38 38) u102 102),Z689,Z689⟩,⟨(R u26 Z1507 26),(R Z6344 u118 118),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2525 113),Z6998,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),Z7686,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨(R Z940 u17 17),(R (R Z5732 u32 32) u96 96),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2019,Z6556,Z2019,Z2019⟩,⟨(R u63 Z2811 63),Z7304,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3880,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1092,(R Z5974 u88 88),Z1092,Z1092⟩,⟨(R u108 Z2166 108),Z6769,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3012,(R Z7489 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5157 u38 38) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1364,Z6148,Z1364,Z1364⟩,⟨Z2352,Z6868,Z2352,Z2352⟩,⟨Z3191,Z7594,Z3191,Z3191⟩⟩,⟨⟨Z709,Z5451,Z709,Z709⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6376 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7062,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3328,Z7722,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3703,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z975,(R (R Z5749 u32 32) u96 96),Z975,Z975⟩,⟨(R u36 Z2049 36),Z6608,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2871,Z7342,Z2871,Z2871⟩⟩,⟨⟨Z369,Z4807,Z369,Z369⟩,⟨(R Z1176 u88 88),Z6018,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2187,(R Z6793 u88 88),Z2187,Z2187⟩,⟨(R u127 Z3061 127),(R Z7511 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z5247 u32 32) u96 96),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1403,Z6254,Z1403,Z1403⟩,⟨Z2393,Z6929,Z2393,Z2393⟩,⟨Z3226,Z7636,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z727 15),Z5500,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1770 36),Z6410,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2633 113),(R Z7092 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,Z7756,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3762,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1006,(R (R Z5802 u38 38) u102 102),Z1006,Z1006⟩,⟨Z2095,Z6700,Z2095,Z2095⟩,⟨Z2912,(R Z7400 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z401,(R (R Z4856 u32 32) u96 96),Z401,Z401⟩,⟨(R Z1204 u32 32),Z6056,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6818,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u108 Z3100 108),(R Z7530 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z634 15),Z5312,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1479,Z6290,Z1479,Z1479⟩,⟨Z2454,Z6971,Z2454,Z2454⟩,⟨(R u127 Z3254 127),(R Z7658 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5618 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1825 36),Z6464,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2686,Z7118,Z2686,Z2686⟩,⟨Z3519,(R Z7832 u118 118),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3538,(R Z7852 u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z757 79),(R (R (R (R Z5654 u32 32) u38 38) u96 96) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1837 36),Z6480,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2696 u100 100),Z7125,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3769,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1021 u88 88),(R (R Z5809 u38 38) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2116,(R Z6710 u118 118),Z2116,Z2116⟩,⟨(R u113 Z2940 113),(R (R Z7409 u88 88) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z406,(R (R Z4870 u38 38) u102 102),Z406,Z406⟩,⟨(R u26 Z1238 26),Z6068,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6825,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u108 Z3109 108),(R Z7538 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5341 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1491,Z6302,Z1491,Z1491⟩,⟨(R Z2479 u44 44),Z6979,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3259 127),Z7669,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R (R (R Z5721 u32 32) u38 38) u96 96) u102 102),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z1977,(R Z6526 u118 118),Z1977,Z1977⟩,⟨(R u113 Z2745 113),(R Z7156 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z285,Z3858,Z285,Z285⟩,⟨(R Z1074 u81 81),Z5878,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2145,Z6738,Z2145,Z2145⟩,⟨(R u26 Z2980 26),Z7444,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z5127 u32 32) u96 96),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u26 Z1298 26),Z6118,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2339,Z6845,Z2339,Z2339⟩,⟨(R u127 Z3153 127),Z7567,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z694,Z5401,Z694,Z694⟩,⟨(R u26 Z1519 26),(R Z6354 u88 88),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2534 113),Z7015,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3296 127),Z7694,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z950,(R (R Z5737 u32 32) u96 96),Z950,Z950⟩,⟨Z2028,Z6566,Z2028,Z2028⟩,⟨(R u127 Z2834 127),(R Z7314 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3885,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u82 Z1119 82),Z5984,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2172,(R Z6777 u118 118),Z2172,Z2172⟩,⟨(R Z3017 u90 90),(R Z7498 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5162 u38 38) u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1371,(R Z6164 u118 118),Z1371,Z1371⟩,⟨Z2361,Z6880,Z2361,Z2361⟩,⟨Z3200,Z7604,Z3200,Z3200⟩⟩,⟨⟨Z714,(R (R Z5459 u32 32) u96 96),Z714,Z714⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6390 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2595 49),Z7072,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3375,(R Z7732 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z179,Z3721,Z179,Z179⟩,⟨Z980,(R (R Z5791 u38 38) u102 102),Z980,Z980⟩,⟨Z2076,Z6628,Z2076,Z2076⟩,⟨Z2882,Z7359,Z2882,Z2882⟩⟩,⟨⟨Z377,(R (R Z4829 u38 38) u102 102),Z377,Z377⟩,⟨Z1183,Z6028,Z1183,Z1183⟩,⟨(R u108 Z2217 108),(R Z6799 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3073,(R Z7516 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z5266 u32 32) u96 96),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u76 Z1440 76),Z6264,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2399 u102 102),Z6945,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3233 63),Z7642,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z737 15),Z5507,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1809,Z6438,Z1809,Z1809⟩,⟨Z2647,Z7100,Z2647,Z2647⟩,⟨Z3460,Z7767,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),(R (R Z5658 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1885,Z6490,Z1885,Z1885⟩,⟨Z2700,Z7130,Z2700,Z2700⟩⟩,⟨⟨Z249,Z3810,Z249,Z249⟩,⟨(R Z1048 u17 17),(R (R Z5813 u38 38) u102 102),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2125,Z6719,Z2125,Z2125⟩,⟨(R u113 Z2952 113),Z7424,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4874 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1277,Z6088,Z1277,Z1277⟩,⟨Z2301,Z6829,Z2301,Z2301⟩,⟨(R u108 Z3114 108),(R Z7549 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z5364 u32 32) u38 38) u96 96) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1495,Z6310,Z1495,Z1495⟩,⟨(R u108 Z2497 108),Z6983,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3263 127),Z7674,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,(R (R Z5725 u32 32) u96 96),Z917,Z917⟩,⟨Z2006,Z6534,Z2006,Z2006⟩,⟨(R Z2774 u38 38),Z7167,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z295 u102 102),Z3862,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1079,Z5938,Z1079,Z1079⟩,⟨Z2155,(R Z6746 u118 118),Z2155,Z2155⟩,⟨Z2992,Z7452,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z5141 u32 32) u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u26 Z1307 26),Z6126,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2343,Z6852,Z2343,Z2343⟩,⟨(R u127 Z3164 127),Z7578,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z702,(R (R Z5432 u32 32) u96 96),Z702,Z702⟩,⟨Z1546,(R Z6362 u88 88),Z1546,Z1546⟩,⟨(R u49 Z2543 49),Z7033,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3319,Z7702,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z961,(R (R Z5742 u32 32) u96 96),Z961,Z961⟩,⟨(R u36 Z2036 36),Z6580,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2846 127),Z7331,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4769,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1142,Z5992,Z1142,Z1142⟩,⟨(R u108 Z2176 108),Z6782,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3037 63),(R Z7503 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z550 79),Z5183,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1389,(R Z6238 u88 88),Z1389,Z1389⟩,⟨Z2378,(R Z6887 u88 88),Z2378,Z2378⟩,⟨Z3213,Z7627,Z3213,Z3213⟩⟩,⟨⟨Z718,(R (R Z5463 u32 32) u96 96),Z718,Z718⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6398 u88 88),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u49 Z2609 49),(R Z7084 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3393,Z7738,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z194,Z3735,Z194,Z194⟩,⟨Z990,(R (R Z5795 u38 38) u102 102),Z990,Z990⟩,⟨(R Z2080 u102 102),Z6660,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2902,Z7380,Z2902,Z2902⟩⟩,⟨⟨Z383,(R (R Z4840 u38 38) u102 102),Z383,Z383⟩,⟨Z1189,Z6040,Z1189,Z1189⟩,⟨(R u108 Z2224 108),(R (R Z6804 u88 88) u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3092 u44 44),(R Z7521 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z5281 u38 38) u102 102),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1465,Z6272,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6950 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),Z7648,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5601 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6448,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u36 Z2666 36),Z7108,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3498,Z7781,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z5662 u32 32) u96 96),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1912,Z6498,Z1912,Z1912⟩,⟨(R u49 Z2707 49),(R Z7135 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3823,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1057,Z5820,Z1057,Z1057⟩,⟨(R Z2133 u97 97),Z6728,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2958 113),Z7431,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4886,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6098,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2319,Z6835,Z2319,Z2319⟩,⟨Z3124,(R Z7554 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z685,(R (R Z5372 u32 32) u96 96),Z685,Z685⟩,⟨Z1500,Z6336,Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z6991,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3267 63),(R Z7683 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3633,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z935,(R (R Z5729 u32 32) u96 96),Z935,Z935⟩,⟨Z2013,Z6544,Z2013,Z2013⟩,⟨(R Z2778 u38 38),(R Z7172 u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z299 u102 102),Z3868,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1086,Z5966,Z1086,Z1086⟩,⟨(R u108 Z2163 108),Z6766,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3003,(R Z7486 u118 118),Z3003,Z3003⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z5145 u32 32) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1343,Z6136,Z1343,Z1343⟩,⟨Z2348,Z6862,Z2348,Z2348⟩,⟨Z3177,Z7587,Z3177,Z3177⟩⟩,⟨⟨Z706,(R (R Z5443 u32 32) u96 96),Z706,Z706⟩,⟨(R Z1550 u96 96),(R Z6370 u88 88),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2549 49),(R Z7054 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,Z7715,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z967 u81 81),(R (R Z5746 u32 32) u96 96),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2040,(R Z6596 u118 118),Z2040,Z2040⟩,⟨(R u127 Z2852 127),Z7339,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z354,(R (R Z4788 u32 32) u96 96),Z354,Z354⟩,⟨Z1168,Z6004,Z1168,Z1168⟩,⟨Z2180,Z6790,Z2180,Z2180⟩,⟨(R u127 Z3051 127),(R Z7508 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5211 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1394,Z6248,Z1394,Z1394⟩,⟨Z2386,(R Z6918 u88 88),Z2386,Z2386⟩,⟨Z3222,Z7633,Z3222,Z3222⟩⟩,⟨⟨Z722,Z5484,Z722,Z722⟩,⟨(R (R Z1762 u97 97) u100 100),Z6406,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2623 113),(R Z7088 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,(R Z7752 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3759,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u82 Z1000 82),(R (R Z5799 u38 38) u102 102),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2084,Z6692,Z2084,Z2084⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7395 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z394,(R (R Z4853 u32 32) u96 96),Z394,Z394⟩,⟨Z1198,Z6050,Z1198,Z1198⟩,⟨(R u108 Z2271 108),Z6815,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3096 u44 44),(R Z7527 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z619 15),Z5297,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1470,Z6284,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6957 u88 88) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),Z7653,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5605 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1821 36),Z6456,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2680,Z7114,Z2680,Z2680⟩,⟨Z3506,Z7795,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3574,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z903 82),(R (R (R (R Z5717 u32 32) u38 38) u96 96) u102 102),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6518,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u113 Z2738 113),Z7144,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z275,Z3830,Z275,Z275⟩,⟨Z1064,Z5858,Z1064,Z1064⟩,⟨Z2141,(R Z6734 u88 88),Z2141,Z2141⟩,⟨(R u26 Z2969 26),Z7437,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5079 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1291 26),Z6110,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2329,Z6839,Z2329,Z2329⟩,⟨(R u63 Z3139 63),(R Z7563 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z690,(R (R Z5387 u38 38) u102 102),Z690,Z690⟩,⟨Z1509,Z6346,Z1509,Z1509⟩,⟨(R u113 Z2526 113),(R Z6999 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),(R Z7687 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z941 u17 17),(R (R Z5733 u32 32) u96 96),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2022,Z6558,Z2022,Z2022⟩,⟨(R u63 Z2814 63),(R Z7308 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3881,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1096,(R Z5976 u88 88),Z1096,Z1096⟩,⟨Z2168,Z6771,Z2168,Z2168⟩,⟨(R Z3013 u90 90),(R Z7490 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5158 u38 38) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1366,Z6156,Z1366,Z1366⟩,⟨Z2354,Z6870,Z2354,Z2354⟩,⟨Z3194,(R Z7595 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z710,(R (R (R (R Z5455 u32 32) u38 38) u96 96) u102 102),Z710,Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6380 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),Z7065,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,Z7727,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3710,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z976,(R (R Z5750 u32 32) u96 96),Z976,Z976⟩,⟨Z2050,Z6616,Z2050,Z2050⟩,⟨Z2872,Z7343,Z2872,Z2872⟩⟩,⟨⟨Z372,Z4808,Z372,Z372⟩,⟨(R Z1177 u88 88),Z6020,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,(R Z6794 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R Z7512 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R (R (R Z5259 u32 32) u38 38) u96 96) u102 102),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u26 Z1409 26),Z6256,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2395 u102 102),(R Z6932 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R Z3227 u118 118),Z7637,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z728 15),Z5502,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1772 36),Z6412,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2634 113),(R (R Z7093 u88 88) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,Z7758,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3763,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u82 Z1010 82),(R (R Z5803 u38 38) u102 102),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2096,(R Z6702 u118 118),Z2096,Z2096⟩,⟨(R u49 Z2920 49),(R Z7401 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4857 u32 32) u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1205,Z6058,Z1205,Z1205⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6819,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u108 Z3105 108),(R Z7532 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z645 79),Z5314,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1480,Z6292,Z1480,Z1480⟩,⟨(R Z2475 u44 44),Z6972,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3255 127),Z7659,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5621 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1828 36),Z6466,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2688,Z7119,Z2688,Z2688⟩,⟨Z3521,Z7837,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3540,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R (R Z5655 u32 32) u96 96),Z758,Z758⟩,⟨(R (R u36 Z1839 36) u44 44),Z6482,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R Z2697 u100 100),(R Z7126 u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1023,(R (R Z5810 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2119,(R Z6712 u118 118),Z2119,Z2119⟩,⟨(R u113 Z2943 113),(R Z7410 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4871 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1241 26),Z6072,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6826,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u108 Z3111 108),(R Z7539 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z657 79),Z5345,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1492,Z6304,Z1492,Z1492⟩,⟨(R u108 Z2491 108),(R Z6980 u118 118),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3260 127),Z7670,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 (R Z913 u81 81) 82),(R (R (R (R Z5722 u32 32) u38 38) u96 96) u102 102),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2001,(R Z6528 u118 118),Z2001,Z2001⟩,⟨(R Z2750 u118 118),Z7157,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z287,Z3859,Z287,Z287⟩,⟨(R Z1075 u81 81),Z5882,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2146,Z6739,Z2146,Z2146⟩,⟨(R u26 Z2981 26),Z7446,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u26 Z478 26),Z5137,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1300 26),Z6120,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2340,(R Z6846 u118 118),Z2340,Z2340⟩,⟨(R u127 Z3154 127),Z7568,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z695,Z5402,Z695,Z695⟩,⟨Z1534,(R Z6356 u88 88),Z1534,Z1534⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7019,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u127 Z3298 127),(R Z7695 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z951,(R (R Z5739 u32 32) u96 96),Z951,Z951⟩,⟨Z2029,Z6568,Z2029,Z2029⟩,⟨(R u127 Z2837 127),(R Z7317 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3886,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5986,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u108 Z2173 108),Z6778,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3018,(R Z7500 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5164 u38 38) u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1381,Z6166,Z1381,Z1381⟩,⟨Z2364,(R Z6881 u118 118),Z2364,Z2364⟩,⟨Z3203,Z7611,Z3203,Z3203⟩⟩,⟨⟨Z715,(R (R Z5460 u32 32) u96 96),Z715,Z715⟩,⟨Z1712,(R Z6391 u88 88),Z1712,Z1712⟩,⟨(R u49 Z2596 49),Z7079,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3378,Z7734,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3722,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z987,(R (R Z5792 u38 38) u102 102),Z987,Z987⟩,⟨(R (R Z2077 u100 100) u102 102),Z6632,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2884,Z7361,Z2884,Z2884⟩⟩,⟨⟨Z378,Z4834,Z378,Z378⟩,⟨Z1185,Z6030,Z1185,Z1185⟩,⟨(R u108 Z2218 108),(R Z6800 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3080,(R Z7518 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z5267 u32 32) u96 96),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6266,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2400 u102 102),(R Z6947 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3234 63),Z7643,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5587 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1810,Z6440,Z1810,Z1810⟩,⟨(R u36 Z2653 36),Z7104,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3463,(R Z7768 u118 118),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 (R u76 Z785 76) 79),(R (R Z5659 u32 32) u96 96),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6492,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u49 Z2701 49),Z7131,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z258,Z3813,Z258,Z258⟩,⟨Z1051,(R (R Z5814 u38 38) u102 102),Z1051,Z1051⟩,⟨Z2128,Z6720,Z2128,Z2128⟩,⟨(R u113 Z2953 113),Z7427,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4875 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1280,Z6090,Z1280,Z1280⟩,⟨Z2303,Z6830,Z2303,Z2303⟩,⟨(R u108 Z3116 108),(R (R Z7550 u88 88) u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z669,(R (R Z5366 u32 32) u96 96),Z669,Z669⟩,⟨Z1496,Z6312,Z1496,Z1496⟩,⟨(R u108 Z2498 108),Z6985,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3264,Z7675,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z922,(R (R Z5726 u32 32) u96 96),Z922,Z922⟩,⟨Z2007,Z6536,Z2007,Z2007⟩,⟨Z2775,Z7169,Z2775,Z2775⟩⟩,⟨⟨(R Z296 u102 102),Z3863,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1080,Z5954,Z1080,Z1080⟩,⟨Z2156,Z6747,Z2156,Z2156⟩,⟨Z2994,Z7454,Z2994,Z2994⟩⟩,⟨⟨Z492,(R (R Z5142 u32 32) u96 96),Z492,Z492⟩,⟨(R u26 (R Z1310 u18 18) 26),Z6128,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2344,Z6853,Z2344,Z2344⟩,⟨(R u127 Z3165 127),Z7579,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z703,Z5436,Z703,Z703⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6364 u88 88),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2544 49),(R Z7034 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,(R Z7703 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z964 u81 81),(R (R Z5743 u32 32) u96 96),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u36 Z2037 36),Z6588,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2847 127),Z7332,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4773 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1153,Z5994,Z1153,Z1153⟩,⟨(R u108 Z2177 108),Z6783,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3045 127),(R Z7504 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z551 79),Z5189,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1390,Z6242,Z1390,Z1390⟩,⟨Z2380,Z6891,Z2380,Z2380⟩,⟨Z3215,(R Z7630 u118 118),Z3215,Z3215⟩⟩,⟨⟨Z719,(R (R Z5473 u38 38) u102 102),Z719,Z719⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z6400 u88 88),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2610 49),(R Z7085 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R Z7739 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3739,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z996 u18 18),(R (R Z5796 u38 38) u102 102),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨(R Z2081 u100 100),Z6664,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2906 u118 118),Z7385,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z386,(R (R (R (R Z4850 u32 32) u38 38) u96 96) u102 102),Z386,Z386⟩,⟨Z1192,Z6044,Z1192,Z1192⟩,⟨Z2235,(R Z6805 u88 88),Z2235,Z2235⟩,⟨Z3093,(R Z7522 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z5282 u38 38) u102 102),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1466,Z6278,Z1466,Z1466⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6952 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),Z7649,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5602 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6450,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u36 Z2667 36),Z7109,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3500,Z7791,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3566,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 (R u76 Z791 76) 79),(R (R Z5673 u38 38) u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1913,Z6500,Z1913,Z1913⟩,⟨(R u49 Z2712 49),Z7136,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3826,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1058,Z5824,Z1058,Z1058⟩,⟨(R Z2134 u97 97),(R Z6729 u118 118),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2961,(R Z7432 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5062 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6100,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2326,Z6836,Z2326,Z2326⟩,⟨(R u63 Z3125 63),(R Z7556 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z687,(R (R Z5383 u38 38) u102 102),Z687,Z687⟩,⟨(R u26 Z1505 26),Z6338,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2518 49),Z6992,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),Z7684,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z938 u17 17),(R (R Z5730 u32 32) u96 96),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2015,Z6546,Z2015,Z2015⟩,⟨(R Z2779 u38 38),Z7295,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨Z1090,Z5968,Z1090,Z1090⟩,⟨(R u108 Z2164 108),Z6767,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3005,Z7487,Z3005,Z3005⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5146 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1356,Z6140,Z1356,Z1356⟩,⟨Z2349,Z6866,Z2349,Z2349⟩,⟨Z3183,Z7588,Z3183,Z3183⟩⟩,⟨⟨Z707,Z5449,Z707,Z707⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6372 u88 88),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2569 113),Z7057,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3326,(R Z7716 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z139,Z3697,Z139,Z139⟩,⟨(R Z969 u81 81),(R (R Z5747 u32 32) u96 96),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u36 Z2047 36),Z6600,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2855,Z7340,Z2855,Z2855⟩⟩,⟨⟨Z365,Z4796,Z365,Z365⟩,⟨Z1171,Z6008,Z1171,Z1171⟩,⟨Z2181,(R Z6791 u118 118),Z2181,Z2181⟩,⟨(R u127 Z3056 127),(R Z7509 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z593 76),Z5219,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u26 Z1396 26),Z6250,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2387,Z6920,Z2387,Z2387⟩,⟨(R Z3224 u118 118),Z7634,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z723,Z5486,Z723,Z723⟩,⟨(R (R Z1763 u97 97) u102 102),Z6407,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2624 113),(R Z7089 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3420,Z7753,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3760,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1004,(R (R Z5800 u38 38) u102 102),Z1004,Z1004⟩,⟨Z2086,(R Z6696 u118 118),Z2086,Z2086⟩,⟨(R Z2910 u88 88),Z7396,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z397,(R (R Z4854 u32 32) u96 96),Z397,Z397⟩,⟨Z1201,Z6052,Z1201,Z1201⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6816 u118 118),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R Z3097 u44 44),(R Z7528 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),Z5310,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1471,(R Z6286 u118 118),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6958 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),Z7656,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5606 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1822 36),Z6460,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2682,Z7115,Z2682,Z2682⟩,⟨Z3515,Z7816,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z906 82),(R (R (R (R Z5718 u32 32) u38 38) u96 96) u102 102),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6520,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u113 Z2739 113),Z7149,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z276,Z3831,Z276,Z276⟩,⟨(R Z1070 u81 81),Z5865,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2142,Z6735,Z2142,Z2142⟩,⟨(R u26 Z2972 26),Z7441,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z455,(R (R Z5091 u32 32) u96 96),Z455,Z455⟩,⟨(R u26 Z1292 26),Z6112,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2330,Z6841,Z2330,Z2330⟩,⟨(R u63 Z3140 63),(R (R Z7564 u88 88) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z691,(R (R Z5388 u38 38) u102 102),Z691,Z691⟩,⟨Z1510,Z6348,Z1510,Z1510⟩,⟨(R u113 Z2527 113),Z7000,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),Z7688,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3652,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z943 u17 17),(R (R Z5734 u32 32) u96 96),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z2024,Z6560,Z2024,Z2024⟩,⟨(R u63 Z2815 63),(R Z7309 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3882,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u82 Z1107 82),Z5978,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2169,Z6773,Z2169,Z2169⟩,⟨(R Z3014 u90 90),(R Z7491 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z5159 u38 38) u102 102),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1367,Z6158,Z1367,Z1367⟩,⟨Z2355,Z6871,Z2355,Z2355⟩,⟨Z3195,Z7596,Z3195,Z3195⟩⟩,⟨⟨Z711,(R (R Z5456 u32 32) u96 96),Z711,Z711⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6386 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7067,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3353,Z7729,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3716,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z977,(R (R Z5751 u32 32) u96 96),Z977,Z977⟩,⟨Z2064,Z6618,Z2064,Z2064⟩,⟨Z2875,Z7346,Z2875,Z2875⟩⟩,⟨⟨Z373,Z4810,Z373,Z373⟩,⟨(R Z1179 u88 88),(R Z6022 u118 118),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2210 u44 44),(R Z6795 u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3063 127),(R Z7513 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z5260 u32 32) u96 96),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u76 Z1428 76),Z6258,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2396 u102 102),Z6934,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R Z3228 u118 118),Z7639,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z731 15),Z5503,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1782,Z6416,Z1782,Z1782⟩,⟨(R u113 Z2635 113),(R Z7094 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3455,Z7763,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3764,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u82 Z1011 82),(R (R Z5804 u38 38) u102 102),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z2104 u33 33),(R Z6704 u118 118),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u49 Z2921 49),(R Z7404 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4858 u32 32) u96 96),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1208 u32 32),Z6060,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u108 Z2280 108),Z6820,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3106,(R Z7535 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z646 79),Z5315,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1481,(R Z6294 u88 88),Z1481,Z1481⟩,⟨(R Z2476 u44 44),Z6973,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3256 127),Z7660,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z753 79),Z5635,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1830 36),Z6468,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2691,Z7120,Z2691,Z2691⟩,⟨Z3524,Z7839,Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37982 ok37982)
