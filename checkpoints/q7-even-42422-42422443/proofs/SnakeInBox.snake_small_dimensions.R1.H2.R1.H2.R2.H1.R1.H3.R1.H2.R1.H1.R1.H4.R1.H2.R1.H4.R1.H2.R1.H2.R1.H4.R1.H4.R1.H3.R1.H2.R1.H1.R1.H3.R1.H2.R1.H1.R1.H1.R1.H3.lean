import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s19844 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6346436651858344083484) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 11409391658) (lf 125905692598437) (lf 125905692598437)) (lf 7583965257) (lf 3260675)) (node (node (lf 86321394720901) (lf 102266124582956) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926403964965) (lf 16375513196) (lf 59926403964965) (lf 59926403964965)) (lf 14430150809) (lf 3342673)) (node (node (lf 117108525670547) (lf 1015928) (lf 117108525670547) (lf 117108525670547)) (node (lf 101167352037526) (lf 1098968476816900132) (lf 101167352037526) (lf 101167352037526)) (lf 8929278100447367282850) (lf 13087408144)) (node (node (lf 85837127537679366701088780) (lf 81373255860236) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 47833655336967) (lf 990907372917112880) (lf 47833655336967) (lf 47833655336967)) (lf 62129856913457) (lf 117660831416406))) (node (node (node (lf 1597587) (lf 10469965852) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 11946262578) (lf 127005875364007) (lf 127005875364007)) (lf 102158438020456222141603906) (lf 3522841)) (node (node (lf 5301985295) (lf 100067235512366) (lf 5301985295) (lf 5301985295)) (node (lf 103365704237220) (lf 990868890009862156) (lf 103365704237220) (lf 103365704237220)) (lf 120960977551514) (lf 3473761)) (node (node (lf 5838659591) (lf 117655261151318) (lf 5838659591) (lf 5838659591)) (node (lf 94905178124558541550665754) (lf 9003001990056021557284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15369543845) (lf 981891932425502760)) (node (node (lf 6936696433977169445004) (lf 91269397528596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6107553867) (lf 7453367414664683094076) (lf 6107553867) (lf 6107553867)) (lf 16443662515) (lf 756683909751963664))) (node (node (node (lf 4765048839) (lf 783718698971414568) (lf 4765048839) (lf 4765048839)) (node (lf 57728186064937) (lf 111063828348996) (lf 57728186064937) (lf 57728186064937)) (lf 64327672045651) (lf 3162411)) (node (node (lf 114908697059469) (lf 12482838586) (lf 114908697059469) (lf 114908697059469)) (node (lf 26941189365777) (lf 9002947933666353479692) (lf 26941189365777) (lf 26941189365777)) (lf 8389369941) (lf 3457393)) (node (node (lf 1261038684137005076) (lf 14764728412) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 12685107357) (lf 8560226092389193351210) (lf 12685107357) (lf 12685107357)) (lf 66527500738633) (lf 13087653934)) (node (node (lf 1319063) (lf 93469494558756) (lf 1319063) (lf 1319063)) (node (lf 7315529797) (lf 8560226106682844512324) (lf 7315529797) (lf 7315529797)) (lf 8121147507) (lf 79172353982480))) (node (node (node (lf 13624270987) (lf 954855485617012776) (lf 13624270987) (lf 13624270987)) (node (lf 129204361732267) (lf 127556905664586) (lf 129204361732267) (lf 129204361732267)) (lf 16443482325) (lf 3506491)) (node (node (lf 12013723795) (lf 13825409102) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376620322978) (lf 7748569341049868779540) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 942181) (lf 3375485)) (node (node (lf 12550643867) (lf 891816086688284732) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 909834881834975280) (lf 1728707) (lf 1728707)) (lf 15772237994) (lf 983075)) (node (node (lf 10805780625) (lf 103365233573926) (lf 10805780625) (lf 10805780625)) (node (lf 114912858267791) (lf 9003056054142271029322) (lf 114912858267791) (lf 114912858267791)) (lf 8255135803) (lf 774702706844860440)))) (node (node (node (node (lf 1106053) (lf 756690505747988508) (lf 1106053) (lf 1106053)) (node (lf 1026913085091496068) (lf 13153894448) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 7583965201) (lf 3457287)) (node (node (lf 6346382602072256233604) (lf 117659287601196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 738667307924226060) (lf 26941055082509) (lf 26941055082509)) (lf 1753240) (lf 3293523)) (node (node (lf 117108525670533) (lf 116555749425224) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279136281) (lf 8560172045895129923620) (lf 66524279136281) (lf 66524279136281)) (lf 7047258181) (lf 756694358065217564)) (node (node (lf 103914386186389) (lf 101164465455116) (lf 103914386186389) (lf 103914386186389)) (node (lf 118211393151111) (lf 120953527566384) (lf 118211393151111) (lf 118211393151111)) (lf 62129454063665) (lf 13087244384))) (node (node (node (lf 2483134469) (lf 85769423945756) (lf 2483134469) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 115461069619256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 102158438020456222074355730) (lf 3522845)) (node (node (lf 13892722831) (lf 11677859886) (lf 13892722831) (lf 13892722831)) (node (lf 1433647) (lf 7453367388276404027404) (lf 1433647) (lf 1433647)) (lf 68725987057755) (lf 3162467)) (node (node (lf 12282175639) (lf 8322482272) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648923) (lf 9002920926362240368678) (lf 103916399648923) (lf 103916399648923)) (lf 7047274535) (lf 107213658914856)) (node (node (lf 8117414155484147122316) (lf 101165002326036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1053955576127045770) (lf 909830486070214716) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 68727597867109) (lf 95667175669776))) (node (node (node (lf 11208417415) (lf 11274879016) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160357) (lf 127556503011396) (lf 128105521160357) (lf 128105521160357)) (lf 64327135158293) (lf 3359023)) (node (node (lf 936836693155233932) (lf 12483231802) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 62125695688721) (lf 7674584206371291693076) (lf 62125695688721) (lf 62125695688721)) (lf 121510666338460) (lf 3178869)) (node (node (lf 10805780629) (lf 990868890211549196) (lf 10805780629) (lf 10805780629)) (node (lf 516151) (lf 1044928579286925354) (lf 516151) (lf 516151)) (lf 66527500509225) (lf 12483584058)) (node (node (lf 1237135) (lf 103365099356196) (lf 1237135) (lf 1237135)) (node (lf 7315529741) (lf 9003002007648207601732) (lf 7315529741) (lf 7315529741)) (lf 7986798679) (lf 79172354179088))) (node (node (node (lf 1155085) (lf 927833888658145320) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 120960238452816) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 16443416725) (lf 3178821)) (node (node (lf 14161436819) (lf 14362083414) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 8560280123490093989908) (lf 1499191) (lf 1499191)) (lf 1892581) (lf 3506557)) (node (node (lf 12550627467) (lf 990899676537126980) (lf 12550627467) (lf 12550627467)) (node (lf 6778691653) (lf 1044942872669356080) (lf 6778691653) (lf 6778691653)) (lf 68727060930661) (lf 1335420)) (node (node (lf 319523) (lf 115459861659686) (lf 319523) (lf 319523)) (node (lf 113813011087502) (lf 945870278205522000) (lf 113813011087502) (lf 113813011087502)) (lf 68726792364093) (lf 102264782405656)))) (node (node (node (node (lf 1597573) (lf 95667980976156) (lf 1597573) (lf 1597573)) (node (lf 56628003266567) (lf 14093533232) (lf 56628003266567) (lf 56628003266567)) (lf 101553901350691461298454544) (lf 3178773)) (node (node (lf 774704907278172292) (lf 11543707692) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59926672416781) (lf 738667311950757900) (lf 59926672416781) (lf 59926672416781)) (lf 104576584825608357357961242) (lf 3424599)) (node (node (lf 954846693886673028) (lf 7516979272) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416639145) (lf 9002920925262728740900) (lf 12416639145) (lf 12416639145)) (lf 7852564549) (lf 11274616867)) (node (node (lf 88521223348365) (lf 111060070252556) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120453701) (lf 134148204101680) (lf 44535120453701) (lf 44535120453701)) (lf 13577312605488242360368) (lf 6346382602065745772560))) (node (node (node (lf 10000375941) (lf 7600833269868454576168) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174565) (lf 107764756545596) (lf 31338833174565) (lf 31338833174565)) (lf 120410953375891) (lf 3522847)) (node (node (lf 13892706439) (lf 102266795671606) (lf 13892706439) (lf 13892706439)) (node (lf 91277957943850287122169870) (lf 7674755338759085572108) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 6241869853) (lf 3211625)) (node (node (lf 12282159239) (lf 11006631972) (lf 12282159239) (lf 12282159239)) (node (lf 103366643826842) (lf 936842186350526506) (lf 103366643826842) (lf 103366643826842)) (lf 15638257831) (lf 11544059948)) (node (node (lf 270351) (lf 111060607123476) (lf 270351) (lf 270351)) (node (lf 5436432397) (lf 9002947960054632546364) (lf 5436432397) (lf 5436432397)) (lf 13724918087124272316500) (lf 9664266256))) (node (node (node (lf 2885787659) (lf 119858042454056) (lf 2885787659) (lf 2885787659)) (node (lf 127555698237606) (lf 114362497499206) (lf 127555698237606) (lf 127555698237606)) (lf 64327135043605) (lf 3326259)) (node (node (lf 3422724115) (lf 14362001480) (lf 3422724115) (lf 3422724115)) (node (lf 62125695639569) (lf 945837291111579668) (lf 62125695639569) (lf 62125695639569)) (lf 778331) (lf 3252619)) (node (node (lf 1269787) (lf 990873288258060308) (lf 1269787) (lf 1269787)) (node (lf 12617973920) (lf 882806686598234160) (lf 12617973920) (lf 12617973920)) (lf 128108541542568) (lf 13826023502)) (node (node (lf 2214830097) (lf 114360215797796) (lf 2214830097) (lf 2214830097)) (node (lf 7315628045) (lf 8560235114981610897478) (lf 7315628045) (lf 7315628045)) (lf 1693419988264583272) (lf 8043483061248158040088))) (node (node (node (lf 15944059559941) (lf 981877084186689576) (lf 15944059559941) (lf 15944059559941)) (node (lf 8633913991695749628042) (lf 120960372670546) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1761367) (lf 3162439)) (node (node (lf 46731190542357) (lf 14630649946) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730988573316399126) (lf 7674611236765148987428) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1876131) (lf 3408255)) (node (node (lf 1286173) (lf 108858899685446) (lf 1286173) (lf 1286173)) (node (lf 125358554259650) (lf 990902974870536240) (lf 125358554259650) (lf 125358554259650)) (lf 8389500973) (lf 963877535123947578)) (node (node (lf 1368227) (lf 134151559610406) (lf 1368227) (lf 1368227)) (node (lf 7583965263) (lf 9003056057440805912656) (lf 7583965263) (lf 7583965263)) (lf 14020088509751603462204) (lf 119856968712216)))) (node (node (node (node (lf 1597575) (lf 116558702215196) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 16375513136) (lf 127005338443943) (lf 127005338443943)) (lf 1712272) (lf 3326229)) (node (node (lf 1140973575) (lf 94565516771372) (lf 1140973575) (lf 1140973575)) (node (lf 103915460059301) (lf 828739301008605196) (lf 103915460059301) (lf 103915460059301)) (lf 120410684874907) (lf 3318163)) (node (node (lf 1677910035) (lf 981901273442500692) (lf 1677910035) (lf 1677910035)) (node (lf 101717040758936) (lf 936838889694953508) (lf 101717040758936) (lf 101717040758936)) (lf 15638241477) (lf 837761900606865448)) (node (node (lf 103914386137229) (lf 127552744914956) (lf 103914386137229) (lf 103914386137229)) (node (lf 12101532530700077023300) (lf 945857084065988664) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 7852679219) (lf 92368640737296))) (node (node (node (lf 13221666949) (lf 774711502401011752) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999399) (lf 120958896275516) (lf 57728185999399) (lf 57728185999399)) (lf 8929206032956583854226) (lf 3260709)) (node (node (lf 44533509398541) (lf 12214599734) (lf 44533509398541) (lf 44533509398541)) (node (lf 11745444006) (lf 9002920912068589207564) (lf 11745444006) (lf 11745444006)) (lf 53332555767837) (lf 3285391)) (node (node (lf 1253401) (lf 13556768842) (lf 1253401) (lf 1253401)) (node (lf 68723570860077) (lf 828755797172748330) (lf 68723570860077) (lf 68723570860077)) (lf 66528037642343) (lf 107213927448620)) (node (node (lf 188431) (lf 127553281785876) (lf 188431) (lf 188431)) (node (lf 7315628107) (lf 7674755369545411149892) (lf 7315628107) (lf 7315628107)) (lf 16443654372) (lf 9664462864))) (node (node (node (lf 10403029131) (lf 11275305000) (lf 10403029131) (lf 10403029131)) (node (lf 90068884478223274941366282) (lf 134153707094086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16443416787) (lf 3178809)) (node (node (lf 10134659219) (lf 983112) (lf 10134659219) (lf 10134659219)) (node (lf 11289920815357025861650) (lf 828743702544842772) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 12986944728738600452128) (lf 3506553)) (node (node (lf 6107127819) (lf 990882084351082532) (lf 6107127819) (lf 6107127819)) (node (lf 680003) (lf 936852081955274800) (lf 680003) (lf 680003)) (lf 7315742795) (lf 14631329882)) (node (node (lf 6509830161) (lf 134151425392676) (lf 6509830161) (lf 6509830161)) (node (lf 100949364644900102929465358) (lf 936859780415881290) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389615731) (lf 92369177608216))) (node (node (node (lf 80999653353768227677749252) (lf 92367299149864) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 14764834908) (lf 26941055131661) (lf 26941055131661)) (lf 14430134471) (lf 3457353)) (node (node (lf 10182981046450943836164) (lf 983136) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 100617327796375) (lf 846766893926055972) (lf 100617327796375) (lf 100617327796375)) (lf 1892515) (lf 3539327)) (node (node (lf 33537050976269) (lf 1044950569250971730) (lf 33537050976269) (lf 33537050976269)) (node (lf 1026937276495052932) (lf 945870276460675120) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7584210991) (lf 119859854393416)) (node (node (lf 88255274378863047984037892) (lf 107763548586026) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62128917192783) (lf 1044956067077619804) (lf 62128917192783) (lf 62128917192783)) (lf 14093861976347205419070) (lf 10201563160))))) (node (node (node (node (node (lf 90119) (lf 92369446043676) (lf 90119) (lf 90119)) (node (lf 774711505958748292) (lf 11945787440) (lf 774711505958748292) (lf 774711505958748292)) (lf 5436416017) (lf 3285391)) (node (node (lf 95117487743109) (lf 11543314476) (lf 95117487743109) (lf 95117487743109)) (node (lf 59927477723179) (lf 7453151215494289850380) (lf 59927477723179) (lf 59927477723179)) (lf 1753300) (lf 3162451)) (node (node (lf 86321931657349) (lf 963870383332311094) (lf 86321931657349) (lf 86321931657349)) (node (lf 100617260679318) (lf 828752498637864996) (lf 100617260679318) (lf 100617260679318)) (lf 1876069) (lf 878296495538143256)) (node (node (lf 85837127663781805736280084) (lf 90169349013516) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 56630687883271) (lf 1044950569250865200) (lf 56630687883271) (lf 56630687883271)) (lf 62129722695761) (lf 119859854573658))) (node (node (node (lf 7158066364012550996100) (lf 10469998620) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 107764488110136) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 102157552558725185994768402) (lf 3375389)) (node (node (lf 9731956875) (lf 102266258800686) (lf 9731956875) (lf 9731956875)) (node (lf 95119165653132) (lf 76973062094860) (lf 95119165653132) (lf 95119165653132)) (lf 120410617757850) (lf 3490145)) (node (node (lf 5838921751) (lf 119854284406874) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 1044925280752042020) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1099005867796758692) (lf 92369916264488)) (node (node (lf 8117288054694580748428) (lf 93468420816916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7181393995) (lf 8117450201319434911804) (lf 7181393995) (lf 7181393995)) (lf 16309182643) (lf 756683910557270032))) (node (node (node (lf 9666409167489918418951) (lf 783718701655769128) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 101716168335525) (lf 114362363281476) (lf 101716168335525) (lf 101716168335525)) (lf 51132995624981) (lf 3260715)) (node (node (lf 114909770817677) (lf 116560715481146) (lf 114909770817677) (lf 114909770817677)) (node (lf 62125695688749) (lf 8117513225325939146764) (lf 62125695688749) (lf 62125695688749)) (lf 8389369885) (lf 3482023)) (node (node (lf 101715094462613) (lf 15570108511) (lf 101715094462613) (lf 101715094462613)) (node (lf 12684992669) (lf 936842188229836842) (lf 12684992669) (lf 12684992669)) (lf 66528037642313) (lf 12214255651)) (node (node (lf 1319055) (lf 11006246948) (lf 1319055) (lf 1319055)) (node (lf 5436383245) (lf 936856481880997956) (lf 5436383245) (lf 5436383245)) (lf 8121147495) (lf 927820694518611984))) (node (node (node (lf 11476885643) (lf 92365419773992) (lf 11476885643) (lf 11476885643)) (node (lf 102815948431499) (lf 13556875338) (lf 102815948431499) (lf 102815948431499)) (lf 14832803989) (lf 3522875)) (node (node (lf 14161207443) (lf 14227865684) (lf 14161207443) (lf 14161207443)) (node (lf 1089971177395601554) (lf 8117504222524730900500) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 942183) (lf 3391869)) (node (node (lf 14698127515) (lf 909830485197799484) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 936856480001851440) (lf 1613893) (lf 1613893)) (lf 7584194667) (lf 1335416)) (node (node (lf 1319065) (lf 107763280150566) (lf 1319065) (lf 1319065)) (node (lf 113813078204559) (lf 1098989367538319434) (lf 113813078204559) (lf 113813078204559)) (lf 68727329366109) (lf 774702707113295896)))) (node (node (node (node (lf 1138821) (lf 756690506821730332) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 13288128560) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 62128917192777) (lf 3293453)) (node (node (lf 702640716170477700) (lf 119858310889516) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59926672416805) (lf 6789140486433576091660) (lf 59926672416805) (lf 59926672416805)) (lf 1736856) (lf 3342675)) (node (node (lf 702645114753925252) (lf 116556286296136) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279021593) (lf 9002893903664964468772) (lf 66524279021593) (lf 66524279021593)) (lf 7047258149) (lf 10940022812)) (node (node (lf 103914386186381) (lf 103363488743436) (lf 103914386186381) (lf 103914386186381)) (node (lf 963883583311200390) (lf 1098999263142838320) (lf 963883583311200390) (lf 963883583311200390)) (lf 13577312605488510992464) (lf 13087244400))) (node (node (node (lf 2483200005) (lf 85769960816668) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 120958627840056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 120410953392339) (lf 3359007)) (node (node (lf 11745222795) (lf 11677925422) (lf 11745222795) (lf 11745222795)) (node (lf 26941189349415) (lf 7674728317161321299980) (lf 26941189349415) (lf 26941189349415)) (lf 53332555816989) (lf 3260771)) (node (node (lf 14429659287) (lf 9396019212) (lf 14429659287) (lf 14429659287)) (node (lf 103916399583387) (lf 9003001991155533185062) (lf 103916399583387) (lf 103916399583387)) (lf 7449927719) (lf 107213658980392)) (node (node (lf 8117414157133615890572) (lf 103364025614356) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1053962173196812426) (lf 7748569363040101335100) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 68727597867093) (lf 783705507516235792))) (node (node (node (lf 13355901063) (lf 113260972589096) (lf 13355901063) (lf 13355901063)) (node (lf 101166412513444) (lf 13154222148) (lf 101166412513444) (lf 101166412513444)) (lf 64327672045637) (lf 3506479)) (node (node (lf 114359947894926) (lf 12483264570) (lf 114359947894926) (lf 114359947894926)) (node (lf 26941055115281) (lf 846758097833033748) (lf 26941055115281) (lf 26941055115281)) (lf 14832844956) (lf 3277173)) (node (node (lf 12416393365) (lf 1044912086343999500) (lf 12416393365) (lf 12416393365)) (node (lf 516143) (lf 846774590507466800) (lf 516143) (lf 516143)) (lf 108807751488355205487820840) (lf 13087752250)) (node (node (lf 87971266216078) (lf 107763145932836) (lf 87971266216078) (lf 87971266216078)) (node (lf 7315628101) (lf 1044942872938086468) (lf 7315628101) (lf 7315628101)) (lf 7986667575) (lf 79173159485456))) (node (node (node (lf 15944059559947) (lf 927833889731887144) (lf 15944059559947) (lf 15944059559947)) (node (lf 8633913991695816810658) (lf 127557308317776) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 134705007206597) (lf 3260741)) (node (node (lf 7748434236364146507923) (lf 14362280022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 9003056024455457079316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1925349) (lf 3539325)) (node (node (lf 14698111115) (lf 107759388057668) (lf 14698111115) (lf 14698111115)) (node (lf 5704818693) (lf 107759387836464) (lf 5704818693) (lf 5704818693)) (lf 8389533805) (lf 1597564)) (node (node (lf 352291) (lf 120957419880486) (lf 352291) (lf 352291)) (node (lf 1712209) (lf 990906274479308880) (lf 1712209) (lf 1712209)) (lf 14020088513050675347548) (lf 10201137176)))) (node (node (node (node (lf 1138823) (lf 100066027552796) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 14764703792) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1712334) (lf 3195157)) (node (node (lf 774704907479523460) (lf 11543740460) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 33538124849165) (lf 9002749775282748817420) (lf 33538124849165) (lf 33538124849165)) (lf 104576584825608357357895706) (lf 3359067)) (node (node (lf 954848892909928580) (lf 8322285640) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416639129) (lf 7748569349845961801764) (lf 12416639129) (lf 12416639129)) (lf 7852564517) (lf 11275624488)) (node (node (lf 103914654638221) (lf 114358605185036) (lf 103914654638221) (lf 103914654638221)) (node (lf 57729259987013) (lf 8560136024794692288562) (lf 57729259987013) (lf 57729259987013)) (lf 13577312604388730732592) (lf 85771570872336))) (node (node (node (lf 11074117765) (lf 7822194198753371848744) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 108864268189756) (lf 57727112241189) (lf 57727112241189)) (lf 133605092909203) (lf 3178789)) (node (node (lf 13892968591) (lf 12214403126) (lf 13892968591) (lf 13892968591)) (node (lf 91277957943850287122137102) (lf 7748542315054057996300) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 68725718605853) (lf 3178861)) (node (node (lf 14429642887) (lf 11140849702) (lf 14429642887) (lf 14429642887)) (node (lf 103366643761306) (lf 990885382684278826) (lf 103366643761306) (lf 103366643761306)) (lf 15503777959) (lf 13087637548)) (node (node (lf 516129) (lf 114359142055956) (lf 516129) (lf 516129)) (node (lf 6241738821) (lf 8560235109484052758588) (lf 6241738821) (lf 6241738821)) (lf 13724936101522781798484) (lf 113259361976336))) (node (node (node (lf 5033271307) (lf 11275075624) (lf 5033271307) (lf 5033271307)) (node (lf 127555698237604) (lf 120959567364166) (lf 127555698237604) (lf 127555698237604)) (lf 12544308438262509879364) (lf 3359031)) (node (node (lf 5570207763) (lf 14630469704) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 990873288056373268) (lf 1466419) (lf 1466419)) (lf 778327) (lf 3375481)) (node (node (lf 1946378259) (lf 1044916484390510612) (lf 1946378259) (lf 1946378259)) (node (lf 1597507) (lf 990893079265738800) (lf 1597507) (lf 1597507)) (lf 15638249640) (lf 14227767363)) (node (node (lf 6509830173) (lf 120957285662756) (lf 6509830173) (lf 6509830173)) (node (lf 12249124504285802479684) (lf 9003002008747719229510) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 1693419988264583224) (lf 702645111196188696))) (node (node (node (lf 24740957921293) (lf 981877086065737768) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 14093746258) (lf 1417261) (lf 1417261)) (lf 47834326425623) (lf 3211591)) (node (node (lf 83418980732527781374738436) (lf 14630715482) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 8117333094534983532580) (lf 101717107957927) (lf 101717107957927)) (lf 1925351) (lf 3441023)) (node (node (lf 15944730714125) (lf 990902975072010314) (lf 15944730714125) (lf 15944730714125)) (node (lf 116561454579844) (lf 1044946171204288560) (lf 116561454579844) (lf 116561454579844)) (lf 110016824881924623630630956) (lf 107214866743354)) (node (node (lf 1400995) (lf 11408900138) (lf 1400995) (lf 1400995)) (node (lf 5436465169) (lf 1098992666073202768) (lf 5436465169) (lf 5436465169)) (lf 1007735) (lf 10201333784)))) (node (node (node (node (lf 1204363) (lf 119857237147676) (lf 1204363) (lf 1204363)) (node (lf 100616656707719) (lf 107764085456946) (lf 100616656707719) (lf 100616656707719)) (lf 1728595) (lf 3375385)) (node (node (lf 3154255887) (lf 94566053642284) (lf 3154255887) (lf 3154255887)) (node (lf 95119232770189) (lf 882782497342357516) (lf 95119232770189) (lf 95119232770189)) (lf 120960977617098) (lf 3375457)) (node (node (lf 1677910023) (lf 981901275321548884) (lf 1677910023) (lf 1677910023)) (node (lf 1531963) (lf 9002947946860493013028) (lf 1531963) (lf 1531963)) (lf 15638241445) (lf 878304193193394216)) (node (node (lf 121506572181645) (lf 9396125708) (lf 121506572181645) (lf 121506572181645)) (node (lf 1477237857751474246) (lf 8560280143281303289912) (lf 1477237857751474246) (lf 1477237857751474246)) (lf 8255332435) (lf 756683907067609104))) (node (node (node (lf 13221798021) (lf 774711502937882664) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061861) (lf 127555966140476) (lf 31339370061861) (lf 31339370061861)) (lf 8929206034056095482002) (lf 3309861)) (node (node (lf 10035389081661512728588) (lf 12214730806) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11745443982) (lf 7748569336651822268428) (lf 11745443982) (lf 11745443982)) (lf 8389402717) (lf 3375473)) (node (node (lf 10330428900450345598996) (lf 13959422032) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860061) (lf 9002839863767970807850) (lf 68723570860061) (lf 68723570860061)) (lf 62129454243913) (lf 11677319203)) (node (node (lf 516119) (lf 9932996628) (lf 516119) (lf 516119)) (node (lf 6241738765) (lf 8117477227315245695044) (lf 6241738765) (lf 6241738765)) (lf 16443654356) (lf 9664593936))) (node (node (node (lf 11476770955) (lf 7896026211044618059816) (lf 11476770955) (lf 11476770955)) (node (lf 90068884532266470469812234) (lf 114362765934666) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 14295916693) (lf 3211577)) (node (node (lf 10403094675) (lf 1015880) (lf 10403094675) (lf 10403094675)) (node (lf 102816619585683) (lf 8560136008302017871892) (lf 102816619585683) (lf 102816619585683)) (lf 1585320401457348640) (lf 3539321)) (node (node (lf 6107389979) (lf 1044925280483532836) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 990895278289027120) (lf 1614019) (lf 1614019)) (lf 7315742763) (lf 1597536)) (node (node (lf 10805813401) (lf 93469628776486) (lf 10805813401) (lf 10805813401)) (node (lf 100949364644900102929432590) (lf 8117513259410799607882) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8389615723) (lf 94568200896536))) (node (node (node (lf 86321394720907) (lf 95669054717996) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926672416811) (lf 134155183489116) (lf 59926672416811) (lf 59926672416811)) (lf 14430134423) (lf 3391821)) (node (node (lf 10182981046451145187332) (lf 1015904) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 828762948696850582) (lf 936838887815643172) (lf 828762948696850582) (lf 828762948696850582)) (lf 1990891) (lf 878294295977984016)) (node (node (lf 51129237020685) (lf 1044956066809110620) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 990906273405468720) (lf 1630279) (lf 1630279)) (lf 7449927759) (lf 113262784675918)) (node (node (lf 10773348921001831055364) (lf 108863060230186) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 53331750412305) (lf 9003056064037875679324) (lf 53331750412305) (lf 53331750412305)) (lf 3162371) (lf 981868288093667352))))) (node (node (node (node (node (lf 155659) (lf 756690504137375772) (lf 155659) (lf 155659)) (node (lf 1026915284316102818) (lf 12348489776) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 7584096337) (lf 3293443)) (node (node (lf 95118293082253) (lf 113261241024556) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926403964941) (lf 7674512144379207122956) (lf 59926403964941) (lf 59926403964941)) (lf 14363033752) (lf 3195219)) (node (node (lf 117108525703317) (lf 113256140750920) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515577) (lf 7674692301558441803812) (lf 1515577) (lf 1515577)) (lf 7315726437) (lf 10201096216)) (node (node (lf 85837127663781805736280076) (lf 91268860657676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768226848834) (lf 115455969345584) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 62129722695729) (lf 119859854671962))) (node (node (node (lf 1089541) (lf 85768350007324) (lf 1089541) (lf 1089541)) (node (lf 8486322024707362447522) (lf 111063023042616) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 102158438002440724053245970) (lf 3391773)) (node (node (lf 9731956871) (lf 11677532206) (lf 9731956871) (lf 9731956871)) (node (lf 103365704237196) (lf 828739304498331660) (lf 103365704237196) (lf 103365704237196)) (lf 1810525) (lf 3514795)) (node (node (lf 10268893331) (lf 119855089909850) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124557991190806554) (lf 9003056033251550101540) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 7449944167) (lf 107213658783784)) (node (node (lf 8117414157133615939732) (lf 9932505108) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 129207314800843) (lf 882808888305942588) (lf 129207314800843) (lf 129207314800843)) (lf 134156727763122) (lf 94567664025616))) (node (node (node (lf 11208351879) (lf 100066832859176) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402149) (lf 115461874925636) (lf 128104447402149) (lf 128104447402149)) (lf 64327135158341) (lf 3309867)) (node (node (lf 87970662170764) (lf 12483035194) (lf 87970662170764) (lf 87970662170764)) (node (lf 26941189333009) (lf 990868891083964428) (lf 26941189333009) (lf 26941189333009)) (lf 121510733455517) (lf 3506545)) (node (node (lf 10268893333) (lf 884831) (lf 10268893333) (lf 10268893333)) (node (lf 103916332482716) (lf 990885383758381098) (lf 103916332482716) (lf 103916332482716)) (lf 66528037642281) (lf 12214362166)) (node (node (lf 1269911) (lf 97867541135396) (lf 1269911) (lf 1269911)) (node (lf 7315628113) (lf 8560280149878373056580) (lf 7315628113) (lf 7315628113)) (lf 8121147479) (lf 981863890047156240))) (node (node (node (lf 13624369291) (lf 92366493515816) (lf 13624369291) (lf 13624369291)) (node (lf 129205167038635) (lf 134153975529546) (lf 129205167038635) (lf 129205167038635)) (lf 16443416773) (lf 3350935)) (node (node (lf 12013756563) (lf 14227996756) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376418857106) (lf 8560226080294565445652) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 942187) (lf 3416479)) (node (node (lf 12550627475) (lf 1044938474623066172) (lf 12550627475) (lf 12550627475)) (node (lf 5704851525) (lf 945863679390810160) (lf 5704851525) (lf 5704851525)) (lf 8389501035) (lf 983107)) (node (node (lf 1319057) (lf 111061815083046) (lf 1319057) (lf 1319057)) (node (lf 114363102478478) (lf 8117513262709334491216) (lf 114363102478478) (lf 114363102478478)) (lf 68727329366077) (lf 95667712540696)))) (node (node (node (node (lf 1204357) (lf 94568469331996) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 13556596784) (lf 1368103) (lf 1368103)) (lf 53331750363153) (lf 3457297)) (node (node (lf 774698310208405636) (lf 11543511084) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538393350157) (lf 7453223273088327909388) (lf 33538393350157) (lf 33538393350157)) (lf 1794139) (lf 3424597)) (node (node (lf 7822122132367603810436) (lf 117654187327560) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1405154423445192728) (lf 8560181053094384680996) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 7852630117) (lf 13087506460)) (node (node (lf 121506572230797) (lf 107761535320076) (lf 121506572230797) (lf 121506572230797)) (node (lf 1035941177349128326) (lf 127550597431344) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13577312605488510992432) (lf 83572547584016))) (node (node (node (lf 4630683653) (lf 94569274638376) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 127555697705016) (lf 1384489) (lf 1384489)) (lf 118211795902611) (lf 3440927)) (node (node (lf 13892706443) (lf 11677958190) (lf 13892706443) (lf 13892706443)) (node (lf 25841409253391) (lf 8117450174931155845132) (lf 25841409253391) (lf 25841409253391)) (lf 6241869909) (lf 3309923)) (node (node (lf 12282159251) (lf 9932627988) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 1044926380263669798) (lf 102816351084699) (lf 102816351084699)) (lf 6912794663) (lf 92369916493864)) (node (node (lf 270363) (lf 107762072190996) (lf 270363) (lf 270363)) (node (lf 5436432453) (lf 8117504244514963456060) (lf 5436432453) (lf 5436432453)) (lf 112434676557187077582389332) (lf 100065222246416))) (node (node (node (lf 13356032135) (lf 116559507521576) (lf 13356032135) (lf 13356032135)) (node (lf 127554691580068) (lf 134153572876356) (lf 127554691580068) (lf 127554691580068)) (lf 51132995510293) (lf 3162419)) (node (node (lf 114359947894924) (lf 13825065032) (lf 114359947894924) (lf 114359947894924)) (node (lf 62125695672361) (lf 882786895388868628) (lf 62125695672361) (lf 62125695672361)) (lf 14832795804) (lf 3309941)) (node (node (lf 12416458905) (lf 76973062479884) (lf 12416458905) (lf 12416458905)) (node (lf 1548473) (lf 990889780730806320) (lf 1548473) (lf 1548473)) (lf 15638249700) (lf 1335368)) (node (node (lf 1318945) (lf 108862657576996) (lf 1318945) (lf 1318945)) (node (lf 6241689613) (lf 9003056050843736145988) (lf 6241689613) (lf 6241689613)) (lf 66528440393833) (lf 79173159616528))) (node (node (node (lf 1140957195) (lf 954855487496159272) (lf 1140957195) (lf 1140957195)) (node (lf 8633859947400709554314) (lf 13959528528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 121510330671253) (lf 3293509)) (node (node (lf 1220629) (lf 14362312790) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 765702099828031524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1990885) (lf 3359103)) (node (node (lf 14698373275) (lf 909835982755938374) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115941660810297348) (lf 1098986069003108400) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 68727060930605) (lf 878304194132918326)) (node (node (lf 417827) (lf 127554489745446) (lf 417827) (lf 417827)) (node (lf 5436465225) (lf 9003002014245277368400) (lf 5436465225) (lf 5436465225)) (lf 14020088513050675216444) (lf 113259898847256)))) (node (node (node (node (lf 1204359) (lf 102265050841116) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 15570108464) (lf 100617059377319) (lf 100617059377319)) (lf 14027440272) (lf 3277077)) (node (node (lf 1171471) (lf 819749695013699628) (lf 1171471) (lf 1171471)) (node (lf 59927477723173) (lf 765688905688498188) (lf 59927477723173) (lf 59927477723173)) (lf 121510733439179) (lf 3391835)) (node (node (lf 954848893111279748) (lf 8322416712) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 101717107875993) (lf 8117504231320823922724) (lf 101717107875993) (lf 101717107875993)) (lf 6778560549) (lf 11274838056)) (node (node (lf 121506840682637) (lf 115458116829196) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729796874311) (lf 8117504239017405317170) (lf 57729796874311) (lf 57729796874311)) (lf 1990771) (lf 702640714223419408))) (node (node (node (lf 13221601413) (lf 7895981175048344272936) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061863) (lf 111063291478076) (lf 31339370061863) (lf 31339370061863)) (lf 8929206034056162730178) (lf 3195173)) (node (node (lf 1187857) (lf 116560447045686) (lf 1187857) (lf 1187857)) (node (lf 96218744414351) (lf 8117477196528920117260) (lf 96218744414351) (lf 96218744414351)) (lf 6510321749) (lf 3244397)) (node (node (lf 14429905047) (lf 13154115652) (lf 14429905047) (lf 14429905047)) (node (lf 102816283967642) (lf 1044928579018031146) (lf 102816283967642) (lf 102816283967642)) (lf 127558852591782) (lf 878301994438541356)) (node (node (lf 221207) (lf 115458653700116) (lf 221207) (lf 221207)) (node (lf 7315480645) (lf 990895279363031100) (lf 7315480645) (lf 7315480645)) (lf 13724936103172250566740) (lf 116557896908816))) (node (node (node (lf 5033517067) (lf 11275206696) (lf 5033517067) (lf 5033517067)) (node (lf 1400875) (lf 127556637229126) (lf 1400875) (lf 1400875)) (lf 14832804051) (lf 3424567)) (node (node (lf 5570256915) (lf 786504) (lf 5570256915) (lf 5570256915)) (node (lf 63225878470707) (lf 1044916484390125588) (lf 63225878470707) (lf 63225878470707)) (lf 778319) (lf 3424633)) (node (node (lf 3959660571) (lf 891802892548751396) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 101162317971504) (lf 565315) (lf 565315)) (lf 15638233256) (lf 14228676692)) (node (node (lf 2214797329) (lf 127554355527716) (lf 2214797329) (lf 2214797329)) (node (lf 12249124504285802479628) (lf 9003056051943247773766) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 1693419988264484920) (lf 702645113075236888))) (node (node (node (lf 1946296333) (lf 92366493712424) (lf 1946296333) (lf 1946296333)) (node (lf 26941055131685) (lf 134154512400466) (lf 26941055131685) (lf 26941055131685)) (lf 12618104422856248672278) (lf 3342663)) (node (node (lf 10182981046451145187346) (lf 14630748250) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 101717107957911) (lf 765702103854563364) (lf 101717107957911) (lf 101717107957911)) (lf 1990887) (lf 3473791)) (node (node (lf 33537051025421) (lf 1044946171204460618) (lf 33537051025421) (lf 33537051025421)) (node (lf 125357547602052) (lf 111057922768944) (lf 125357547602052) (lf 125357547602052)) (lf 7584211047) (lf 107214866972730)) (node (node (lf 1466531) (lf 101166478721066) (lf 1466531) (lf 1466531)) (node (lf 53331750412361) (lf 990907373990936658) (lf 53331750412361) (lf 53331750412361)) (lf 1007727) (lf 10201464856)))) (node (node (node (node (lf 1335435) (lf 10469769244) (lf 1335435) (lf 1335435)) (node (lf 127005875314855) (lf 114361155321906) (lf 127005875314855) (lf 127005875314855)) (lf 63227757764691) (lf 3424537)) (node (node (lf 5301739535) (lf 94566322077740) (lf 5301739535) (lf 5301739535)) (node (lf 103915460059277) (lf 909804095509233676) (lf 103915460059277) (lf 103915460059277)) (lf 990912328639266970) (lf 3408225)) (node (node (lf 3691192343) (lf 116556554829908) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 8117513238520078680100) (lf 33539064487979) (lf 33539064487979)) (lf 16443547845) (lf 927848736896958504)) (node (node (lf 121508719730837) (lf 134149814779916) (lf 121508719730837) (lf 121508719730837)) (node (lf 1477237857751474244) (lf 990893080339775544) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 7718199347) (lf 7600815242275805528080))) (node (node (node (lf 882795696851353733) (lf 774711503206318120) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 57727649128485) (lf 12617351228) (lf 57727649128485) (lf 57727649128485)) (lf 1744981) (lf 3326245)) (node (node (lf 82209907429036952849072140) (lf 12214796342) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11745411214) (lf 8117504218126684389388) (lf 11745411214) (lf 11745411214)) (lf 6510321693) (lf 3408241)) (node (node (lf 1261038683667218452) (lf 14093639762) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723570745373) (lf 9002920928561263624234) (lf 68723570745373) (lf 68723570745373)) (lf 66527500754985) (lf 11678277678)) (node (node (lf 86441664369572614215221262) (lf 134150351650836) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315480589) (lf 909834884116725828) (lf 7315480589) (lf 7315480589)) (lf 134706416615636) (lf 9664659472))) (node (node (node (lf 13624254603) (lf 837761894499958824) (lf 13624254603) (lf 13624254603)) (node (lf 102816082665643) (lf 115462277578826) (lf 102816082665643) (lf 102816082665643)) (lf 121510330785989) (lf 3359035)) (node (node (lf 12013707411) (lf 13825212494) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 8560172037099036901396) (lf 133603213631667) (lf 133603213631667)) (lf 12986944728738600452128) (lf 3187075)) (node (node (lf 10537361555) (lf 127550328922160) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 1044938474622779440) (lf 1630403) (lf 1630403)) (lf 7181262891) (lf 1335408)) (node (node (lf 10805813393) (lf 11140464678) (lf 10805813393) (lf 10805813393)) (node (lf 114912858300615) (lf 990902975944425546) (lf 114912858300615) (lf 114912858300615)) (lf 8389615707) (lf 774702703623634968))) (node (node (node (lf 95117487743115) (lf 783720897994670124) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538124898341) (lf 15570141288) (lf 33538124898341) (lf 33538124898341)) (lf 14430036119) (lf 3359055)) (node (node (lf 86321931657363) (lf 983152) (lf 86321931657363) (lf 86321931657363)) (node (lf 101167352135846) (lf 1044925280483147812) (lf 101167352135846) (lf 101167352135846)) (lf 1925315) (lf 10939924496)) (node (node (lf 51131384569877) (lf 120953527591004) (lf 51131384569877) (lf 51131384569877)) (node (lf 47834058006599) (lf 114356457701424) (lf 47834058006599) (lf 47834058006599)) (lf 7449927727) (lf 113262784806990)) (node (node (lf 10773348923200854310916) (lf 120957688315946) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 62127843434513) (lf 1098999263142969436) (lf 62127843434513) (lf 62127843434513)) (lf 3187075) (lf 981868289972715544))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8043537106642709839900) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 12616958000) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6510223377) (lf 3408135)) (node (node (lf 95118293049477) (lf 116559775957036) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538393350181) (lf 6272631652368769122316) (lf 33538393350181) (lf 33538393350181)) (lf 14363033752) (lf 3277139)) (node (node (lf 117108257235077) (lf 116554675683400) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524279136297) (lf 8560136017098110894116) (lf 66524279136297) (lf 66524279136297)) (lf 7852597349) (lf 13087473688)) (node (node (lf 86322065875085) (lf 9395634188) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768159698950) (lf 1098993765584617520) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129722499121) (lf 13087146080))) (node (node (node (lf 1409392645) (lf 981870488995971100) (lf 1409392645) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 114361557975096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 102158438020455122562727954) (lf 3490077)) (node (node (lf 11745239183) (lf 11677728814) (lf 11745239183) (lf 11745239183)) (node (lf 103365704188044) (lf 9002839847275296391180) (lf 103365704188044) (lf 103365704188044)) (lf 6510321755) (lf 3539297)) (node (node (lf 10268893319) (lf 8322416736) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648939) (lf 1098968476817391652) (lf 103916399648939) (lf 103916399648939)) (lf 7047274567) (lf 92369916395560)) (node (node (lf 8117414157133615939724) (lf 97866467393556) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 981897982089117834) (lf 8117477222917199183932) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007157) (lf 774698305577123856))) (node (node (node (lf 13355835527) (lf 102265856147496) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160359) (lf 120959433146436) (lf 128105521160359) (lf 128105521160359)) (lf 46734814781461) (lf 3326251)) (node (node (lf 936836693155233932) (lf 12483166266) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 62125695688745) (lf 1098955282677858316) (lf 62125695688745) (lf 62125695688745)) (lf 14832845012) (lf 3539313)) (node (node (lf 12416393367) (lf 16375513183) (lf 12416393367) (lf 12416393367)) (node (lf 516155) (lf 9003001993354556440618) (lf 516155) (lf 516155)) (lf 62129453998121) (lf 13087719478)) (node (node (lf 1269903) (lf 101166076067876) (lf 1269903) (lf 1269903)) (node (lf 6241787917) (lf 990899677409542212) (lf 6241787917) (lf 6241787917)) (lf 8121147447) (lf 981863891926204432))) (node (node (node (lf 13624500363) (lf 92367298822184) (lf 13624500363) (lf 13624500363)) (node (lf 102816082649227) (lf 115462680232016) (lf 102816082649227) (lf 102816082649227)) (lf 14295802005) (lf 3547567)) (node (node (lf 14161240211) (lf 14228095060) (lf 14161240211) (lf 14161240211)) (node (lf 8929061901273685835922) (lf 936830093601931284) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 106994141370981130044981282) (lf 3441021)) (node (node (lf 14698111123) (lf 909834883244310596) (lf 14698111123) (lf 14698111123)) (node (lf 4899512325) (lf 990899676335603760) (lf 4899512325) (lf 4899512325)) (lf 68726792478765) (lf 1597560)) (node (node (lf 303139) (lf 114360350015526) (lf 303139) (lf 303139)) (node (lf 114363102445710) (lf 8560235120479169036368) (lf 114363102445710) (lf 114363102445710)) (lf 68727329235005) (lf 100065759117336)))) (node (node (node (node (lf 1335429) (lf 774704905331245084) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 13959299120) (lf 30239724216359) (lf 30239724216359)) (lf 62128917192721) (lf 3522833)) (node (node (lf 774704907479523466) (lf 11543642156) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 59927477755949) (lf 7674584201973245181964) (lf 59927477755949) (lf 59927477755949)) (lf 51133398278219) (lf 3359063)) (node (node (lf 954848893111279762) (lf 119853210615880) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1405189058262794264) (lf 7748542328248197529636) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 7315693605) (lf 878296496611885096)) (node (node (lf 121508719730843) (lf 108861046964236) (lf 121508719730843) (lf 121508719730843)) (node (lf 1035945575395639430) (lf 1099005860212703280) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13577312605488510795824) (lf 6198808649475800924176))) (node (node (node (lf 4630814725) (lf 774711499716657192) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 12348915768) (lf 26940786663461) (lf 26940786663461)) (lf 120410819158163) (lf 3490079)) (node (node (lf 11745222791) (lf 95665028399150) (lf 11745222791) (lf 11745222791)) (node (lf 91276186993368266130636814) (lf 882782500026875916) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 8389369947) (lf 3342691)) (node (node (lf 14429642899) (lf 9932890132) (lf 14429642899) (lf 14429642899)) (node (lf 103366643826858) (lf 846770192460939306) (lf 103366643826858) (lf 103366643826858)) (lf 15638257863) (lf 107213659013160)) (node (node (lf 270359) (lf 108861583835156) (lf 270359) (lf 270359)) (node (lf 7315529803) (lf 936852083834486844) (lf 7315529803) (lf 7315529803)) (lf 13724936103172250681428) (lf 102264245534736))) (node (node (node (lf 891803995751956615) (lf 117659019165736) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1044936279962468516) (lf 111063962566726) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 64327672045589) (lf 3277107)) (node (node (lf 1204243) (lf 14227767368) (lf 1204243) (lf 1204243)) (node (lf 62125695672337) (lf 936830091722620948) (lf 62125695672337) (lf 62125695672337)) (lf 794719) (lf 3342709)) (node (node (lf 828750302635278484) (lf 891794096455729172) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1548449) (lf 1044932977064558640) (lf 1548449) (lf 1548449)) (lf 128108541542568) (lf 1597512)) (node (node (lf 2214830105) (lf 111061680865316) (lf 2214830105) (lf 2214830105)) (node (lf 7315431437) (lf 1098986069003436100) (lf 7315431437) (lf 7315431437)) (lf 66528306077753) (lf 85772107743256))) (node (node (node (lf 1946263563) (lf 954855488033030184) (lf 1946263563) (lf 1946263563)) (node (lf 8633913990596238000266) (lf 134154378182736) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 9003002017000365523092) (lf 3342661)) (node (node (lf 15944596496403) (lf 14630518874) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407757334) (lf 6789167521225479897124) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1876163) (lf 3383707)) (node (node (lf 8043618171440365453450) (lf 945864779774967878) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125908377182341) (lf 936859778536783920) (lf 125908377182341) (lf 125908377182341)) (lf 7584194605) (lf 107214598537270)) (node (node (lf 1351843) (lf 11140956198) (lf 1351843) (lf 1351843)) (node (lf 6510223439) (lf 1044949470007853136) (lf 6510223439) (lf 6510223439)) (lf 14020088513050138345532) (lf 117657945423896)))) (node (node (node (node (lf 1335431) (lf 10469572636) (lf 1335431) (lf 1335431)) (node (lf 96218610196615) (lf 884784) (lf 96218610196615) (lf 96218610196615)) (lf 14027440272) (lf 3293461)) (node (node (lf 1140973579) (lf 94564443029548) (lf 1140973579) (lf 1140973579)) (node (lf 59926403915789) (lf 765688909715030028) (lf 59926403915789) (lf 59926403915789)) (lf 121510733373595) (lf 3490139)) (node (node (lf 1237015) (lf 113257214640206) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 8560226089090658467876) (lf 12416524441) (lf 12416524441)) (lf 16443580645) (lf 13087604776)) (node (node (lf 121508719763613) (lf 120955675049996) (lf 121508719763613) (lf 121508719763613)) (node (lf 57729796874309) (lf 9003001997752602951730) (lf 57729796874309) (lf 57729796874309)) (lf 7852679251) (lf 6420223621556246741008))) (node (node (node (lf 11074183301) (lf 774711501327269928) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 114361826410556) (lf 57727649128487) (lf 57727649128487)) (lf 8043744303020015894674) (lf 3227941)) (node (node (lf 26939175854093) (lf 119858981978166) (lf 26939175854093) (lf 26939175854093)) (node (lf 96218677297294) (lf 909804097791148044) (lf 96218677297294) (lf 96218677297294)) (lf 68725987057749) (lf 3260781)) (node (node (lf 7896026202252887867526) (lf 13288333382) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548349) (lf 93465736511530) (lf 1548349) (lf 1548349)) (lf 1908841) (lf 107213927350316)) (node (node (lf 221199) (lf 120956211920916) (lf 221199) (lf 221199)) (node (lf 5033730061) (lf 9003056046445689634876) (lf 5033730061) (lf 5033730061)) (lf 134706416615636) (lf 119856431841296))) (node (node (node (lf 9597722763) (lf 11275272232) (lf 9597722763) (lf 9597722763)) (node (lf 32438747504683) (lf 13288439878) (lf 32438747504683) (lf 32438747504683)) (lf 14295916741) (lf 3522871)) (node (node (lf 5570453523) (lf 917576) (lf 5570453523) (lf 5570453523)) (node (lf 11289920813158002606098) (lf 1098959680723877908) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1585320401457348688) (lf 3449251)) (node (node (lf 6107144219) (lf 909817291058266148) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 882808885621522480) (lf 581699) (lf 581699)) (lf 1925227) (lf 14362894422)) (node (node (lf 6509830169) (lf 11006738468) (lf 6509830169) (lf 6509830169)) (node (lf 1695823) (lf 8117504252211544850506) (lf 1695823) (lf 1695823)) (lf 1693419988130267192) (lf 6346436649659320827928))) (node (node (node (lf 3020136461) (lf 92367299018792) (lf 3020136461) (lf 3020136461)) (node (lf 33538393350187) (lf 127558113624156) (lf 33538393350187) (lf 33538393350187)) (lf 12618104422856248573974) (lf 3424585)) (node (node (lf 10182981044251920580612) (lf 917600) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 828752495148138532) (lf 101717107859607) (lf 101717107859607)) (lf 1892547) (lf 3506559)) (node (node (lf 18143888187405) (lf 111057922941002) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276495052932) (lf 1098989367538040880) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7584211023) (lf 113262784528456)) (node (node (lf 10773096719422698307588) (lf 103365502009386) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535523123217) (lf 9003002015344788996178) (lf 44535523123217) (lf 44535523123217)) (lf 974959) (lf 10201530392)))) (node (node (node (node (lf 1597579) (lf 10469900316) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 120958225186866) (lf 100617059360903) (lf 100617059360903)) (lf 63228026216531) (lf 3490073)) (node (node (lf 3154239495) (lf 94566053969964) (lf 3154239495) (lf 3154239495)) (node (lf 103915460010125) (lf 936825693676109836) (lf 103915460010125) (lf 103915460010125)) (lf 120960977617050) (lf 3440993)) (node (node (lf 5838675991) (lf 116556286525524) (lf 5838675991) (lf 5838675991)) (node (lf 67623924949019) (lf 990882085223497764) (lf 67623924949019) (lf 67623924949019)) (lf 16443547813) (lf 963877533915988008)) (node (node (lf 121508719730829) (lf 90169885884436) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663051) (lf 1098979471933669432) (lf 1663051) (lf 1663051)) (lf 16443662547) (lf 756683908678221840))) (node (node (node (lf 4764852231) (lf 95668786282536) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999397) (lf 108864805060676) (lf 57728185999397) (lf 57728185999397)) (lf 51132995625029) (lf 3162407)) (node (node (lf 10035389090458612408334) (lf 12214829110) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 26941189365801) (lf 936825695555420172) (lf 26941189365801) (lf 26941189365801)) (lf 68725987057693) (lf 3441009)) (node (node (lf 1261038684137005078) (lf 14764703807) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12685107373) (lf 8117504234619358806058) (lf 12685107373) (lf 12685107373)) (lf 66528037642341) (lf 11677491246)) (node (node (lf 1319067) (lf 91270471270436) (lf 1319067) (lf 1319067)) (node (lf 6241787973) (lf 8117504248913009967172) (lf 6241787973) (lf 6241787973)) (lf 16443539668) (lf 9664692240))) (node (node (node (lf 11476787339) (lf 927833887450136616) (lf 11476787339) (lf 11476787339)) (node (lf 96218878664843) (lf 120959835799626) (lf 96218878664843) (lf 96218878664843)) (lf 14832804037) (lf 3391803)) (node (node (lf 14161191059) (lf 13825343566) (lf 14161191059) (lf 14161191059)) (node (lf 837769598262853778) (lf 8560181044298291658772) (lf 837769598262853778) (lf 837769598262853778)) (lf 1585320401457250336) (lf 3219847)) (node (node (lf 10537361547) (lf 7248535600) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 103361341259824) (lf 1663171) (lf 1663171)) (lf 15772246187) (lf 1597552)) (node (node (lf 1319069) (lf 101166210285606) (lf 1319069) (lf 1319069)) (node (lf 114912858300559) (lf 9003002010946742485066) (lf 114912858300559) (lf 114912858300559)) (lf 8389615675) (lf 774702705234247704))) (node (node (node (lf 95118293049483) (lf 100067101294636) (lf 95118293049483) (lf 95118293049483)) (node (lf 24741897609229) (lf 134155988795496) (lf 24741897609229) (lf 24741897609229)) (lf 118211594469526) (lf 3440975)) (node (node (lf 117108257235091) (lf 1015920) (lf 117108257235091) (lf 117108257235091)) (node (lf 101167352135830) (lf 90167201628196) (lf 101167352135830) (lf 101167352135830)) (lf 1990851) (lf 9664225296)) (node (node (lf 51131384569869) (lf 127550597431391) (lf 51131384569869) (lf 51131384569869)) (node (lf 56630687899719) (lf 1098992666072973360) (lf 56630687899719) (lf 56630687899719)) (lf 7449731119) (lf 113262784905294)) (node (node (lf 95119098552453) (lf 127554758180906) (lf 95119098552453) (lf 95119098552453)) (lf 6510223433) (lf 3219847) (lf 83571205996568))))))
set_option maxRecDepth 524288 in
private def p19844 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x182e34c860a8d131a6434446058d861812360c6c30d8119e636186788d1b1b5c34646918dae1a4233bc6d70ced1b2e37286e28d2b1b9434a467b8dca19ea32fc6e50cbd1aa637786a88c0f1bbc30346938dde1a4a347c6ef0d1d19f6377867c8cbb1bbc32e46538dde194a35cc6b90d95196e36f865a8c631b7431845fb8dba17ea341c6dd0d0517e637a85f88ddb1be42fc46af8de217e2356c6f70bf11aae37985f88d531bb42fc44e78d56139a318c6a909cd18be35784e68c5b1ab427341bd8c5e06f2315c6310379182631681bc8c0f18ac0de40438c0e010a302c6090085001e30280068c03180400345fb8bf6001a61fc1e70a1a30fa192c34706490c861a3832086470d1c191449189a2124223ac4d308e911de269847687b713541ed442786b2109a660c4cf09b5135e26784d689b3133c26c4c5f8a66317a639c1ef18e531de0f78c7689bb076426e4c838aba320a62ec35f18b9313e1af8c4e8053143c0144c47868e311a5b7c35f16dd32fe01a8c1e984700e4611420983de0822101c1ef040508160f7820484d307cc134426d83e609b2135c1f304d50de61af837886e70d6c1b9437186b60dc21d3c35f074d2bb60fa8aec886b0d8421a422983e208a2112c1f1044908ae0f8822a84df07cc13742df83ea0b7a171c1f505c510ee1b0843a886f0d8421b422383e2088a1c7c35d071d32f605585be85cf07d417342e183ea0b82172c1f505c909c60f98270871b0d741c6438b86ba0e2a1d4c35f07510eae1af83aa88730d8421c4c1186be3042649c1f3192532ee28f8c6298ff07bc63f4c4583ea3112610c035184132e619f88c8996f145c2dc4cb5819601141134cb3827632c634f861d8dae1872657c2bb044532b60c481ca995700b41aa4ca989ea16e232ac6d70ca9329e0f080ca994b088c112800909d2082264bc0d1192d303630b86cc86db02bc055802286ab0d541b6416982d23032651c155030532860e986a7030618a63338628993f07840a744df899e137a64ec5310aa10bee09482fa99371a7c36ac6d70da9326664c8c9b02fa05fc4c04c9b936e05e44cb4c999356262c0bd8a38812714840494c9786aa00b407b8c6f06d92e1e5b68ad7088e2e1a0e2c1bf038a053a323c55b00a2139c12c86af0cca191a16bc1ed05ad32560ed814e8ce30d74297838c8c9319c432442b381360aca649c55f00ce09ba648c1df06a1082e0f7851f041532360f5805104b52ad655a8c8d155a0ed45624c8d956a32341d98aae991f07bc12182ff045532361dc8ab5956e2ad41e58aa88173281405c8988991700dc0854c8993de285c11b8a7c990f0eec1db8bc6990b16841974c8383d6015412d4c8183de0a7c639466d8d3219b263fc5210076082263ec51f0b7131ee069802b089230d463ccc2f01ed185e34c861698ef00cc1014c7583ea049c070822909ea0b8a639c033041531c623085ba98df19bc30cc6650c31024e01d809298db29c453d8445148d31ae635844f088629d2635ca71089229ea580c533160131a62bc834b0592026c15846bd8dc61b9435e4c678af215b42c744dd899e103c26e46b1810a01fc358804500453196287855b03d6014401482590c8218ca326c6dd0c99318e0f780370411318605480c685db0d241764c5f85e62c0262ec05d074d316e60b802302ba072a62cc6ef0c912f6634e86258dca18925dcc1e5040f029c065409383de081a047c08f0016024a113c1f1044d2dbe02e83a8960307c45804ab196fa0ed45b74aab95622f0c5558bb895632ac41db83b5157d2ac65ec83cf1561315e5218a6d076a296a066c1e501992aae1de83b5155531562bc82c70b21314e2bc820f0565314605983e4989f01741d54c4d948629b41e789929897312c5e183cd157d312e1e583d115552af655e8beb079e2efa351c6a50d4531260f280ca988f17840ad8320988b168c07482e29887029c0d5c1e5018906a60d481bf0355310628581fa987f0a540fe4c3d8bfa19a2368c5e3089e16ca014c1e700520a5c0fe46b58da21ad261dc5e50b6530e609a82fe986f112406980f8986b144c0fe4c3386b2165c0698426986303e4617c6390c2b1ae430a4c2d823e171409f86d98baa187e30f86a50db130ae234810e9853070c15e4115869204742e382ef0baa194c37786d2821f0454006810e984f016c0444c2586be157c03383a8980f036c06c81ca95e70a0c57946b1830e064403f81cb01b207c40458023030e064460346718dde1aea2fec5fd0ce1190636e86408d0f04ac0e546038c061a1a2ffc5ff0d61193e301864e8ce717fc3394c2386b6119c1b9437586b614841ba4c2186b614641ba437786b60dda31fc6dd0c7d307e1ad8374983b07bc1054c1b81be116c0894c198d421836361860c982f04bc0998022982b04c40968022964f049c0928022960301341144aed81ba0b8a2dfc25f057516ee2df84ed0b752a5654b8a95052e2cda54bc28b051209d454b4a8995122bfc1428aec95272c9c58082911525304e1e58a689823057c0b183aa981f070c0e381a683f3079c0fc42dd83e213d416e822a981b098c1994c0b82c20cc23e1cc0b0f86244420387c08f870ffc20183ed0f85302e2008905880a0fc44824c09808a301e02481ca980b090c1534c0382da127a1bcc03506f13006018811297ff0a0c147829515d9) (ReplayFast.packedGroup 6 0x240436186bb098605fc08d81530ec60cec46481e506a2097447c88fd060a22ac26784d90ad60d2c163869b10ae0c4418b88bd0fee04740ab8c49012a181a3b1c763120106c613181b08ec7046c0a988fd0ad62eba361c6bb02fe23e466788fc8d77074c47c469594d6274411989e6830303c40c046498d2a1a722ecc5d906a918062b58abc82ff1ef40bf815311fa324418288f90b260b4442b8311062e22f43fb811d19c1164e47e890102360c8e2b58b7c82ff23f441087bd023605fc4488073059e023c54f417f82a623e4410817f1156164c034825d1192055425e83230d75164e08d807513250c8e19d890082ff054c47c8cef0236026c164817f00d202f430686a119d224020bfc2c916b22a7c676817f09b906c616d8022823706c447c88fd0832054c0f283510236074c0eb88210fee0c5c42b82c7059a22ac36f8890823723e40a984190362240425d81e506a223f43b3876309b21a7c34e86550d96046c44882cd058633fc42b88ab10420c4405382bd117a33c410b85cb018a23ac03d81758102316a08dc8fd11f210640d88175104202141918c431155046608d811905ae193c300432382a6240425d84d90d3e18740f28351060a0b1c42b831706221fdc45e811d018a071c0d080ed027505d620c89010976136434d865d02ea22ac0538cd1057623240e6c25503670554191417582a6106448084bb09b21a7c30e81e506a20c141638857062e0c443fb8cfd1179055e45e869d0d9619ec34f865502a605440ab815511e6232419882d3188a0bb425185f3073e17bc0ba83d4836323e42c981d70fee074c41081cd036606c447e841902a632441898317120222f442b856b0c9222ac05382bd0dbe22445af83391192058460586c303951b7e0428c428c9315e436f86490b1d164e47e859311f105760ae815f0045164e20c8ccf1042054c6488901097615ac26c869f0d421954360858f0b2617dc2bb857911c222ac05482bd19e62362667c4bd09b21a7435086cb0d8224042b5858f0bea15dc2bc85ef11c222ac19d833d0152333a67fc15303ca24041a882cd05860cf42b68857115617bc05385f319e20af2191c33b064533f608e813e99f7058c0d34aa185f20b8a54ec15d0202069254dcaa115360ecc54e4cf9848a327267bc24519750f661d0857f07b133d601b8c1c99e7151c42b8cf1860a083410a8317117a1fdc08e82ee99df076447c4b7196e20f341dd8b6096e32d9c1db8b7099db1a6c62c8c6904aa0a9255ec09b0af22af2675c1d119d2336619d8cd8999f224466788c899d312fc26c425d84ba0ccc0e38cce99cf0554191c5df0645339662283308cf319e43504ce3820603f401141838d2211da0a9c8fd11f2060c48088f911fa15ac25d8153066e0d0446485df0bde1ba435184d699c3076466fc4df196204fa643c03506e51d96106824c8ec3055432cc1850c4a1a7426c45d98c7a19ba29dcc1909bd0c3e0f08cd705e307240a741b7810603320d6cc150601054e480882111f2321c448834511fa054c0c1c40b11b1054e19b84bf036e1ef40f2856d0636074c26c869f0d3a1a8432a86250d961b042f785f10be617d42ed85dd0bb2163c2c588f3058605b445580a70396045c46c850703a61d943b0853b0c62139c32c864f057a06b41168337041a085445e82f105de0b6418780ef02a6060a0dbc1d3081e0b3c03984dd0d761a840db860d0179321e64388fc99bb020c03e802299b7172c091847699b3055425f81d30d3a189403a8184990f20844808c8711f1335e0f080c4990f12fc0e98337080a15ac26c869d0d96321c2f74cd58062022a669c0a5019533460538ccf84ba0aea65cc56b0986055c2ee83a10bde32e424946298bde18a43754cc78152032a661c15b0925319663284d88de714cc1c741ad90ae23f447c8405066e24042b584bb1986136426e81ad03a61ef441083430682224446482cd0bbe095c2f788ab0dc2029c15d865d0de5330e19b869d0d421b2c36085ef0bea177c2c788c9059a0cfc4484cb98cca1ba2633c40111b11aee0e98cc68563330c2c742578bbe319c2bc82570d76316432e8cb9056133360b684a09997074c26c4cc9814e0aea663c4dd17b20612662c05d0121330e65784de997306dc1914caf8d461b12647c29f18ed321e2ef8cb898f7180c3354c758bba1242632c5ef18a71b2c34e466d89ba306405f462d8cda18b2625c51b04113106354869a986b001c3164abd817a163c30786c68df312fc66046f7888a2b3237ac99f08922762331c6630d4d1bce12a83228b4703a42d182e48de317b428685ee8d6300c4358464783d6191a377cc8f044d1b960f88cae8da3143436846e38a2630ea36fc2c718a5045618481148dbb312c55e46d7877a321a159c34b05651b0e0948c748d4b079c63d4699852e319234bc02b1869199e0f38c4083ef079c0fb42b186960ac212dc1eb04b509660f58258870b0d5c1c242ef86920bba109c1e904250abe1a582ae85e30d2417842eb86920baa0fdc1e703f507f60f381fc85b307b416c442586b210921c3c357070d10861ac842088530d64214442386b2108a249c4d109250f6626a83d88c57199c31546638cce198a32bc6670cad188633386208c1f199c30741bd8d4a06f2313c6a50c4d199635286968c7b199431e46518cca1942003c699000d)) (q (ReplayFast.packedGroup 6 0x18cc34b809e808701440f58641191a010c12c40d5807603544eb809f8076182a021c3590d0617ec21384250242027c1088383188e197c02140d58c6a0b4c0128039087a157c2ab859706b2079c28986050da2034c06a86330c7224bc49689bb1346190431886b9052e1b8c34c8c8d0b6616c42be85df0b861abc32f83208c6b00e431a860501ae034c4d34605887a144c00480250b2e157c36886390d7216cc0f3855706b218cc318868309e6109c21284d108e217741c786f507a217242fcc45f13f917262e481e700a21a642fd834b0afa048404f8211070618142fc46f59402295c02883830bf51b4601481fd04fe280231ac03b13ae182e1e8860388be274a2ffc025007226f4069803b13b2107421e8a810ac605ec22f8a7a82f30a4c0bc4563986200a22a5c4490b2e034c0bd848f186e109c341861089c70e3c4d74429864e09ba20ec07706e105e60bc8c3103f90f5e279822686df079c224859701a605ec61b86110c2a1a0c31c84270d2e1234247827f14c6280403cc55f075501de01a803b00720094005841b09d614741b7851900ee152c2248a8118d61bd44ce8297005218cc31d85fd0c1610a4271841d079229bc1de8a6507520f741eb8a59070e000c6ad8079016a1062214c0290c661a0c06983bd14ca0eac246842908e2120a2a5c9b906b226ec4cf89bd1302079c2cb8441136e00a431986350bfe180c2a583bd0ac626c22a5c4eb077a26c41d583a9092e152a301c23d1349158e28185831366354c4d785270ac618c22a5c503079226cc6a983df135e149c2a585cf091626a40a681470395159e2638163099903e60b184a280ef00340058d5900ee03e22acc32705c903e627684eb1376267c4de89810b2e00a431986390c821a0c35c86e3135603e44d38d47091a0eac1de89b081f30b9418d83271abe268a03bc4eb0a0613a4012800b0012034c07c859700ee275c4c185590d161a0c30c86c913ae165c61b86d102e213344e94559884e12341d583bd139d01de2cb80d306b2079c03b899b0ace10942138471091a0e3c1d5898f1322149c2ac848f09ce35144cb456783ce1a2c30186830c7a1b2433386970b6616c429e856709cd01de0f38d570d16186431e8c3700ee1a5a6abcd5703ce165c0698359084a109c238848d071e0eac52b8a630a4e123c53c83a309ce351630a8d450991358661d81790d9a185c61b4d5f8ab60a146464d5d85e608a207cc99d1502009406989d9005218ec30b80f902f629ec6adc171099935664dc8a7f14fa26644ea8d578b2e034c0f382970d4a1a5c09c86330d06109423884869aab31e40144d5389d613a41ee838d00260ea26a8c02f03f9353e01881131a9b006c0484d4b803602326a4c59f0b79351e06b859d084d001600282d88ca30b64328862e8ecf118c3b34d4582e230da6a1c01301193506006801b011530ee2248597187534fe27d82709a7b13a46394d2584d634941344d3b88a2325a69cc4fb0b7134de2ec81fa9a6b0b8416f84f5002a08aa699c05b04e134c62af806704e134be2ad86309a5b090c6314d2b89e60ea2694c51303f5320e1908c828d131a2431d4d278a6601341154d2589e6004c1154d238026022a690c479071d347e1ee8c24870b149c1c24d1d892a313a68dc51d06e111ae23583708d6b1ad42b94d198a2e16f268bc05b04d130be01580f7185e07ea68ac59d01ae1092689c0df0221344635c86389a1f147c10448e18af22382686c3470bbe1aa2685c81711b60cec460443389ea0e342194d0983e607c415c4433886611fa683c5df0bdd16fe011836d0b7d07de01581f69a0b01d40e8818484c30aec15e826104321402681c1e306a1340605180a5004533fe0aa85df064133ce25484d887df129c1d083ef17ad33c62e5812305dd33be25f81848c53130c3144c5398a617c2314c33b0c5133b65028a2d047a271a672c69f0d421b5436085d50bee162a66fc4df15ee195e32b86a697770c245dd4cd18cba339a57bc309023a171c1774a8b95ee2a641458a8a95ef0a5c1488af6954b2a941448b02999f0d1c2ef85770d51319e09a847e8fab12a43ea4c5183ae04fa5eec5c50ba52eee08e8b5881cf2ad436b8bbb079e2f72071c0e701c6072a60cc42b0911209e25d84bd094e209a5d7c4bb097a1f525b1c3e908252d660eb8cde957b00240098090956305840e54aa182c20cca54fc2dd1541279e05983e68c031784661455583a201d430045538aa613a42aa4901983202f247ec38f07d1087e057821f057923e607f8107004514ee0ec853b017d23ce0e9840519d123ae2ee85ee91c30b242c7482b8976130c41548bd896e22f246cc0dd05bd232625b85df117b17b462984dc9157330462985ec91230af410b821f0631215e1b0835f0939208605982bc8fef06e405f467f98a2324c2c946098c1204fa0c1c1830cfd1ef625081c707c91b0e18886c28c5305542ef86290309182630e86088ecf052c0874763868e19743038321022e0b4c17f46c3842a0af40e483008d7705b46728c0284bb0cfc12e459381660aea19ec0070c890996106853704a1025604a88fc82ff0994199415798a6330208dc1c701950256633859302fe046c04a88fd11220b0c5dc88aa812b02540bf8085023603320a9cab116c50256410811b02a6240404a8891067a15c45d740959042) (ReplayFast.packedGroup 6 0xb2c3e04c478f760b044544aeb8b0a2f0a56ecadd0c5e2baa618c1d709bd30b60c58088981b20b45d3c2c710f52c8e2a18094913b15ac44e4ae99646161c5744b239646162458c4ba388be321a5d0c04d07192dc602c818b01212ba62c28b16906b20bc16887a6906320c441a882e8cf319e426f483586fa20d254fc56b11252a6e0e98a3e94b332cc26f4a55980e042a529c1c90189294643d82c90f49293e0cf808e947f0c8426f479185a21e424fec461091527662e385d48d7f326c26f458b8b8e162c2ea86d50d7d271635086c10b1526a641c883b0a8620ba4d3c0a703ba032a146c28d1335268e02d808c933f06fc0e380c4933b00dc101498f83ba0312448c2c711311ac60f886b08b7f34242df4647815e2242221c2850c8d05f6221817c9303012454f493f83a633ba2aac1d519f90ce6204855484af0ce412b492d881a3382301c1d90c05172601581fa842314242e441e783ce08421ecc0a107b124960f78ca48fa30a143e849018262197a3ffc33b19fd1ff60e98ce88d2f079c34b47fb806a33123eac521190105e622481788fa733b411d824113a91f46028855b04b11f2624a83aa8deb0af413446f3980e044a176c5c705d91ba6125851b04a11b9e02d805705751b862b58c5311e51b4600d800d0186065404546af82c6127a34cc4f709de1532219c04b071504be00a812f08651a3e02381ca8ccb0ffc20184010f91197e10d83008c6b077405281ca8c5f112c2288ae8872318bc1c88a43072a2922317c391147d084e294821287230e44535839314a10e461cb839114a9182e05481ca8c0b18141e583b5174d18165d183b91741180e164809b081e240426e406580ca125c1d545ff80b609ba187c1db061e020403d85f9964e053a2f7c1d907f633ca2f1c1d3030905e601581788b930e4c655458f805630c40fd457d8a3e090c10443f187e221a22b1c4ed041115662a485b08aaf21d41fa886a82fb05f42f381788aa3090c63f454b9a2207ea295c02f1a6d141602d826c89c7066460044db85e60b820f5c1eb0a0a34ba255c4a7124910a606e810a877732bc2c7438381ba0b921bac5151aa105e62cb8179186d0dbe0eb8cc10643326c2ea42d9853e0a4a156c45f06e10a5e01d83748527147c639420b8072119c0884179981a16ca012c02502f21fec25f87fc82f312ac25987fe82ef00dc105417381aa1362079cc6f01e503566578590813f00242748c1e80a70374645404396e22a6a01fc04d0de500a626784b70b56136c64d85d2804b1f443ea87d2800f10742ff8043000e00ec01c899f01a6165c21e8025001600fc4e783ab091a109c3458619005100fe01d8320805330dc0bd8602800f010c2ff8597083a10f401281e70a26027c06a817905260b4c014800704fe1a5c319863b0c72190434186170d72109c61b85b302e605ec2ee85ef0dd21b84332865d1906124a014c597087a009400580290ac618cc0bd8683084e12341d5845f077a297a003c025013e17fc289841d087a03540bc81e70b2e0d6414b86970d4a18cc31d86390d06185c35c8427084a30dc2d985b109a2047c0bb817302f617742e285ef0dce1ba4348866508ee124c0298007007e06f422f893e852f0a4c012809f0bfe144c20e843d01aa05e402180350072002c13982d9052e185c61b85f904de0c9c22f8c98852f144c31d86d1085228f2149c025013e17fc20e80d500160a4c14b82ad05b30a5c1b742ad88be29e2149c0250a2610f40bc81e70b2e1a5c35286330c7618e431f864d0d06185c35c8427084a30dc2d985b109a2047c0bb817302f617742e2829305b20b5c1a38309185a04fc30d86530cba1a3c30386a919e2339c23b82ad0a5608cc02082128527117c50f40d5813e17fc28980430b2e107421e8039004a002c06a8289134903560fe86330d06109c24683ab1362123c037409f808617fc20e800b0072165c06980d7134e144c012809f03fa18e435c843d0a2616cc4dd85e300dd027e139829304fe26ac21489a2808717fc20e803901aa010c06989b1077601be22f89b6808710742ff80d50b2e10f401d8039004a0024021899f1362079c2898053013e18cc037409f89e6155c1ac86830c6217ec21284710706138a037c0291375010e20e85ff01aa00ec03785ff083a010c0f685570b2e10f401283590a2605e404f80290ac63554319863902ee193434186310d720b6416b8427084a16cc2d885e102460c24268813f0b92334430d409f8bfe144c20e804303da155c2cb843d004a0d642be86970d4a18cc31d86390c9a1a0c31886170d720b5c2128c370b620c2404f81770a4e30b2021c6050ab2144c01d80430a96035427985570b2e10f403b802506b21a2c3178425013e149c1c1860b03f608b42a88a7c8c1718cc2fd805314c5027e00484f308e20e3c06a8a4f0776027a302c5590076010c2a5863d0d2e15f61448a168ab300ec06a806e8a97079c4eb404381aa00ec02181e700df0c844e740438a1a155c2cb8359008601bc3184043808600942868d6109f600ec0068633042227044e2855913910c861dd860284230a5c34b406f804a03542798597087a00ec00483590d061094238838f00de17ec1c18a4f0a96027e22f8a5280df014c4e7806f0ac5010e012850d1ac2155c2cb843d06b207ac142809f008618c204fc28503d6))) (q (q (ReplayFast.packedGroup 6 0x2b4e2a18854959b04a40a74ab784962aae298854c9553150c2ea401789f2005a54acacd16ce2e2c2288ad290df0bcc07543f78aee0fda436c86f0a8621b2493cb8316d2111c56a40fb881635fa07ac0fb000203d20b9c1d302e520a64918927096620a20bcc51302f12a262868c3a930303844c0433985920ce212bc2c304ad09fe13c827e85db0c2417646518a662bd21d8c1ed0ca1046608e811885032aac1d883c107920ebc554427f95120a0454a827f15450ec655b83b107862ef255bcaaf075a2ada48bc865080a218a37bc40110e90fb620083ff07da245a2abcb650dee2e1a1f8c557080a0fc2566cb6d15ae112c5664b6d889e11345b64d6d94a60c02697c0a7018928b65168d88938b03344cf8a531ad91f364e284d885032a241408a9481e3074c07887cc846729f44eb823313dd247e2a48547123d29d6225843f14e92c964c2823313312a465938c9e945b34bc54845d986ea145401785d8937f1444592405580aa27544df8239138d015602a823f046227b202ac055145930d662b83ad0782298a02ac23313bd010602081e900aa30d24dacd8f135a26d422289bc9b1f363c228844714e9363e52684491489363614086a49b1328546c489c29b17285411f89c296cb2e1c224845116c935360068d4c9b1308cc4ee4d878b2e16ca6c2ca1713860a044f94b3196fa0a045984d83897a19660e986589b03319c2444c6f941e28541cb8a0897ff355408d80cb0c16011a5b0ca1514160e4c5044b5f8916120c095847e83f7143c0fd4b2f83a6360255fcc6f05162afc1448c6e95ff2bfc5974b3595fa2cd41408b8c966f0ebc1e08b6095ff2ffc59b827d15fd2cbe5978b5f05022be23b0c1d30ec1358e6b1814e9a23122c68884889b0310142b782b09aff137c2a180d49afb150c2c84ad188fe1222175c5c705d51bde37b8ad087770eec26c4181839e060255ac1c10392031a216c48b085a122236bc3d50cf61a72331c7fd0cc606ca217c167085d0f362d584b71155039e55a80e70dae0f441e68bbc9af711ec09b4d7988c6122a0e6c65d0399348e0ec84de92531b2c2f54389914e0b2447b43879a82357a027c041070d00761c4804e801f003c00e808a9057162408a46798012348a0abc4bf02ad0e6e33c839a895712ac4158928895720ac2554d7781be04326bac56b17f910be21784a29ae715ac6324d719ae216242c28a6c9ae329ac2c38a7c885f128421784cc9adf029402749038b8a171c4814d6d8c16104a529c1c114a5162e2b5858a9aab07046aa4d6b83e607bc1514d698ad633a26b3c84310251f062a18a7680af016402b81ca8f231e443e04047808e0e324e0c9c104ea0a2c5004cb380c6072a177c5c705dd326e0c38090823706fc08d4bbb81960934052822a954b037c0854a8b8b5620623e6c4b919651e8e25d8cc08f3712fc5dd893e8f2b0c242c5478f8066309a2f1ca8b15490bbe0e984d90d3e1a7432a862505de06d42f146fb8612326a190c4df0b8a0c82166c6fb059e1ca20a0c79b059a05021fac78f0f29060e3e682cd059e1e8a00bc0170719028605083f5030535960f881ef049504c617f82fd0262089a6aac1c90195326e0eb84df193635526b1c12b090535860eb80289abf00c40854d5b83e207d417e4d599936175a6abc011003e02426aaccdf04ca27622f0c5e102b612421fbc3f7013a060a58cc5430a9220e2578cb1915e135460b181a29a8b12ec26b4d378902213a5a1c05f04d92c661458b188307048c0c14b19968609d458c45cb8b5621321bec3911091055e0ab8d0683070df42e5818288571224215848a9a5f08f411789ec8b1f034c2c74d1188ae11fa5e7c88d110a0fd4441442b8856319a405c4bb03ae202a5d0c3911742093254bc5210a3e2f3a135c26b04f32a5c13c4ce799ce0252659ccb309b133fe09a830290f3128c22a84cc9017055c2f847958f2a202a3e6c87905961f32650cca109b1203e16182cf0f511e5640782cb0f292eee5ec8cc0906b23dc5dd88ba8b17150c2c54791906a0b343c84cfd881633f21edc2cf0f61060e0c183da99fb075c6744cf394d608f44e842ed823a0bb266fc1d719bd32e62a1811491a732e44694cef8b8e0c242ea4ce9938a137a673cbbb10fd306660c848a8bf313c427785f8870f14b41c34ce194c20ed4524803506e60ee422f8a768d6b04d418046378d6a18da657c65305dd0ca6072832883f300ac0fc4141995e1e6a09ec141035e04f2668c79b195e1e6c16682d10f491e6e3cd8854995f223c16587ba8f3720b416787988f2320bc167879a8f1f1e3c16687908f1f1e3c16788009933326416787a0995711c42444ca58916122422a847e95df09ec5774c99812a1e3418487ac8f43025445d83090fe91e763d0879d191b0fe43cf4c8b809208a2543ca2d046e277a11ac235137d09e654382789907117c1b94c2d80b230b23cbc05d01190b0616082cf05860b343cb4c6f96320a4454748af914a0b0c46b42bf98de219415f88ae98df0b0c166884098d705b419a49158ae2245257ac04d044d2a464df823713a9155e2ab88648db3171c36c855484f32bd413c8a90950f0a4413d8a8695e32c6413d8af09383275c13d89c09087171c01447ab82da058c1a242c185821e8415f87aa85830b04165884298a7012c23e838e86530ca417247c190ca) (ReplayFast.packedGroup 6 0x6f408b812305961d443de875a837b0d2430381bd0c4619843a5876b0dd60d2457982a906a6177c19d818503661ffc16a8751012a171c58f86f10dda15ec221408986920744315811702460222165c35d06c211fc3c0408986ba0d8423f875680e71ccc3808171003e004404480730ebe0b3c551856d0ed5010e380840715e6215c02186c319662d141ad836109fe13bc2dc846f059600841718c0b09ee0d7c166832307e610543ad869917421de41f7877687e70a6c6968c0f05790c8e1508d2d05710b36277801f09fa004460e826f0e662f5c57f42cb86b60d7c5de404390ae2bcc1ae836100860974165871d0e521cbc390871b0e4a1cac26a809d0aee17bc2ee834702b6076434d86a30d5a181c2e2811708fe1c7a165c85706be105416582cd0f061df41f78786859b0b441f9832285970d7c3bf878507de1e22021c0430e721e2c0c1856f091d010e42b82cd06b60d7c3878737059632b4021470f90ae0b34168856b091f0d6c1af8b7517120ecc5b542cd86be0d84394872f0e421c3c166856d16ea2e142478b8899672d140ef835109fe13bc1ad835f06c216e45de846e97af0b3c3af4b458eaa215c579835b06be10541f984ad17d62efc1da8bd6880f007c008808b19650fce20383f30ef52c7e19d8d0695eb076405f860d0d422bd2579c35d06be32ba13ec27d15e62c7a13ec27d052a2d1242bc16310ad12b626084ad0f0932ce1ad835f01cd32be05983e8995b007c008808c877710142b583ba8caf075c37c865705d931ee58088209563076c5584c79855a0aea632c1db1aa11996332891698a30d0c15341af8b8e06ba1cdc54307352f2e2a4839a978312fc0e98c64967704741848c5095d7213416887b48b1320842c44ac589d634e2435c86b07f621d2557c1c30575162661282b88b0f0d0c648425991ee101c3dd42138426162457542139782161c5e5400384f60aac2ad821300060962554c1991abd10be21784ca954f02a405183a8937f1b9c048497d854e016c150425b85361412002c31d000a096a295c5150a551af605382bc883b10741b9458d8d7a16324bcc1e315990a165cf8285154d25de1ee843287af0eac1eb897580f2164c1d3406180c20f7c1d3496b89ea13b42a6441b88362d7a4b2cd5307ba307c004800b1a560e324afc4950871257610a82bc92b71714554494d862e340a0e6c4c3030a188c0e682a0830b055419d818492470a7c662492189f610e2313c1b302aa198c33083eb0c4e0324034893e91bb301c0888113028a32b2324c1dd034915a62d485690bd5124e26c864909251ef61fd87fc8d0331dc6214285850a2cea134c26900bf017c65942318462281206ac2c90af22bd420780d48b97172c42c43c7878e0f14557455989f213c42a6420f8782083a2a7c509137d152e27c84f10a9d0f0e27983bf89d61532085c01b0016042a107c3630dba0f0c1df8ac4835f1524183820f13b228fc36981af195d1486289854b1b0d0f8e06984490b2e109a1bcc03501150ab632880b30a6505ae25f81d31155059e0b5816680ef237403b82ad08ca118449142ad80ee1a041f183eb055a159c2db894d092a120c2ac8920855b248c34083eb0f7a01dc28e83790a420ab24a5c1e506a11a0626884cf121e13442678680921b145c2a643e3899e0f8c2688681121d0f8e03b83e3121a346c491490d80ee119449143e380ee118426984cf121a01dc2cf83eb12420f8c1f284970ab31564266492192960f9a2acc55903b6122a0fbc1f70056034463c490d921a2482156c2ad12f9254e0b68330921b1004486492392460efc6cb494d80ee14744a68977075a25aa4a6c3af0782259a0b3c16700450f8e0e383e309451b6618486d89297072423f494982da128a46ec4cf09aa2372491cd9512d1244605483e6920f144463d46818802248a2acc47d07c6072a21ac4cf120d05e623c8455092a1f2427d843480ef364c0bc894500ee15646c94521878a0f2429083768ab30f141e48c1f0a4300d44a4446d806a0174045439580660222156c3c7129905e61568077928e364c0bc894500ee14644a14077872a13a403b858306e6002449b8d21127901de290850300ee0dcc2368c830ab1160e22b893c8ab310f42cb86670d161a0c31e86c9078a156423389508ab300ac2ac446d99060f144ac417982f21a042c1846c8d03257c2c4846d899e2442208c3e3008d05e66c9851902f2252c28c83c912fd05e66c985210a32256c4bf84eb128e10440b883c5075e25ec4ba8d1d0336067c4bc895312ca17940bc44119b2600d4290851912b625fc4a384d5099e25742c3828b1b32022c05a84110d0218f434b8953078a25ec2368c869b3301741d789749b2f0f144b54d95878225f263dc44506aa31ec333c4d109a6165c21045598ab2199a6c9c935078225121c2c4d509a60e126c8c4d109a6034c211403b8076148460e45738bca14342b9407980ce01e2299c04d0a65352e0068d4a9b1f302411545338a660e324e6c9d513960e4c4e64d8991b630ec4674d7f8ed630ec3aa4d7d857602bc1144c3b8b5602525dec19901cd2e1e298822897070404084836c96db35f42fb85d4827f075409f4b65881e2bd434f86a10daa1b042e885f70b212bd60ec840f09bd21b628c837690c321b44304ad7807e0af20afc10301fa0db40e5815f19c5)) (q (ReplayFast.packedGroup 6 0x76c05381cb02ba085c15e473d830e29521c6c04b07191ce620788688a23144469d4737853631da0f5c59703d516f627a85bc8e6b06743b347338012089a254c257097e12a440d42f385e60c62398c88b111a12a444940bd8d42183405e472584ae23ea385c0091a851bf614e8193184d193628d8724800b166428685e50ab616cc36486410c9a0012347c0dd1551180e6228948898712ec25788ee84af130c40e400f8ed2003c27e86fd05921d72007c6fd001e100c3a6400f941e0fac37e875d09fa003c347870b0c061cc412b87488c070d04277400f8c06003a17dc1f503e20c5417d40bd83b202f21f9c4bd07e51a3e19c84fc8097012c347406780ce157c136472f81662b5a395c0b100450f360ec83cc8e5301ec04086f88b1b13140b1858c8e4f021c03f86ec8cdb103c0ec866c87fb0ff464647258492318a390c0d3084d1c7e0e58c0902521be438ec6e70455016602c8c9a8777177425486a90d3633020b3c4bb0775004600881668e3700445c14175802205d20aec01102b9057e008815e835b00440d641b1802206c2187c011061d16fe00885be8e2f0044680426180220982387c01119c51c3600888f88e0f004466e46b180221ac2381c01118b51c060088c148df3004459346ed8022305a011c01100451406008850085132a4c144828b158d0ec606885990761055e0e981568dd7074c3cd42cb83c60b2a107c3eb041d08c611782308a9f14542a746e1862625e236cc4651a3501de03b893a86db004415484fd06d907b60e98ca0823307b408c469986c630d233ec2730f21050613981408cc312ec370455586121552316c0211385186e5988afa8c070d0c27745b781520f922c6c1db020a0692277c4ef0e621d7427e81ef03e60b0c57f457f8b1a23aa296c1ef03e214b22aec1df19f514b62a58a2c89ff07bc0f88a2c89fb342439e44f7964a260a1d0c5df095e0e84661400f801e35aa277c1ef03e60a82256c011019a329c0528cdc86d7074c37c436980222a421b0c479007d0d7e2b787f486bb066c02e8cd486b7244c41284b3121d03ce01680f286a71c9c2b5872c86372de45bf8acf0d4a2bea079c0f306a90c3609a8ca4814328c41c98a3a808715fc05040418536094a010c23113b9007e23a81b518e900662e3866080231d7c00c8011003e0d841af8949061a131a00fc36106be2524316830d09fe13bc2db84ad06b60d845c58b81088a2d9a008c62d0022025418684ff09de0d7c1b080210b8a171c0208949095a16dc02184c7003d01061ae83610ee2319c3b64021812a18b418684ff09de0d7c1b085b70032252425684c7003e1e2420284d70d3e1b5401085851afe1742010c35b06c2180a00fc5ab1ae9006627f84ef061a16dc04a862d00221dcc3ba84bb0b5615ac1b48bfc802318b43b584ff09de0c342db831b012a008400c801f09fa0d4c1ad84f706ba0d7c1b085ab098219f4173801104e208ac020830d06d3186c263404197be2fdc5e48bd3172e2d1c595859d01ae0da41b5852d0aba010233ec35d06c2319c18684828cc30c246b046058c0a2ea45d283b3176918b618687548c370d7c1b084a30ace126a301cbf5178e11145fe452783ae2962284c5090422149c31643ef860a2f721ecc419072105ce2bc8172864732c4660430d861a1daa021c35d06c21714021430d812a186c19184810eae1d3c3ad830d07de180c38683d907fe351434f86d50baa152418b87168c0712fc0e98cc10d3e1b544ad875e87df12043ab84d30eb61a6418683ef060a0f6438684bf03a6330434d86610d510f663a7835d06be076c08286030eb20ffc6a2869b0cfa0f643a882f107d1186e00887410e0e02543ad861b09111a661af83610bbe1a6230dc4cf061a0fbc1ae835f06c2319c3a3861b0cc21aa468686998bba1d2c4a487588cc315e43af461b8c362cea186c35d06c217142e3830c8c4f0c2c04a462383ae1e8a304c0a712b9180e26288568bdf150c36c45b98676328a021c5c7008515ee494869c891f104c20c840781520fa21fdc2a705460cfc13843f380ea180a1f7c34b064700443a0430d8e8e319c3ab407386920c32021c76f18ce1e02008c0430022029c0f2807304ba332412a870d0ed61d2c3ad833b0c4d0b2e1898123064e0d42039cd571885004602184ef002201cc361820905960b360428c50859701cc36181dd014e006400f84fd09ee0af4664826f068202246ae835080e713fc010801f09fa0b8c36f808904de3322021c04300e61c043af8af30ea20ff4252876b012a171c1658733059e15b420b8b7c85972bcc3a8857709aa09743a5875b1a1a1a6c26e40898682302a039c0730086022438682cb0e8e0c4c38342cb8b0e13bc0088c1d09fe008400f84fd1922067c1a0826f05ca09fc39a81230e0506f6172812281131c04579835d06c21d1c63386c30ea21d5c38b8095023e0c2c3ad83fb16b101ce021870100e6097404481bd0e8e2bcc1ae836118ce1b0c0e887510e961d5c38b809509aa02741a38155023e0c2c30441bd811201cc12e870115e61dac3a5811d06920744252815506761d4426a809d0c0e188c68240898e022bcc044809d0ea10226039825d0e021294044870709fe0084172874702470c4c09482fe81132bcc091825d011205543a54123899e13543bd408984ba074457980890d4e) (q (ReplayFast.packedGroup 6 0x10ec17f832713811bae2978091082601741f446819aaa087233fc51b19e919f65a182788b47051410e44fd8dd23204125443b8a62363a216c14107eb00c402c43e5807609dc1edc51b19010a2e536828b13a10cd6071843a82eb01ec0ba42d9885a1c5a160c6ed039509d61608b3904ea2c0a160c28b15dd087602b8090834730e401f414d829a052c0d1403b8076087c10e828d933e0794529860b0826033210fc80f188d087601d827704e60a3410e82c1069e00cc16c8c2d011e352c527808d03be066402e87d51902015c37084ed026a12841ed421d851a00ec13b827303ca087c0f7803305b21f5463b8c8116e21d6c10e84eb0436141419a834100f6067c0cc870102821bbc2d18d7108de26d4472433596e202441a2805713020cd210fc28d069e00ec3c487d3043d0d3e1888252851b0a3401d827704e61f5465f84eb0a0a2702165c47d02810afe4138828851b09cc15f803304ee0b2c61689a3011e02340ef805719020a3427483e508fa0b3e025838e859709dc13982bf00662dc463b81e5007632042748d8f04a20c5c165814109d6141462983e5115d0b2e64084ed04e600cc5b881e503de355406580570e2e02441a0819905c21e6a15fc03b0f160afc3c88651145a087a161cc090445087e41f82c310a9060e1d380e68127070c0494141818603040e54093968613cc6c7403b828200ec0c1867d057205042c9803b04e614cc0494183828200ec13986811381024e4e0809307c9057e022822882830aa427e827704e6060c0f1814105961b84094821f02be0d120a0c2cf0076050401d82730306029c15e8b010d0209dc02d871b03c60d141338035069a1e443e988488307060c167cc43007605020cac04b0715060e01d8277066e09cc03487590e1e323c33e81950ed2105c3c88821016600fc1a681350fa60b3c1a781cb030605440c586eb07e9065613b803b0e1e09cc02d8c8f0cfe20843b581948cff1d641398277043e016c387803b191e0aa427e82b5044219fc01a8c270dfa1dca33fc27304ee0d3401d867d032a1e4433f803f064e30e2387c75900b600ec15484fd04ee09cc05381e5057a087c1a682210eee1c3c1a2477781021dca3acc03b0eb205020cac03b0cfa065414587c314d91d6635e8277007609cc15a8b010eee323c3ac80350f2219f23accc270dfa1d623bbc27304ee00ec15a81e50eb21a0458083190fa60d1419581cb191613a465f879110911d661a0818b0bfe072c2798c8a8e370aa427e818b01021e02387c3270eed0f6e21d8782879b35346af42cf8f3e0b3c43a4395917e0c243fc428583b20f342f9802884f702543fc8af7117d00ee3c5803b072a3324361882503be094410b82bb04f60a141788290850b09cc15d80ab055213f40bb871b0e1e0f6c64c828484f70aec0558277006632040cc85f9193228bc13d89f487cb1dec13d877c872b00ec3c586c3104a094410b8cc904e6164c15484fd04ee0aec0e380ab072a0d1419a8c45052214cc178870d16bd00ee139878b0f1e09dc1a0803b0f0a324c36182a909fa310c3c48251042e0ad4148828d0eb20f9401f87f08f1f1e2412882730f161b0c3c488570f1e086401d888b0522078c0a78c5307b20a32445c2730f160ad413b8037113a222a148cc990521215e1398856913b078c1338344911700dc1a78a5490d3043c0f186f290af310c01989be852326241488a2e905700cc4d147858f0a3202412c2430571206e4dc89ad072626ba133c2a909fa099c19586f903951fc61f484168f7b105c3e18abe851316ec1ed82888f4702cc15a84170f862bc2343c687007d1e6e21680ea8f232734145877c8f17094c3c4c34d04ed1e1e46d88d711a623323c2c4eb0bfd1e0e23784848eff038c2d2477581c611ba1edc3db0f6a0b3c47243db987623fc16787be851b0f6c46b42879056337a13bc28d050e09cc13b8c770ee90a36143827304ee31dc14642778efe09dc3ba477f84ee0a323bbcc39091109de139828718e613ac3bf850504ee1dda3bfc273050e00cc373877f01191e0637c87568eff0a1c35e824312951df653e8a4b0726295a3bdc9f913f60e4c4ff4779885a2b42050c0a114650f961f2853307210a3e614835084ef09dc1478a008eef28f413d89f68eeb28f4148898a851b0a3c14644c9894613223b9c22902ba1dc638081ca872f071c0e181a4832b27444e5839713a906360ca818d03951dbe0ed86868edb08f451d476b806a02323b4c03513450a1e1438769051e275a3b4c287139115fe1158d8f02c22af2143c28b050e28f2254cd2704990d7e02b808c82e7037401140258f4202540b9802509520c2445f417386be0c2445088b910260b0c0b9435f8fca0d7c3fc87f1058615e42bf475f8022127a070c0e1026d17a62f485e717e5172628985c88ebb03ac19982e08c6b03840e5461b95e2186a1f6c3ed120a235a1d6c6351579054e0a98b3716ea0eb45b5412d825a03aa063c717018d1d060ee80a70e820312178c1c305e11d6e188894b04961ba46408d6c8eb304ac0ed815f029d1d5e0f080a7039505ee013817b186d1d5619681ca8ea3145464b474f98f219423a6c6f30e97061c0e5461f99de187c59d45d78a8a0c2c2eb416b8bbe0cec0b547498e92227444c47498ade24521d3c49f074d1d1e18287d31b151d06040807b0df2) (ReplayFast.packedGroup 6 0xad410b825f0f0521e60618637028121d66af838701b2036c0a0486b849a0c54693485d8152104a42bc5930a660ae2415c1c703860682414ccf3141d1cae1b682ba8d5b1c5c66b43df8ca2088c02283e8852315e435640ad815a1caa140c2910501019603283de904f2a8446c45138e020c0a285c54f0a26142c5e6444194ea29142208a4c904b151462a480f97ca2fb42228bbe9013130c47d480782c612723f8c54519c90f1e40f88ff0676231a12cc3c704b11f9e0828c94831f063c266435f83220d7a35fc095111a21fc37d87da8b97172c04a45d18d7e17423f1cb5516a20f3c54c47bd88d234622d9c3e1071915ee2b885b285cb003417243df87be072a099c57b19810076099801c8f47261c1e78a16816327bc1558a00803b02c400e475588c61332070c0e10ea9012e08081870096008a3d0c05701151e7e42988591006198c423479d80120e3a316c547113d15b6432856d10cd10ce29984328b6b18d417142cf833213bc394423b8a5e0b3a010cb87004108d666c836a804318b411d8021046910ce35a8433060116be29589c282df004c0b78c088a3b16d427085ae88d7147423546279092189c3f547918af233f2158c5790561039607283328f1f18d417246dd8ade223a1e3c409080a1ee219ac4610999083e265833508dd065e36e820f078e2f1c1e48aac831f065c0c781ca8def0ffc37b478b87fe23da008c01109451e260c9818b03951e162748ca88c5f02543178095108a0c243ec43538116161c046413786a604da3c1c6350045055e423815710a51e063fc87cf0cc61fa23bdc8db1182198c40b462f861618ba3bac82f1136151444c47738f9213ec4af463581ca18d2399c0950a9221242a288d68a93152456942998ade2152147c299051d113656e844d0e6510de24a843682af21640ab88028edb2bac47242c5858a21543cc82c9107d0b163b682c505a222a23b6c7bb058e1ea23b5c32705c918be18387e6889b2b74317844d17f502264a9808909951da663d89e685cf0cb469f82e68eb7126423747598b26324c657416b90ce2174431816b10091d1e03c89531a611ce6012887d112220ba1fec79d10d61e741fe87388e672f342278bc48e5b009459a456f8ade2a7a38dc07b0e35024e15a80928e4b00945974723804a2bfa130cd0904c10e0e01b83828e330a6c415470f892a117427583ab003613b421c439b88160e6a384c62710a906c60fa81b08463168411846fd8eda27222b1c2ff1ab61c02138c2a3064e09c21c1c56307050c9e1518327054d1bce215816e835b356c0d646eb98420a5c12946879b06205a1b7c5c706dd19fe27787168cfb2a1c502412f85be04bc17046378022008c2658774876f0edc4c883b513350ede1e783b714c508be1178a128beb21e426545e399a619c2258c6fb1129055e19d815688f71f6c673888c847700844e342318b3e03aa010c021046208ec4ef42279812089a1f2c5e514dd0f6e03d808100450efe1d78a40845f27ac11789d2875312ec3f1435b8c6e07f2195c14f0e522ad2194ccff0ca2319a177c01109390a4625384bd100d0a2e54a884c8087010c424428998de2122140c8710962202213cc74719d909de01886f284eb0c342444205840a080c274873284df0ea414042678a3a307a021c84f108a20fc42980431095027e112809f044509160128d84843f209c1ad403b904e1c92012c03b0aa6009410f803b048a091c4108249082e1f0c14542458522078c122827504f2087c12582b5007614c4012827704e60f0c3de854d0a3209bc1338289020e00f2137c2b5192609bc1f480630d0d0a461228275004a178c10f86c3193109d61228025049609dc13982750682023a13ac273043e009401d83c30f4617fc15d424584e6087c012803b04ee146c1228cf5057a0bc436184fd052109b60e28acd0875087e012821e84d710ec12541378e321cb439181570e11009601d80250aa5016638b8ca6804b00ec139802500b2310c09b8cd7078619fc33e4137807609cc02c8c43004a09dc09b83410cfe00ec13983c304d504de0f280591886009401d8273078619fc13c826d1686002c52a4059804a00ec13b8273006206641ed8137062e359412582ef04ea051402c814085df029c44e8cc884eb0794653811b0e2e10ec06e8122826f09dc012819904e60f32012c28d04e60794116803b04ee01a40128139062e1b846b282f1029e07141878ca702560fac241843d082604dc1228531087600fc2a68cc907d2140c1a28327073e08642b789bb13ae30bc0688a20843323dc47f881f06d612fc2b886d6826f1ba4125854d00661baa012c78904e600ec13b802519921af410c813706820efc2ff41378076009436182730d7a2ee461083eb04ee079410b8219041a332405380690a6e0cdc1a2832b0396353409b854d18a611ec209848b0a2e0fa4237839f094a025413a83290fe61f3c17787e68653045445c88bf117630c42b68ce484eb02543d0839504ea15b43f987cf0dae23ca13ac03b0a6e09dc19b8115072a22e440988b30ada2f042fa8cfc804b09dc13983e5004a0d0413a402587ca09cc01282759a2e2702012c27700760f94125853103ca09cc37e83eb0a9a0f0c24484ed0a0a09d4012813518720ca40a04025807614dc13b8337087605b401246fd84ee079401d811b1aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x5340a5812500b20a8420980c1062e154c240807d09de020c37c8273087a078409c80a10e5e2c040318a2d0aa61ccc0fb40b1816223ac5a48b2d09ae0aac45340b18a8602c4454413795962be45ab87511695016602c814b024a252a02cc12509de053402c8033183a13a409b8c9f06d2314c02e88d31aa904de0a6831718ed0166092894b00b2154c24081e1026e0584103811b05860ac4516856d105d058618283eb0e66235440b81d302c104de02c81470aa6010c240812503c204dc0e2c11b032a0e4209bc3050aa60fac399809501d628b453e8b01139a028414a86dc80b3120409281e1062e071402c82f103c2092c1298ca704da25ac20985b50eb104960a68137053e0d3419f81250aa6086613c816f90aa21642b58156824b049409b833f11b2053414e834d199211a4231810718360a7c0f080ff066e01a4021843d045a094c6b284fd087612b4383816f02a20fac24682190d0e235210cc21904af095c2954219948e29ec1b38a1f13a629c469486891a8d04de0928107029a07842d14125869a0cdc0a68c9f024a049c10c833f0e0e35942ac84ff026d08661a681c505e207840a682190066323c60e84fd09d21c7a10cc34d038a327c17881e10902010c10c8553019609e42a9884906360a643be4219869a071417881e109020534034805901960fac469839f043215bc2508025142d1286449888d101a24a436b836a843308644474321820e0872158c317029a010c0f0814711de06540a087570c160e441618739145a218c42f8841100a21941fc81d305610c6e629897709ea1e142fa84a1041d0b864d48775163218b213ec841100a2194431885b105d093e0f786ac847709340f886ac82c3025419088d0829b07844e240eb90a6200c4c6884e808703ac0a6807b0102041402181e10bf232fa02ac1f100aa1c4a075c161029a078402180eb024e049438384f1197d05860a681e1008603ac6aa87fb197e13a462988d2829b07840218a5301d7119c0a74059847600fc12740438086041423281e102720534042805903ea1ca42408457184232fc14b84e909d613b407580a7015203040238b4307da186c18d8cf30d4a0c54126857f05c103ae558878e80b3010c0a68085020a119421e81e108be051c22b8cbf052e13ac27886f700b206942c68161098617fc51c894904fa220c1ff888c80b302040c580eb00b11bde021814d197e13ac14b8147010a0c141f580c1156217fc3c4858d0e461cc404a888f111a220c26b85430ade33920a6c04308be267c0a640438296010a295c823097a23ea04fcc031926126a021c297013e033401a811b03c2081c0658457028e010c1168553145a07c4161886f0e2d010e04f81e10902032c054820706260c5c02143ad8dee245a04fc45709020c1423281e102720fac295822d0aa631fc1898a2d106223f41398413013e09742c9829d012a1ccc53e83ad078e15ac47d882311da26362e28a9a9063267c62182c28a5712041828313062e0fac04a88030e66214c0e9852a8d4b26a441886a493072fbc5f88be7162e2b946c68b4091fb1fec65f80c109d2104c55e88fc875b0eb45db486790ca15ac433485b8af21c92396c7330e5a20b2031c1cb0c6a018a072c5b516860392352cbd517a22b7c3528b0c83ef2c1c5c981f715b514ae26f83210d3e216c36a89d884272ba42958212800b2d6c5c58b89169a0014599497983360e1a4afc03304110efe1df8a4a81e72f0c0798ae692bb27cc5038a19000a280a47aca3d11ea256e1da8a3492932eb45f68beb172a001459f491b94ee08dc4f548f5949a292c50d8a31000a27e2471ca4b14820ef44c647df842a20821d4c3a90fbd1f1e6a587c68b5f16bc504435f811e00c41af449d874e1272404c0950fb6223466f887e8987130c40447cb975e1fca3e3c03102211f160ea80ba8987130c25388f48eef1ddc3e284af0f95095e25d82568d63040435841b3812a06cc17547778976129c3e344b5896a238c26088fa896b12d425d88e6875b2b6c58386a5176508fe53b823f13a505a616d816885cf129c25d891a85070eb43854003846e000a031c06305cd001614180048127071c049417383ea05ca31bc1bf0c6d1d360ee87768e3f07c438f43bb89a20eea39ec0310e9914260df873c86af0d5c284493b955e0d42494c893101a12fc44649158212040401140e585c603941704913804a294444747599116254c3ac490f862a2b32485c4451b0d11062208c6c9123097c44849098c6a0b7a482c54314d50f7e5808caf07bd179e5bf85e716f505a60b48022914b116c6c0454f8f62235c16488a48a17142c2a78b0b0a0e2c221f3c0ad07cd240e12f82b68a232da456a8b8f0a222d3a47cc9090a8a242a23ec47d09110656305819486df150c1b748f3803a12221c5c7f50f1a0b243f240b389aa333a057cad7015e02cc1c5404b8322012a477c3170aa523ae34f86d519ca240c2ea46038c060b82469c0c116c522be1888d8f0499227e1998d0a913b204c3e78cdf10390ade1b682b69123085c0114781846e27c218ec8d50fd6025466f88b285d722c43f48cdf118906ce0d9881d067623ea0d9c09509ae06cc34f869b063a195432e82eb04f61ffc40944a9862212a205ec0bd09ad06ce26b87810d36337c32e88bf102606cc458488b8b2601e4657478383e6) (ReplayFast.packedGroup 6 0x79416c80ca80b3015c14687d5053e00cc0f780170182030c021846f01c60c445b88059028203a603d86ed002e122202ccabd1af6087202bc28d190213b414f8033033e0d140f283110d0203042da809100b631ac2654055802e0254447888d10fe0dbc3ed40438916005e02b804303c20534040814f00ae053402a801700f602041b48d650a950156477801780aa015c02181e101d20164093810301fa089400b412780ae325410784f918a50166074805500ae010c0f08059020603f40a18213002f318400b80c680b3049c074805500b2015c0428c7703c2032c1038bff055a13cc51685050e59016602c84ef00ae049c07480550e82015c04281e117fe34f4435405983c2015c09380e9028e021402a80430272062c3c4871b0c1606541c6847909d213cc02c83ed18e6141430d898302de0b82074c05500ae010c0f08127010203a410c814f81fa0892074c14b008616ec0a78057024e021418b80550086321c1c8808109de010c0f081390196081c46787170e72155c07487330a21053e02b8127010a0c5c02a8043190e0e440cf871b0e722a544674127819a01560b0814f0476015c09380c1010a01ec040804303c231dc02a82cf0e79015602a8368829f051c11d8057018206340a5823b0086321c18b814e847f236c2b588d68477015c42e898e844b0b3c109421985e2329a109c73d09c619fa107c05703c20caa093c0571aca094c187803701fa083c109812707b5083e02b80fd0206083c2168213849e08ea107c057010a35ac356416f814e21aa0a9c33104d104a61db88e2824b0fb4534405782de049402b81290aa6054c13c81c5853e340a0b7c12902a6015c4a5833f02dd049609280cc835f16ac42c4125824a054e0a98161808616ea0a9c057029a058414d829f03de010c643808302a604a42a9814703c2120c0e5860b0282257c38b84e909d60ccc5ff8aa7072206bc40b8d0b0f0d06be21884a282c3054c0a381e10c161d5c0948553060a0c4c1618a2d012a21544258859108a21241f885770b15054e02181530252154c0a58567029d054e0e3804303c2321c062414f826e1ccc22641378aa604dc47288e70ad629f2094c1530152029c05280a30392071c02b804303c20c5c0a78483025200dc60d816104a219c45af41618a662d7a094c25302520f0c61c80dd180209c20a9c05719ae020c0a9855900fa0c5c1b4804310d1054e02b815319ae057614f894c82a70c5c129413790c2247c47c412984d6094a02bc129029a31dc02b894b066e04a40a680430aa6321c13c8d4d026e20ec4198801107220dc41e85ab0cc104de2668025180216ec1454057829a07840a380570066087202bc1290aa6015c08d81e1040e04a418982c3026e28b4416413783c2015c08d8207028e04a40a6821d006a04dc18982c3145a009414441378252154a02bc129029a31dc09b814d028e05040f08057062604a40218abd0aa6104c4168153145904de0a681470282078402b83130252052c0218abd043a00d42a98413026e054e58083df07ae12645af413789060094516882104fa2d8423c884d0e66249a094c14d0086078418b81290196353c1784129862e04960a680c10086078413b8d6281e730ec44940eb847e28aa067c6b50905016627485bc808701640a68085008631dc02c814d0102041403d804303de0c5c1b4404380b2053403d8081020a010c1b48d650ab20152021c043029a01640828085010207842408171087a04e40a383170aa603ac27781250196046c05487170c9206541f680cf08c20e44285874901e5049602c80eb0b1a13bc18b8147029a021403d80810182104c0a08ab102ba0c4c092888b1ade234c11284f3182104962a98b01145a1bd439640eb862e154c0a38043029a016404281e10902062c38d8141032a182c1c883ed0e72283a02cc0eb0aa60534092805901d60c4c4a58c8f067e0862092c059025205340f083210dc20162075c059025207840a68057062a327c17d865f0e1902864ae8a1680b30494681814d00b2010c21e81e101420c5c2a980eb0196081c08d80a905860fb409b829b184a1a54432821302a504de09280a101d6078408d80cb01520fb444f8a3681d70c5c2a980a102960c14240814d00b201f409284ef01061be402181e107d6030420980eb026e0a6c1368d0b10921e1412e8225145904de075814d00b2030418b80a10086052c240807d024a13bc04186f903c20a8468781cb0412342c0b684ed041d03ae0a6805901820c5c2a980a1029601f409284ef01061be4021843d03c204e4075829b039602c409b86fd109103ae0a680590826030418b8043029601f409284ef01061be421e81e10542164c68781cb0412249431b84ed002a35bc17183dd11e902c61968908814312040a6805900fa049427780830df2010c0f083170aa6071418b804300b212040a6812501060784060841301d60a6c05084130b260fac2a983050412249427685b5065e05bc399809504ae0f1c058856b117e22b40d788fa816302c45c640a18aa6028451e83dd12b628c2075c14d00b2104c06083eb062e010c0a58305090201f409284ef01061be40f082a102c209b42308553060a1e14075822504ba025412b87c1078d03ae1f580ea84db072c0fb83df01d507de03c84970eb503ae2a98a2d0e6603ac04a41618086)) (q (ReplayFast.packedGroup 6 0x1f9a039c17102c210f409c806f01ea1844341807318660592039c859002e1e6420181d902a6136434f86910b8a11dc1bf838102c201bc0698171087a04e407a86150cd6184c32d86110d3a19ec36a86a7099e1c54388841f00e605942d48631074615941e9407386ce08442fd85d5012e0564039862a82e7136434f86910d361a4c00f841f0bba19dc0da81bb08e6124c1dd839907461494318406f820a005c3cc84030902214c04a884f1a46171434f86910daa01bc0b983050baa14dc40d837b19b60c4c422417380de005c3cc840310a60254691869f0d22120442785c5020a1f9c08b847706f6154c40d406f90a6054c082806e82cb05c40b0843d027203d430880d3002e1e640a981d910b205942cd88ab066e1634428816f883e34da0b2c683084e1774099856b10a9058604a884d06ca005c3cc840303b2054c26c869f0d1a19dc2a4839906f606bc20d845282a712ec42c4149802e05240a287a08287209c029413b8492312a097c1930b661e22093c78114fd04266ac8c3082030dc41b984e90f39036606c814081d310cc63340e186b207aa06fc92d018706e429d407b818613bc021801701c201ec05180a5014e037c38b407b83ca031403d8187058103860f280c309de010c08087170196031407080e88187049c0618101820203a2061c1e50332031406180430211049e00b81e50332031405280a31886030c02180df021314b438b40df82e6037c08440c381862122084c329063103a600b848681cb075c191813a818f116c68940c3818e010c00b848909160c64452813501ca310c3288cff03ea030c21440e5802e03042848140818f005c5dc85530912122c233839108fa194402181e5002e0c6467f81f501ba10a438b874b018d038600b808909de030e00b80c30631010e02180170062267c0f28a530c16043c3b380390062002c22d81828087042402140c3820204240f280170e2e0314284807b0ee102c623485ba812328ec11b89e08113066443a405589862522008c1e5138a030c6aa811b00220d34277801700aa0f34141807b122a010a02ac011002e02146af80df069a02440188429048e193403e80c31aaa046c4b583c3060607945dc860b01120fb402a409181860d340088091002e0f340cd807b03ba0fd427780311aaa269c06582830c161c5c0b9891501be054c64383a701623074274838d07221d246c48a9717fa0ecc5f140b1849a1c8c29980b08123004400b8085021e10f401884290186355408d834d01220a6c0f2860b07da095c3b389488123005c01880850852046c1508bb9012213cc1988d3281870d3427780110062005c06080c310ea142407481ca810317942904055893a00ec5344011851a0d34008824704920c144b583c3010212940f283110d7a0224282872300aa220a044c0850542132c69989530c062a9c2da408180220f0c1a68247049214dc00b80810d7a1414391887b111e220c44687db0ade1e42040c01107860d3427782470492005c04182a103ca0c4435e8d330d76313c0408d55189216dc38b85e30ef102064b584ef018216d41988165024d015e2fb8a3e802b10043c54011802203340448085010207740088057049a046c4d380cb069a192418880930e460934693801501630e444414015849a07c406587171aaa046c5dd809309d213d400a875c8123046c0f28bb9115d0226008805701120d34048831117723124126811b1a6a024c1994091869a004402b81b7012102261888057069a004404440919aaa13bc00b8bb9189212a43bc8716811309341068d5502360c1400b81e50c16095c19883ed036628da024c02501c9005622e83768023015c1828017049a07941888015095201340538d2f069a33240088049121202c416580e0809307c40f2804d0dce0124053820d07d6005c404802506c2122c057846f02ea281c25280888093029c01a809102ea02ba008c1e51a5e01a402680a7041a07c41f5801704ba1b7c383808301c6347c008803b012a0bac44e8155036605ba00ac31103ca015c126820d00920054062809304fe04bc04a401580920c440f28057049a08b41a6814303c208340f883eb002e20240ca80250e46005460481611a4a14140b6843d1242155a0f0c1430092015c0f28cbf09d213ac46988af18221fea0a1c1e500920c4402b824d045a085c0a1820d03e2065606083eb002e20240128161087a2a5424281750999050e0f88035190e115c22f875f1116104a097c01710fe223c3ed8cb91105012602b804900c70d3415340498622079402b824d0182020c1a682a10092148c0a1812f12122604031414383e21e0c448877f04c1022604481b28093005c6888049028505be00b8095063a095c44e86590fe623dc65c88b882c32d842d7414f877229720a6c3b9139d050e0f8808300fa005c24486ed0ef21c1a097c2a10e8e234a072c017112a226c44b87dd050e226202bc057051a00cc121804303ca0c4435e812f183a13ac276825b01ca0cbc21e8143004a02820a1c017112621fc44788810fb621ec44680950c460d242e385df0af2133c620412f83ca00cc0f782010536050c08d8d550196182c38b811b0666355400b879b025e12220a1ccbf018201f4042801708261224376801d10f1049e3838059802e23cc2094057851a00cc0f780170faa015c02c804308de) (q (ReplayFast.packedGroup 6 0x244207cc077128a0f3c0f0893501f2079c4a083d11289079e0a4893881f324d407c8945128e07a414b893d0cce1a2c31e83d108be119c4ac81e712a107a620e893c83c30ef44a241d5879e2512027c4d509a6013a07cc1d503c2251407c83cf12d103e621e84d3099e104c26381e9092a0e9447484cd098e104c07c848a83d307544a283bd079e259a0eac1e1128a250464181d5077a24e20eac14903a907864a3844b089e24d4611892e83ab001c49e41c7987a0e120e2c393070906c62b7888f0ae223fa07cc1db0256019407c41ad94ba29cc1de8994832304345f74177860a161a098c0110aa5049e25f81d30ffa2f640c24121804a21f43d382c9113102fe0ea80be81f7009457e82951719015e07d85430816015a072c00b01c903d63c2890c81cb006c48140e186d61a7c36a85790d461a6c25f84cf0612195c2e3811d050e33bc68685d302420394294853f0bb60ec2050c00d05b6158a048c3cb142d014e00b82c4800b001407083cf1911001607080a1145a08b40488005046e014c4c284510066343c093400582ee0384048843d014228b411689990066343c093800508a226e2070c0a1145a08b4070823718fe278a070ca2d045a31fc5244091814205dc070809080a7028451681ef045a090411b867d130a26844ce813100a601f407a4177814228b41168177046e323c4c24177945a08b4647899881c302840128a2d045a05dc11b898500661cdc4af8c891a1e276c2758585076a0f2c093855b0ae6279448d85e501c201743e489e882ef0284516822d13da26640198c891a1e338409387370bca27fc2c482ab1159028650b8a2d045a028450c8d0f006605dc4c340a1845a28b463f8a090b4e02844d2819100661e8a0c8c22d145a277450a8c7f141211440f48209040613ac50b8191130e0a6c4f9855b07820ed41e58a0f141a284c68e81b71422282c2cb8356832328b41168a1702ef31fc1e78a08814308b451689dd142a08e433e8c7f1412286401b8177142e02841e789868143267414d829f00a602820bbca09088a2844063c14b018d008e0f9802304c63072088c1b1043606b2002c031000a005c0bb8111021e064460341ad84c606b2090c34b0521029601a87a0808f011c01980a503de1c5c0e481c7046231f2023c03303de004410484e90e2e02a40e48017008e1de2052c121014a05de0e181c506a1048600b812102ed071605881ef00661c5c06e80c10146070c008899d041213a40c380f5802e03d418c40a5814e07bc019871701ba02940e4829f19ea071427486ee838b31dc639851b00220942033c025014e09cc12280670182285c50783af141906ee230848313fa118404684790826159c26483e10edd038635b86b90d66141c2cb80e10a7a16b2029c131002e0214029417988f205e20dbc3dd16dd05e622a8437003605e20d9c585171506be0ef81a0830306d434e86250301066e1fc8c3081c7038c4e84195833e0cd20a4c70f08ba0ddc005800d0ee5036e287868b0d0618f436480db03f9043653083bd19c22662047c08b12fa023a06dc5711b0d0366018819b0292043406d80d91a8105260cd80310291064e286859708920f8c34586830c7a1b242bd8696830f081c65a41838592026c336417583e21d32025c031009505ce0ee817482cb101446b41358ef62352085cab704a5038e01589b280c3347424a84fb00c210e436880e2811b0f742094055811e11a40cc8031011a0174231800f08b61c2c17789a306be106421e810b026a096441380548217041424440058e3200140858143828a0d7a085c031000a31dc0a1819902ee33d4276810b15da122c21e80a1028606640028c771226056615c82431921050e047800580620a7c098894d0286031c0024143853e04c44a68978800b00c414f8131021602c4002410b929a0c44648810b00a6054a002c29f053604c44a681430009054e1888562800b0a7c14d8165087a04c44a68201001e00c40768387030e064403f858702a62a7402586b1060a193429a85a502b214042b083a7015a0f9c0e583eb022e130c002838b0a4e05be1c487b882cb04c414f894d09150566251835d093d054e0c8819b00621ac454e82b68263054c14f813102b2058618c8c908263054c0078131070e0a6c14f803100fe1c041818aa1070504c614f829b02a6257c274813118fe32ec007803105e605640cd8187032201fc3588c09044e344c3af859312ea1f0c0b281610c09059620a844112920b9c48e4161882a179c3b684c1101d05660a983868263161c49d80530261054e0a581c4821b118c0864121810a30aa07ac5130606020c52940bb910622143d2887f111e0fdc4444097806a1e5a039c4a7095e21da00fc01f109101be05789e680db0044129401f90a621640368161002e1e6420181d902a61364350860d0d361a4c34f8691020a0254240884f0b8a11d400f81b910a213146328069017501b604a815302c201bc04b80d302e210f409c80f50c221a0c036816f084901b600b879902a6058403780970e2a1c440368072812f05c421e813901ea184434180170f3207644288c330e4216342cd833711562162036c1210372034c0b8843d027203d430b86cd0c22100c0ec84d90d42183404b83670bf601b405d409788e6045c2e284d90d3e1b5433b843d073215040b98d8707de) (ReplayFast.packedGroup 6 0x3084016824d012e004c047409798420d3c016408f997e13a438e402d990e115c5d18c2318fe003c01a8c21005a023c236867905de106412c882900e629a2047ccbf0a06321c21e8c7f02e2106412c8829011e01b4039c073037621ca047c8070686025a016ccbf0a06321c22b843d1746308c63f803504ce308404781710832096435780e3105200b2040c10d17f100b6016818b00da01cc2f4887280db2c54571858f17c901864888124805b2b9c4de8ac913560204570402b95b2029c5cf400383ce000c14b89d7005629f411e8a1680571b6414b800303ce03ac01589d7174605d412c806d075900ae001829713ae1b6414b800303ce03ac6118061006a32fc2748c531746321c21e8503025a00b401581eb16e20a740df80a500da1d3c080402d805a00ae5408a3d1376275c015817d14f104b6030800314e503ae030800301d6117c20e8a7281d701840018a7300060a5c4eb841d08ce0a5c21e80030db203ac03081e7007e0406119815081d7000c4cd86d9000603ac20e843d08ce11c44dd8a8101a6165c212868b0c3205ea075c00314f1018623c84570201000e030800306e20dcc2748009071e11e4643841d035a2594533400380c20a5c36c845f000603ac58d8b2112ca0ee458840eb81d6117c14b800313a503ae22b845f01d6000c0968cbf09d2314c281846700c20a5c0a68965082205fc0a7414d80060a5c0a6414f81c62b240be8b04825b018414b8b1d162625941dc8b0e8007079c22f846708ae10f403086d9025a25940a781e101d600d40f38cbf09d21b64030843d08ae119c22f8c53025a07ac5b8829d005a06fc052829700da1d3c002827312ca140c0fa81e9137a07e431986410c7e0ee45f08b77167a000c59441e983ea078407581e7197e13a436c8061087a115c233845f18a604b40f5802d12ca07a41dc89b083eb1b64030843d08ae119c22f81e701d632fc2748c53025a07840f5802d14f607a44db41eb98a6050420c41e981a6165c01a81bf16e2029413980170d2e18cc341819283c3117c36c8061087a115c23381e701d604b44b2814f03c2259465f850303d20ee44d88a35005605f20f4c965077229920f0ca7b0b2e28e414a86e30d9e18f434b89b6829f053c538412d94ce29bc14b8a69025a26ca0bfc789189211b2096c82902fd03ae22f845700c203ac09683b907a22acc4b28aba825b2b0c5f283bd12ca2f6a075c6d9052e079c233843d00c203ac1dc83d103c207a40968a8d12ca2a3a096c12d02fd07a65608965157107865428965150504b627b853313260f744c840eb88be01844cb83bd14d2259452f406184b203ac1f581e500c103ae0f081e7078a00d422f846708ae0a5c36c825900da09641f58297075a046c1178a1301d601343288b0100b6317c09685be83cf1464297854c83c310741b9800906e213a41c78479190e0f244ca41758db22fcc5f58175087a115c2338be902fe2b9a0bac37106e6107427480091a422fa20a8ca7313762a040bf8a78811f00d4047405f80be1caa084c7f50ad61fe2053cb9d02fe2c0a02dccd103c20094606805b004a310c2a98c7704f220b202dc01703ca0784012830503ce332405382070d7a310c18c864700b60fac03482f7044205d40e5880d02a220b444680250fb602542a28c3102121a743f886251126179449f41e7804a20b40f08025174d0786012888e83ab1f0c50741c791ae0b443d841c59722173c5c641bb897621c20cac2430ca1064e655842483172eb45d88bab160a05fe01585c90c76185c31986830a420f8c2598c3681870b44207830b01862d62033c0670195055e401883f10aa15e41a58715080a074c25e8ccb07e61c9434e8799105a025436580170fb2079442c856b02ce055c67480e1067e21144a5816d10a217741dd85cd0bd505b60b6895302fe0bd40e58aa70bea3332000c0011a1904be000876281f3000435540d98002181a064c0010c5502a600086a880ef052c12940618192013e05483ec805b062c097400183ce01dc000893701f20782000c001127a06ec49a804f005a11646a4404f805a116403b804f005a145c0ea897f19c20f2c030897a809f25140e286750c7a00b428f81d5076a0f2c027897312ae06544b1829506e9013e016845900ee075403081e080030754000803504ce00b2000c935000210fc22381d500ee24bc06c894080030004334866f0bfa1a0c31e8d91009d000601684d109a6064c6c8842308420004270859506aa0e4c49787bd1285064e34586850c7a19cc0c9804f809e24cc49781e912860e4c0e341e9805a145c67b8c9d128a24c4116802f03f5064e3428673009e00b40c989431266145c55541d583ce075449541e7805a1b6449a41c7870a250a0ddc6d90059064e1c981c7042103e60dd802d81f224ac0f3892f005a321c14b802d128e13442c18945032624c20f3cc23005b00b449a81e192820f2c4a2402d926a078403b80d903c200b40f5892f128e134422881e703d20e4c4a18945127a0f8c0c98685126219cc28d804f19f224ca0f4c077011a251c268897103d20f8c0c9868312aa1b240198a8912c2067c49141eb928a0ed449c402d928e00b4483892f08a210d422a893c83d3251c4a7896f12e211440f383b512d900b6016892e83cf13442678455092a24620f0c0f9125505e624a8c5d02f2)))) (q (q (ReplayFast.packedGroup 6 0x7a010c14b0b0e027c03b80fd020605140ed81890396005c00780ad00b6008204fc14b03b60d4203bc14b01fa041408181db00ee0db446e894c80ef253405080fd0b0e0d0404f807719ea13b40de40a183b6161c0c4809f014e33d427480a0814f027c03b40a19b1e0942014cc3b096e00a42f98132813f027c0a58586813f027c0ce894c813f027c082810310da005c20c80a10332065a050c01703b6050c0d3409f8312052c681401b8036028204bc34302c1024620680de81030794418406f84b21ccc5f84063897635ca02cc4b901e2060426c40378ad618a2010c41703a9003620983ed141d002e12c8419141d002601b80090aa609e2004c03700620a9c004803900161f8c3138103020e0cfc6c4816a801700e400480370aa600c40068a05130e31bc5b0800b0ed60c9c2d082df143210cc1ee80950b9e07141de8b728017154c004803916c2002c0d182fc801700242a9803918de0fac5028031006e0a8c12a82a70c5e040c19f879e8013018c01b8031001600843e9806f019a1994040803700421f4c02c85870016002404884330ca2010c2c9409180de00dc01087d3001600e41be4081801200c40378039032e118c067404384ba010a037c031006e016400580210fa60fac15182a7067e161c021c2550f3d00862a9800b806e094c004824b042a0164018800b07860fea004c0370012010c02c803900620a9c39a8419032d002601080370062002412582530a6208ac6218419006200dc0108253049614c401c8197001208ac02c82a3056a0a9c1e1808100de35e4083812b031d0206005826e8043016401b80310012018c01082a705460cfc12a8081020e161c317879f07d602e40668798810302040048031006e018c02c82a7067e0a8c12a80210b0e043c00b805310420ff43cf4081806200241118c43045213cc01c800b08321da4137406380b200dc0188062804300843e9405980b2005c0818419007200c43aa819680b301640408039006212246bc848b08b622940cb80e707ba03a202cc03700b60204125820d00b102060168043122501ce01a8418805b00ec02d8025062e220c04a8025005a1e92030c0190fb5017e68481070e1a03fc02f4059804a1f6c43f8095111a0a1c447403b80b6182400b802503ca018404980250d7e016a01ac94b003b079401a8061051a01a414f80850536011c62483eb003a00ec63e8c8511b6205c46a8127118100ee14d8cc90106011c03e829f007500760308035051a0a6c0f2829f1992011c624808300fa007401dc01112be13ac27680170632104c0f784890076319c194819500b205a43c7403b802e122460c84790756101a00ec061006a0a3414f80471892104c042808302760a6c03e81ef002e31f42be8ac50b3e32144fe84890dda11fc00e81b70ebe00ec51c8095078e150c0404061806a0a3463b82930021015e0128882806b00d4027c3eb03ca012602780ca806b012446a8035069a0a9c03481e500c201cc02b82cd0092025440e8257039e15ac0e688c504ba229c2bc879511720c440b6885309960b1c5094073809223ea030c04911ed015e02480170fe5012600b8305009202543f587f50ff2102c2a180668093015c00b83050092025411f88db11ae05946a287f110920c443b2831c80af0254039830507fe351434f865500c2150c02b40618092018418888bb0eca2bda030c0170e660182039c30507fe2d641ff8c310d3e19dc0eb8017060a047408f8049012a23fc45f88ed0736150c1bd8ce5073a0c341e58a7680cf351402bc56b19c900d601a804992d632dc098403580ce0c1401a8057062209341068091009201ca049c3eb198e2f3a039c01700e5012610680491646223a048c067006a0c1402b8011002e122c4fe846514120244509405780b6015a01ac22d05c200d203cc0f3110d015e00b8837105e1f5c41d883903ae015a033c01700ce0d3405a831880cf01e4066807903ca019a03cc017091207941398025048a029c1888537049a024c00880c503e6005c4fe848b0826116404f807907d201340b9809703622e22053c011069a03d405340b58622154c39980a7804a03ec5ae40a5984a157c0324097857e087c2a184aa811f15ac20287cd0b9e202a039c87f012a04543ed406d8c9e14e42734061812a215446b87f511ee075c30f88bb002a2f2c1bd842b04ea23c42578a76806b016c50a402d816a0094489805b111e1f6c36185ef10fd00ae04e80d880072e8c0018c8708ae00ac24d86af08d900ae610802d00060a5c375827900e6096420c8a688007000c610802d0dd60a5c13c8061006a099c6118ba3190e10f422b802b053201f465f84f1002e00d424486ed1a21018601686eb18420a5c13c806100b601b2030c02d0dd6308414b8279075a321c22b8ba3002e000c04280610826023c215862e811f32fc2758c4f080d018613c811b14d2127c140402b80562e62016c061006a099c0168011002e000c215831880db0a6450b4061805a000c0308cbf09d6313c4694061800600b4488803504ce004404783f100c2021402d829916f90186001802d006a099c0088cbf184213a403684cb00c1023e01a8267005a004463f8c2107da20a2036c073007600140ee8186805b0a5c643846708ae10f401a808f011600b45d18cbf0a0608b40b8841904b21abc261806c811f) (ReplayFast.packedGroup 6 0xe7c6a2869b0d3a1a4c33d83d50ad6029a02ec0030066017400540218006001414d8020813f0eb405e408b800a122c0ae808d05360a7c4af84e909da0ae405581231af9017e4568081059223fa022c1c30392011402f82f080bb01740454007945e027c51180ad131202841de8a2507a228ac0578149000d02be04f846b144502860508988815b027c0018a228143027c5118c8307a228aa04fca2f0782002451340998012024c2a9809910aa027c0638bee813f21542a98867164629aa04cc093015a283a021c09b008501ae2a1806b0d8e1b6c5b6406b8c1e188405f81b9027d014625f84dd0d3a1b2c312869b0cba1a9c2078347163e1ffc0aa81850bbe198c03585ed0b32046405980d901320142033c40500cd01660e9805880c710140314097803e025a00bc05b062e0094447804d1126340c446833703b2103c04f8341002e220204fc095004a016c04f86c310fe171c447804d111a103c0ec8d03066e224c40689290ffa1a7436580a100f217442c285f08143009402d809f0d86120405080a5815e02ea021c40f15e900ee47f881f046a231a009c3ad0026016c021808c8027004c04685930182016c008855310ae00ec1c880a50545030663f80208157097415c84db1275008604685930022154c42b803b0721004e04680ab00b6097c00980e50dca164c17c80110aa6215c01d839100421b8468840bd908e2164401812710a502ee00489e6816b20d43fa40b38696026c06440778a8a1752005c00900ed0016002800a815300143bb40a5800a0de2051c00502dd028600280ba813f0014489409d800a0e2a049c00504b1023e0028352811b0014162400f801e1c0a045c0050115022600286fe810b00143da4083800a1eba040c0050f7d01f600287b080e700143d64065800a1ee202bc0050f19013e0028798809b00143d2404b800a1ea2024c0050f65011e00287ba807b00143c9403b800a105201cc0050f6d003e002800e806b13140184005809e0012017c073005e28c451b83c1147900be51e8a3700060f244c5402d98621a84306804a8013002420c400580120012010c039004100160028a0e803b15d42214005800a00240f28025012606c4536401180220094441800583ca00240248004802f177c03140118022071c424401191aa007400b80110a9e1fac12e81d7005a0d2408e88cd0f62235c4608095013a066c2bb85c70d3e1a6c32a80a901b20c7c176402d8d8622ca00ec0170f86004401281210fba226c01686c30961005e2a78821041a1f7c00882590639004601288830022253418b8587067e153c2c9825504b204d2008c94d00ae153c3e183170b0e0cfc04a86c3102e235446d81d31166137c34d85c7119a235c05988c0800b0a3400480110012027c6388009019a00245378083010a00f403e803513a200bc00b827314da00ec5078699003a299c02389b30d1e287406d8d471a2a123423880a1075600fc1e180050169011e2cb802f002e034c06d8192803b002400e403d8012005c222845114ce2a944d9403b94da29bc28a802f146e02c461f86390d72242c533803b087a11446bb89b2807714540178c3f0c721ae44858a67076a296c2ec83cb0dc6147453484e50f9202941e18904806b0024023401d8d3205e404f40118006290a004c01d001200d4012888f002200ec53e8581002e252c5178337007a0254446889303ae12ec047403d94fa1f841d485cf14f231c4540403b801206c201ac0cf0013079400e894b00120a7c4e24009803a161c01a801104a6002435e803a80130074008825300120fac01a80170fb20254106804d10a6337c4224009817a002401e404d83e2028c0f280bd0e0201344cf82a30252182c612404d803a07c42c380a30e02005c4a5833f0ac6004412981e501820a740a086350e9e1bca01dc15710a500d60088005045a079400e803504f2323c529899f1886020417f8227040a13a427a833f05ca0822008c553002e122c00880cb0dd213ac0f28017007627141b08c19189e123a01dc01101961ba428b84eb09d235944a581e5017a005c20989c5011211bc244819f09960134046805d092e019413a86ed181208ac041803b019f06c450b404d833e132c46984a3085e013438387aa802303d400840cb83ca007401a810b1902271201ec0830079031e5918848814701f405181aa818b2e6c5a98585173902f6001828c8173146455540b5849a35c442a40b194da0f9451b40ad944e0904535405180a20cf43e84047819a0a7c4a580471891029e463860111e10296287835a8143244462e409f982629b203dc5790b21001e0038a2880ef315c34c83be80df12f405e405581da243a029c5ef0129008606e846704160084089404b8fee2d6201bc1d100ea00da018c1df02c615740d2803100421222018c1990062012c01a8054809702c4025801100f5012e01880210f8d00c601880c7033213bc393807f0042122c025847e803f161c1a181db062e007c6288c7f004206a463882a5105606bc0a388ef0626005c12c873300de014c0fb8419032101be3998b8f00de0b14052841707be0af2029cc7f1b12172c0028b0107b1007e1a188ef0042005c20c825900ee0e5c18b8a0f003e005c38c82bb00a501de00b82590832021c0a388ef06260c5c0c68a0f003e082438c84e902be0ae4029401f9052)) (q (ReplayFast.packedGroup 6 0x27c40180710b720cec0194013803e004a01bc02f001a008402e8858806703bc028402f80420b440024029801a006409b400d8d86000600688bf000e008426e800d0e8a1a7436586250d361a4c32e82a903b2005c00a809504ba22c42ef8569003a204c0008185163e198c2e185c10885007600b825d1162177c00380950e8a1d0c00c88b5004200542c38343060a00d400588b704aa056c249849100230c942ce80d70746019c03682d6801b003400e8021002a21641688010803b005c0068097004200a400e88028053003400b825d000e00841548019002a003c423801d85a20172007c4dd0d3a1b2c312869b0cba07642ef8185163e16e433187ff06761bc42f6807101a21f4416a86450c86185c35c80f7004a16c2006c0070042137434e86cb0c4a1a7c32a869b03b200cc014800d001e0252008c009141d003e10b80170042005400385c719be1c1400881df0686161c0058305180a32f415a8cf1010e003c3f740118042005400b825d05d60aa4003889d04f6000632e81850bbe1ffc58f800106760072006c029002e0974003802109ba1a7436586250d361a7c33b82a903b2005400f894d012a0cdc2e3802f090200fc01b8255053a04d42a180a5001a104c008839106c60e7201bc317008a0aea017c65d0032001c010801511ce1d4c40c88c3030a177c3ff8b1f0002007633185690bda166400e40298066005c003802109ba1a6c01780950042005400385c719be00a2019c017041a001c01084dd0d3602542e38025005200be18b8033049500a600b882104ba00843f487ed0aee00043fc402589ba1a7c30e8b3a802f00940108007009a005c3ed8095018620b40148015030611ec361887a804f1ffc2dc80d1030a009c0284017802e033a015ca170ad60082014c025000e12ec4494019804a0064014882d00b6001c026843d004202542a2807916c900a60128019009a00ac406843d0042001c01483370682224c03c88c9110100a6012802f003221ec00386c3012a224c4a6806110fd008e0058023054d0066017802b087a00840038029007a20440ec825d102a006404a88231516177c45e83371a060c141898d6680330254003802b00521f3c010803d005e204406188030d86204c00c88228053007c01d8021002a001c0238587012a0c1426b869f0c3a00dc0ec80290ff2030c42c86c30aaa22fa014c56b005100de00380210076005400f84d70d3e1b5404a808100ae00dc61d85d6808f007c0178007009622b43f281d9008e20fc2c38095060a0c4442188a0808f001c01080c3012900be017803b887a12d2017c0070042005401284d70d421b04017804d03622382017c021002a025400384d70d421b04412869b18b200ac017803d10060b246348255005a002c1828337050a208a017c021002a025400384d70d421b04412869b18b20d0c01b802f18d100de00f804f00ae161c0eb8305062202044218072805700ac04a402f84aa002a016c57901aa099415940138026048a015c007097205c421e8021099a00bc003802d0056008400a8081117e0fcc03a88ad00b21b0c3fc8313013100b6182843d02e2133400384b900420264017822d0042001c040802d07e61b0c456402f8ad600ea015c007004212e40b8843d005e16ec266802b0b9e06cc5fe402b887a05c4266802f0a6e008400381d3002a12e426c869f0daa00ac4218859010201d402c87f9062e0312017c021000e074c00a84b909b21a7c36a802b0b8e0ba44ec85d10b5600b60108015004a001c4498859072a020403a894d066e0cfc3b088ca8057171c18380768043024c012888f000e008401788fe804300840038047004a223c04a802d129a002c3fa825518621a6c01b820d0056207c2c383050122235a015c04703b20194454825d0d86208446388bb11be0d1c0aa811d005501960328046806f30c434d8c59008e337c45d86c31152026c157402d800e0084012888f008e00b43fa801f103e00dc4548065813601d40374037803e207c023825d118e33ac47f4021804a223c00388ff005e008404a402f808e0cfc1a188c719d6207a010c007004a223c47f8065005e011c4a687f518621a84306806b004200dc05a406b800e009444788ff00ca00bc4a68587062202d2017c047011a09744638ceb103e0d0c0174065804a223c19b809500ca1fd400f894d078e09740464065800e30c4350860d0d361a4c32e869f0c3a04e4012888f066e002c12a88ff008e02d401b83c7118e161c0ef85df060a2d6409e81b9022e06d407687c5064a01a416981a903420a9c18184a502c61544053839f025100de005804704ba22a4046809b06221f1403482a71202006c011c20103fe008a016c1d90e1200b2003c07d11f6001c40e88f700ca0ce401b88a704ba2312003c177000d014e1a480950b8e20841068af70ca6195436980f90b021752003c00711aa23dc429854700ca0b442a98a14800f2354003806b11ee019405186c3062e22e402987f280d7235400388f7002a019418b87f300d6025203ec02511190056204801500f9017e0848a1680bb15ac50b400b80160a9201dc5bb18762ff2019c28f057100960128a1704e606c2008c011017200540048c4c804300ec47b400b8542000e00280030042022c14d8033053e017403f8159011e00d402f8aa1014601a425d80930016) (q (ReplayFast.packedGroup 4 0x177c2b4856b07421fc450b8049009e1f7c029801c8013025400c8001010a005c0108015000e012c1a585790012015c0eb8c310d421b04412804f0b0e0d0c1888035010201cc01c85c70775002600f80168003004400480011159002601080010012023402e4009812a005c01080150012007c0f1894d062e0cdc19f800d001e15e4009864b0d8a0acc132807a8027008400386a304ae1372007c001000e006401080151022228c25f800f02aa228402a81ec801b000400381d90032008400a82c91022228c25f87fd0bbe003c0aa81270d36228405b812e8013005c000800703b2008400a800d0b0e004c61886fb0d361a7432e862500560b2439d873f1142204425f800911460cec0134009802e00040108015067e002c1a881bf0382240400d83310602008c16e8041196e00240584013802e00342c380010042001c3f2809d0f96137434d8c59005900360008311001a027402f400d800e004425d800c8023008400382c9008500360008021000e009445040018002005c25282570b0e0d0c01884c2800300a400b825d001a000417480070042137434e86cb0d361a4c32e8095005e1c54388884710b2177c2b4803700261f64019858706860c1401a800b10a209540ad85e100221802019c859108e1c4438a80070042137434e862503b2) (ReplayFast.packedGroup 3 0x50002002401e800300d2022400b8021000e0204006825d067e012c046894d00160a9c0ff809500ae098c0708073062204440a9400d800202040108007007a074c04185df0676018a001c001010202540038001001200f40e98089002e008400a87fd024e1a8404186c104ba0cfc0258579104a013c4a68057001a03840398311003624040118003069e14dc6b4400d804215e40008009007a001c0e981668013005c00f8021002a001c04a800100ae30c434e86cb0d361a4c32e81d700120064042801704ba0d0c2c38083060a00d404080a90072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19844 : (runProg 6 (evenMask 217) (s19844,get4 s19844 0) p19844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h4 h26 h38 h68 h88 h90 h96 h100 h102 h108 h118 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have good : Claims4 f s19844 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5057,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z903,(R (R (R Z6791 u4 4) u68 68) u118 118),Z903,Z903⟩,(R u38 Z2042 38),Z3323⟩,⟨⟨Z284,(R (R Z5328 u26 26) u90 90),Z284,Z284⟩,⟨Z1083,(R (R (R Z6883 u4 4) u68 68) u118 118),Z1083,Z1083⟩,(R u108 Z2272 108),Z3696⟩,⟨⟨Z492,(R (R (R (R Z5586 u26 26) u90 90) u124 124) u126 126),Z492,Z492⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z7214 u88 88),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R u113 Z2540 113),(R (R Z3996 u26 26) u90 90)⟩,⟨⟨Z693,(R (R Z6713 u4 4) u68 68),Z693,Z693⟩,⟨Z1774,(R Z7553 u88 88),Z1774,Z1774⟩,Z2866,(R Z4692 u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5113 u26 26) u90 90) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,(R (R (R Z6816 u4 4) u68 68) u118 118),Z961,Z961⟩,Z2104,Z3439⟩,⟨⟨(R u15 Z320 15),(R (R Z5418 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z6955 u88 88),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,(R (R Z2345 u111 111) u125 125),Z3761⟩,⟨⟨(R u15 Z530 15),(R (R Z5857 u112 112) u120 120),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1470,Z7289,Z1470,Z1470⟩,(R u113 Z2577 113),Z4236⟩,⟨⟨Z718,(R (R Z6732 u4 4) u68 68),Z718,Z718⟩,⟨(R u38 Z1873 38),Z7689,(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u113 Z2947 113),(R Z4781 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5212 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z988,(R (R Z6840 u4 4) u68 68),Z988,Z988⟩,Z2142,Z3517⟩,⟨⟨Z383,(R (R (R Z5522 u26 26) u90 90) u100 100),Z383,Z383⟩,⟨Z1185,Z7021,Z1185,Z1185⟩,(R u38 Z2365 38),Z3829⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z6015 u4 4) u68 68),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u96 Z1529 96),Z7471,(R u96 Z1529 96),(R u96 Z1529 96)⟩,Z2661,(R (R Z4316 u26 26) u90 90)⟩,⟨⟨(R u79 Z743 79),(R (R Z6749 u4 4) u68 68),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1936 38),Z7751,(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u63 Z3019 63),(R (R Z4865 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5270 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1053,(R (R Z6860 u4 4) u68 68),Z1053,Z1053⟩,(R u108 Z2174 108),Z3595⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5564 u26 26) u90 90) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1283 u90 90),Z7152,(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u49 Z2511 49),Z3873⟩,⟨⟨(R u79 Z647 79),Z6499,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7523 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R (R Z2750 u118 118) u119 119) u125 125),(R (R (R Z4413 u26 26) u90 90) u124 124)⟩,⟨⟨(R u79 Z789 79),(R (R Z6768 u4 4) u68 68),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2010,Z7816,Z2010,Z2010⟩,(R u63 Z3140 63),(R Z4950 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5069 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z914 u90 90),(R (R (R Z6796 u4 4) u68 68) u88 88),(R Z914 u90 90),(R Z914 u90 90)⟩,(R u38 Z2046 38),Z3345⟩,⟨⟨Z294,(R (R Z5334 u26 26) u90 90),Z294,Z294⟩,⟨Z1088,(R Z6903 u88 88),Z1088,Z1088⟩,(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124),Z3704⟩,⟨⟨Z503,(R (R Z5771 u100 100) u120 120),Z503,Z503⟩,⟨Z1404,Z7254,Z1404,Z1404⟩,(R u49 Z2544 49),Z4122⟩,⟨⟨Z703,(R (R Z6719 u4 4) u68 68),Z703,Z703⟩,⟨Z1809,(R (R Z7562 u88 88) u118 118),Z1809,Z1809⟩,Z2878,(R (R Z4720 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5187 u112 112) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z967,(R (R Z6823 u4 4) u68 68),Z967,Z967⟩,Z2109,Z3458⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5428 u26 26) u90 90) u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1129,Z6993,Z1129,Z1129⟩,Z2351,Z3765⟩,⟨⟨(R u79 Z544 79),(R (R (R Z5871 u112 112) u124 124) u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1479,Z7376,Z1479,Z1479⟩,(R u49 Z2598 49),(R Z4244 u120 120)⟩,⟨⟨Z722,(R (R Z6736 u4 4) u68 68),Z722,Z722⟩,⟨(R Z1920 u102 102),(R Z7710 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2976,(R (R Z4799 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5225 u26 26) u90 90) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1011,(R (R Z6845 u4 4) u68 68),Z1011,Z1011⟩,Z2146,Z3536⟩,⟨⟨(R Z403 u88 88),(R (R (R Z5530 u26 26) u90 90) u124 124),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1192,Z7046,Z1192,Z1192⟩,(R (R Z2396 u102 102) u112 112),Z3842⟩,⟨⟨(R u108 Z604 108),Z6087,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7486 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2667,(R (R Z4374 u26 26) u90 90)⟩,⟨⟨(R u79 Z751 79),(R (R Z6753 u4 4) u68 68),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1940 38),Z7765,(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u63 Z3035 63),(R (R Z4898 u112 112) u120 120)⟩⟩,⟨⟨⟨Z247,(R Z5288 u112 112),Z247,Z247⟩,⟨Z1070,(R (R Z6865 u4 4) u68 68),Z1070,Z1070⟩,(R u108 Z2178 108),Z3632⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,Z7167,Z1341,Z1341⟩,(R u113 Z2525 113),Z3878⟩,⟨⟨(R u79 Z658 79),Z6555,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u38 Z1729 38),(R Z7528 u88 88),(R u38 Z1729 38),(R u38 Z1729 38)⟩,Z2764,(R (R (R Z4418 u26 26) u90 90) u126 126)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6773 u4 4) u68 68),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z7821 u118 118),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,Z3197,(R (R Z4967 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5088 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,(R (R (R Z6800 u4 4) u68 68) u88 88),Z936,Z936⟩,Z2055,Z3412⟩,⟨⟨(R Z298 u102 102),(R (R (R Z5338 u26 26) u90 90) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1092,(R Z6915 u118 118),Z1092,Z1092⟩,Z2318,Z3719⟩,⟨⟨(R Z509 u90 90),(R (R (R Z5783 u100 100) u112 112) u120 120),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u96 Z1425 96),Z7271,(R u96 Z1425 96),(R u96 Z1425 96)⟩,(R u49 Z2549 49),(R (R Z4197 u26 26) u90 90)⟩,⟨⟨Z708,(R (R Z6723 u4 4) u68 68),Z708,Z708⟩,⟨Z1819,(R (R Z7566 u88 88) u118 118),Z1819,Z1819⟩,(R Z2884 u64 64),Z4752⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5200,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z972,(R (R Z6829 u4 4) u68 68),Z972,Z972⟩,Z2122,Z3467⟩,⟨⟨(R u79 Z344 79),(R (R Z5509 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1153,Z7009,Z1153,Z1153⟩,(R u38 Z2357 38),Z3794⟩,⟨⟨(R u79 Z555 79),(R (R Z5963 u4 4) u68 68),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z7404 u88 88),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u113 Z2624 113),(R (R Z4258 u26 26) u90 90)⟩,⟨⟨(R u15 Z728 15),(R (R Z6740 u4 4) u68 68),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1928 38),Z7717,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R Z2989 u26 26),(R (R (R Z4816 u26 26) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5230 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z6849 u4 4) u68 68),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,Z2156,Z3561⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1201,(R Z7089 u88 88),Z1201,Z1201⟩,(R u63 (R u15 Z2417 15) 63),Z3854⟩,⟨⟨Z618,Z6155,Z618,Z618⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z7502 u88 88),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,(R (R Z2697 u100 100) u124 124),(R (R Z4392 u26 26) u90 90)⟩,⟨⟨(R u15 Z760 15),(R (R Z6757 u4 4) u68 68),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1944 38),Z7784,(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R (R Z3092 u44 44) u64 64),Z4916⟩⟩,⟨⟨⟨Z258,(R Z5303 u112 112),Z258,Z258⟩,⟨Z1075,(R (R Z6870 u4 4) u68 68),Z1075,Z1075⟩,Z2189,Z3642⟩,⟨⟨Z472,(R (R (R Z5578 u26 26) u90 90) u120 120),Z472,Z472⟩,⟨Z1367,Z7195,Z1367,Z1367⟩,(R u113 Z2529 113),Z3882⟩,⟨⟨Z671,(R Z6595 u118 118),Z671,Z671⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z7542 u88 88),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u38 Z2773 38),Z4492⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6778 u4 4) u68 68),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z2033 38),Z7831,(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R Z3203 u64 64),(R (R Z4974 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5108 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,(R (R (R Z6805 u4 4) u68 68) u88 88),Z950,Z950⟩,(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),Z3420⟩,⟨⟨(R u15 Z305 15),(R (R Z5379 u100 100) u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1107,(R Z6947 u88 88),Z1107,Z1107⟩,Z2339,Z3756⟩,⟨⟨(R u15 Z513 15),(R Z5843 u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1444 u90 90) u124 124),(R Z7276 u118 118),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,(R u113 Z2570 113),Z4206⟩,⟨⟨Z714,(R (R Z6728 u4 4) u68 68),Z714,Z714⟩,⟨(R Z1839 u44 44),(R Z7676 u118 118),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u49 Z2921 49),(R (R Z4770 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5205 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z979,(R (R Z6835 u4 4) u68 68),Z979,Z979⟩,Z2134,Z3493⟩,⟨⟨Z369,(R (R (R Z5517 u26 26) u90 90) u112 112),Z369,Z369⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z7015,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,Z2361,Z3823⟩,⟨⟨Z565,(R (R Z5999 u4 4) u68 68),Z565,Z565⟩,⟨Z1509,(R Z7432 u118 118),Z1509,Z1509⟩,Z2652,(R Z4312 u126 126)⟩,⟨⟨(R u15 Z735 15),(R (R Z6745 u4 4) u68 68),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1932 38),Z7741,(R u38 Z1932 38),(R u38 Z1932 38)⟩,(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R (R Z4822 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z5234 u26 26) u90 90) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1046,(R (R Z6855 u4 4) u68 68),Z1046,Z1046⟩,(R u108 Z2165 108),Z3581⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5549 u26 26) u90 90) u100 100) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1260 u26 26),(R Z7116 u118 118),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R Z2476 u44 44),Z3863⟩,⟨⟨(R u15 Z633 15),Z6219,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7515 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2706 49),(R (R Z4404 u26 26) u90 90)⟩,⟨⟨(R u15 Z767 15),(R (R Z6763 u4 4) u68 68),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2001,(R Z7801 u118 118),Z2001,Z2001⟩,(R u63 Z3125 63),(R (R Z4923 u26 26) u90 90)⟩⟩,⟨⟨⟨Z268,(R (R Z5311 u120 120) u126 126),Z268,Z268⟩,⟨Z1079,(R (R (R Z6879 u4 4) u68 68) u118 118),Z1079,Z1079⟩,(R u108 Z2217 108),Z3656⟩,⟨⟨(R Z484 u26 26),(R (R (R (R Z5582 u26 26) u90 90) u112 112) u124 124),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1381,(R Z7204 u88 88),Z1381,Z1381⟩,(R u113 Z2533 113),Z3886⟩,⟨⟨Z688,Z6663,Z688,Z688⟩,⟨(R Z1763 u102 102),(R Z7546 u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u63 Z2815 63),(R Z4572 u100 100)⟩,⟨⟨Z887,(R (R Z6783 u4 4) u68 68),Z887,Z887⟩,⟨Z2038,(R Z7849 u118 118),Z2038,Z2038⟩,(R (R u63 Z3247 63) u64 64),(R (R (R Z4978 u26 26) u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5059 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z911 u90 90),(R (R (R Z6793 u4 4) u68 68) u88 88),(R Z911 u90 90),(R Z911 u90 90)⟩,(R u38 Z2043 38),Z3324⟩,⟨⟨Z285,(R (R (R Z5330 u26 26) u90 90) u100 100),Z285,Z285⟩,⟨Z1085,Z6893,Z1085,Z1085⟩,(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),Z3697⟩,⟨⟨Z496,(R Z5640 u120 120),Z496,Z496⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z7236 u118 118),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,Z2541,Z4060⟩,⟨⟨Z694,(R (R Z6714 u4 4) u68 68),Z694,Z694⟩,⟨Z1785,(R Z7554 u88 88),Z1785,Z1785⟩,Z2871,(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5114 u26 26) u90 90) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z964,(R (R Z6819 u4 4) u68 68),Z964,Z964⟩,Z2105,Z3451⟩,⟨⟨(R u79 Z328 79),(R (R Z5419 u26 26) u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z6957 u88 88) u118 118),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,(R (R Z2347 u111 111) u125 125),Z3762⟩,⟨⟨(R u15 Z531 15),(R (R Z5863 u112 112) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,(R Z7290 u118 118),Z1471,Z1471⟩,(R Z2593 u118 118),(R Z4238 u112 112)⟩,⟨⟨Z719,(R (R Z6733 u4 4) u68 68),Z719,Z719⟩,⟨(R u38 Z1879 38),Z7693,(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u113 Z2958 113),(R Z4783 u126 126)⟩⟩,⟨⟨⟨(R Z113 u4 4),(R Z5219 u120 120),(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z998,(R (R Z6841 u4 4) u68 68),Z998,Z998⟩,Z2143,Z3522⟩,⟨⟨Z394,(R (R Z5525 u26 26) u90 90),Z394,Z394⟩,⟨Z1186,Z7023,Z1186,Z1186⟩,(R u38 Z2368 38),Z3830⟩,⟨⟨Z594,(R (R Z6019 u4 4) u68 68),Z594,Z594⟩,⟨(R u96 Z1540 96),(R Z7472 u118 118),(R u96 Z1540 96),(R u96 Z1540 96)⟩,Z2664,(R (R Z4369 u26 26) u90 90)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z6750 u4 4) u68 68) u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1937 38),(R Z7752 u118 118),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u63 Z3023 63),(R Z4879 u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5273 u100 100) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1057,(R (R (R Z6861 u4 4) u68 68) u118 118),Z1057,Z1057⟩,(R u108 Z2175 108),Z3596⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5568 u26 26) u90 90) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1285 u90 90),Z7154,(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u49 Z2515 49),Z3874⟩,⟨⟨(R u79 Z648 79),Z6503,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1712,(R Z7524 u88 88),Z1712,Z1712⟩,(R u38 Z2756 38),(R (R (R Z4414 u26 26) u90 90) u124 124)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z6769 u4 4) u68 68),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2016,(R Z7817 u118 118),Z2016,Z2016⟩,Z3194,(R Z4951 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5070 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R (R (R Z6797 u4 4) u68 68) u88 88),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2047,Z3378⟩,⟨⟨(R Z295 u102 102),(R (R Z5335 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1089,Z6905,Z1089,Z1089⟩,(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124),Z3706⟩,⟨⟨(R Z506 u90 90),(R (R Z5772 u100 100) u124 124),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1414,Z7256,Z1414,Z1414⟩,(R u49 Z2545 49),(R (R Z4134 u26 26) u90 90)⟩,⟨⟨Z705,(R (R Z6720 u4 4) u68 68),Z705,Z705⟩,⟨(R Z1813 u100 100),(R Z7563 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2880 u64 64),(R (R Z4728 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5188 u112 112) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R (R Z6825 u4 4) u68 68),Z969,Z969⟩,Z2110,Z3460⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5429 u26 26) u90 90) u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1130,Z6994,Z1130,Z1130⟩,Z2352,Z3771⟩,⟨⟨(R u79 Z545 79),(R (R Z5955 u4 4) u68 68),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1481,Z7394,Z1481,Z1481⟩,(R u49 Z2607 49),(R Z4248 u124 124)⟩,⟨⟨Z723,(R (R Z6737 u4 4) u68 68),Z723,Z723⟩,⟨(R Z1922 u102 102),Z7712,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2977,(R Z4810 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5227 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R (R Z6846 u4 4) u68 68) u118 118),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,Z2153,Z3542⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R (R Z5531 u26 26) u90 90) u126 126),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1194,(R Z7084 u88 88),Z1194,Z1194⟩,(R (R (R Z2398 u102 102) u112 112) u126 126),Z3847⟩,⟨⟨(R u108 Z607 108),Z6091,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7490 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2669,(R (R Z4376 u26 26) u90 90)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z6754 u4 4) u68 68),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u38 Z1941 38),(R Z7766 u118 118),(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u63 Z3037 63),(R (R Z4900 u112 112) u126 126)⟩⟩,⟨⟨⟨Z249,(R Z5289 u120 120),Z249,Z249⟩,⟨Z1071,(R (R Z6866 u4 4) u68 68),Z1071,Z1071⟩,Z2179,Z3637⟩,⟨⟨Z455,(R (R (R Z5575 u26 26) u90 90) u124 124),Z455,Z455⟩,⟨Z1363,Z7171,Z1363,Z1363⟩,(R u113 Z2526 113),Z3879⟩,⟨⟨(R u79 Z659 79),(R Z6563 u118 118),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1730 38),(R (R Z7529 u88 88) u118 118),(R u38 Z1730 38),(R u38 Z1730 38)⟩,(R u38 Z2767 38),(R (R (R Z4420 u26 26) u90 90) u126 126)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6775 u4 4) u68 68),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2030,(R Z7828 u118 118),Z2030,Z2030⟩,(R Z3198 u64 64),(R (R (R Z4969 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5102 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z940,(R (R (R Z6802 u4 4) u68 68) u88 88),Z940,Z940⟩,(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),Z3413⟩,⟨⟨(R Z299 u102 102),(R (R (R Z5339 u26 26) u90 90) u126 126),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1093,Z6916,Z1093,Z1093⟩,Z2319,Z3733⟩,⟨⟨(R Z510 u90 90),(R (R (R Z5785 u100 100) u112 112) u126 126),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u96 Z1426 96),Z7272,(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u49 Z2550 49),(R (R Z4198 u26 26) u90 90)⟩,⟨⟨Z711,(R (R Z6724 u4 4) u68 68),Z711,Z711⟩,⟨Z1821,Z7585,Z1821,Z1821⟩,(R Z2885 u64 64),(R (R Z4754 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5201,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z974,(R (R Z6830 u4 4) u68 68),Z974,Z974⟩,Z2125,Z3488⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5511 u26 26) u90 90) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1154,Z7010,Z1154,Z1154⟩,Z2358,Z3810⟩,⟨⟨(R u79 Z556 79),(R (R Z5967 u4 4) u68 68),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z7407 u88 88),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u113 Z2636 113),(R (R Z4260 u26 26) u90 90)⟩,⟨⟨(R u15 Z729 15),(R (R Z6741 u4 4) u68 68),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u38 Z1929 38),Z7720,(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R Z2990 u26 26),(R (R Z4818 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5231 u26 26) u90 90) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1022 u68 68) u88 88),(R (R Z6852 u4 4) u68 68),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,(R Z2157 u44 44),Z3572⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5546 u26 26) u90 90) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1235,(R Z7091 u88 88),Z1235,Z1235⟩,(R u63 (R u15 Z2420 15) 63),Z3858⟩,⟨⟨(R u15 Z619 15),Z6159,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1659,(R Z7508 u88 88),Z1659,Z1659⟩,(R (R (R Z2698 u100 100) u120 120) u124 124),(R (R Z4395 u26 26) u90 90)⟩,⟨⟨(R u15 Z762 15),(R (R Z6760 u4 4) u68 68),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1945 38),Z7793,(R u38 Z1945 38),(R u38 Z1945 38)⟩,(R (R Z3094 u44 44) u64 64),(R Z4917 u112 112)⟩⟩,⟨⟨⟨Z261,(R Z5306 u126 126),Z261,Z261⟩,⟨Z1076,(R (R (R Z6872 u4 4) u68 68) u118 118),Z1076,Z1076⟩,Z2204,Z3644⟩,⟨⟨Z481,(R (R (R Z5579 u26 26) u90 90) u124 124),Z481,Z481⟩,⟨Z1369,Z7198,Z1369,Z1369⟩,(R u113 Z2530 113),Z3883⟩,⟨⟨Z676,Z6615,Z676,Z676⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z7543 u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2775,(R Z4500 u112 112)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z6779 u4 4) u68 68) u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z2034 38),(R Z7832 u118 118),(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u63 Z3237 63),(R (R (R Z4975 u26 26) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5110 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z951,(R (R Z6808 u4 4) u68 68),Z951,Z951⟩,Z2083,Z3432⟩,⟨⟨(R u15 Z308 15),(R (R Z5380 u100 100) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1108,(R Z6949 u88 88),Z1108,Z1108⟩,(R (R Z2342 u111 111) u125 125),Z3758⟩,⟨⟨(R u15 Z517 15),(R Z5846 u126 126),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1447,Z7277,Z1447,Z1447⟩,(R u113 Z2571 113),Z4208⟩,⟨⟨Z715,(R (R (R Z6729 u4 4) u68 68) u118 118),Z715,Z715⟩,⟨(R (R Z1843 u4 4) u44 44),Z7682,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,(R u49 Z2929 49),(R Z4774 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5206 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z981,(R (R Z6836 u4 4) u68 68),Z981,Z981⟩,Z2135,Z3495⟩,⟨⟨(R Z375 u4 4),(R (R (R Z5518 u26 26) u90 90) u120 120),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z7016,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,(R u38 Z2362 38),Z3826⟩,⟨⟨(R Z588 u44 44),(R (R Z6003 u4 4) u68 68),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1510,Z7433,Z1510,Z1510⟩,Z2653,(R (R Z4313 u26 26) u90 90)⟩,⟨⟨(R u15 Z736 15),(R (R (R Z6746 u4 4) u68 68) u118 118),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u38 Z1933 38),Z7744,(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R (R (R Z3014 u90 90) u124 124) u126 126),(R (R (R Z4823 u26 26) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5241,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1048,(R (R Z6856 u4 4) u68 68),Z1048,Z1048⟩,(R u108 Z2166 108),Z3582⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5550 u26 26) u90 90) u100 100) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1273,Z7125,Z1273,Z1273⟩,(R (R Z2477 u44 44) u64 64),Z3864⟩,⟨⟨(R u15 Z634 15),Z6223,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7518 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2707 49),(R (R (R Z4408 u26 26) u90 90) u112 112)⟩,⟨⟨(R u79 Z785 79),(R (R Z6764 u4 4) u68 68),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2002,Z7804,Z2002,Z2002⟩,(R u63 Z3126 63),(R (R Z4938 u26 26) u90 90)⟩⟩,⟨⟨⟨Z275,(R (R Z5313 u26 26) u90 90),Z275,Z275⟩,⟨Z1080,(R (R Z6880 u4 4) u68 68),Z1080,Z1080⟩,(R u108 Z2219 108),Z3672⟩,⟨⟨(R Z485 u26 26),(R (R (R (R Z5583 u26 26) u90 90) u112 112) u126 126),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1388 u95 95),(R Z7208 u88 88),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u113 Z2534 113),Z3984⟩,⟨⟨Z689,Z6691,Z689,Z689⟩,⟨Z1765,(R Z7548 u88 88),Z1765,Z1765⟩,(R u63 Z2823 63),(R Z4636 u112 112)⟩,⟨⟨(R Z888 u26 26),(R (R Z6784 u4 4) u68 68),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2039,Z7850,Z2039,Z2039⟩,Z3317,(R Z5047 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5063 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z912 u90 90),(R (R (R Z6794 u4 4) u68 68) u88 88),(R Z912 u90 90),(R Z912 u90 90)⟩,(R u38 Z2044 38),Z3325⟩,⟨⟨Z287,(R (R Z5332 u26 26) u90 90),Z287,Z287⟩,⟨Z1086,Z6894,Z1086,Z1086⟩,(R (R (R u108 Z2291 108) u112 112) u124 124),Z3699⟩,⟨⟨Z498,(R (R Z5764 u100 100) u112 112),Z498,Z498⟩,⟨Z1394,Z7241,Z1394,Z1394⟩,(R u49 Z2542 49),(R (R Z4067 u26 26) u90 90)⟩,⟨⟨Z695,(R (R Z6715 u4 4) u68 68),Z695,Z695⟩,⟨Z1786,(R (R Z7555 u88 88) u118 118),Z1786,Z1786⟩,Z2872,(R Z4708 u126 126)⟩⟩,⟨⟨⟨Z35,(R (R Z5153 u100 100) u112 112),Z35,Z35⟩,⟨Z965,(R (R Z6821 u4 4) u68 68),Z965,Z965⟩,Z2107,Z3452⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5421 u26 26) u90 90) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z6980 u118 118),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,Z2348,Z3763⟩,⟨⟨(R u79 Z539 79),(R (R Z5868 u124 124) u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1473,Z7291,Z1473,Z1473⟩,(R u49 Z2595 49),(R Z4240 u112 112)⟩,⟨⟨Z720,(R (R (R Z6734 u4 4) u68 68) u88 88),Z720,Z720⟩,⟨Z1911,(R Z7695 u118 118),Z1911,Z1911⟩,(R (R Z2961 u123 123) u125 125),(R (R Z4785 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5222 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1000,(R (R Z6842 u4 4) u68 68),Z1000,Z1000⟩,Z2144,Z3524⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R (R Z5528 u26 26) u90 90) u112 112),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1188,(R Z7032 u118 118),Z1188,Z1188⟩,Z2381,Z3831⟩,⟨⟨(R u108 Z595 108),(R (R (R Z6023 u4 4) u68 68) u118 118),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1551 u90 90) u126 126),(R Z7484 u118 118),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,Z2665,(R (R Z4371 u26 26) u90 90)⟩,⟨⟨(R u79 Z747 79),(R (R Z6751 u4 4) u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1938 38),Z7763,(R u38 Z1938 38),(R u38 Z1938 38)⟩,(R u63 Z3024 63),(R Z4894 u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5274 u100 100) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1058,(R (R Z6862 u4 4) u68 68),Z1058,Z1058⟩,(R u108 Z2176 108),Z3613⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5569 u26 26) u90 90) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1286 u90 90),Z7155,(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u49 Z2518 49),Z3875⟩,⟨⟨(R u79 Z656 79),Z6523,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u38 Z1723 38),(R Z7525 u88 88),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u38 Z2761 38),(R (R (R Z4415 u26 26) u90 90) u124 124)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z6771 u4 4) u68 68),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R (R Z2027 u111 111) u119 119),Z7819,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,Z3195,(R (R Z4952 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5074 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R (R Z6798 u4 4) u68 68) u88 88),Z917,Z917⟩,Z2048,Z3395⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5336 u26 26) u90 90) u112 112),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1090,Z6909,Z1090,Z1090⟩,Z2295,Z3710⟩,⟨⟨Z507,(R (R Z5775 u100 100) u112 112),Z507,Z507⟩,⟨(R (R Z1415 u26 26) u32 32),Z7262,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,(R u49 Z2546 49),(R (R Z4136 u26 26) u90 90)⟩,⟨⟨Z706,(R (R Z6721 u4 4) u68 68),Z706,Z706⟩,⟨(R Z1814 u100 100),(R (R Z7564 u88 88) u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2881 u64 64),(R (R Z4737 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5194 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z970,(R (R Z6826 u4 4) u68 68),Z970,Z970⟩,Z2113,Z3463⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5430 u26 26) u90 90) u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1141,Z6997,Z1141,Z1141⟩,(R u38 Z2353 38),Z3773⟩,⟨⟨(R u79 Z550 79),(R (R Z5957 u4 4) u68 68),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,(R Z7395 u118 118),Z1490,Z1490⟩,(R u49 Z2610 49),(R Z4250 u126 126)⟩,⟨⟨(R u15 Z726 15),(R (R Z6738 u4 4) u68 68),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1925 38),Z7714,(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z2986,(R (R Z4813 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5228 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1019 u68 68) u88 88),(R (R Z6847 u4 4) u68 68),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,Z2154,Z3553⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R (R (R Z5543 u26 26) u90 90) u100 100),(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1195,(R Z7085 u88 88),Z1195,Z1195⟩,(R (R (R Z2400 u102 102) u112 112) u126 126),Z3848⟩,⟨⟨(R u108 Z610 108),(R Z6095 u118 118),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z7497 u88 88),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,(R (R (R Z2694 u100 100) u120 120) u124 124),(R (R (R Z4382 u26 26) u90 90) u100 100)⟩,⟨⟨Z758,(R (R Z6755 u4 4) u68 68),Z758,Z758⟩,⟨(R u38 Z1942 38),Z7767,(R u38 Z1942 38),(R u38 Z1942 38)⟩,Z3073,(R (R Z4902 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u38 Z251 38),(R Z5295 u120 120),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1072,(R (R (R Z6867 u4 4) u68 68) u118 118),Z1072,Z1072⟩,Z2180,Z3639⟩,⟨⟨Z459,(R (R (R Z5576 u26 26) u90 90) u126 126),Z459,Z459⟩,⟨Z1364,(R Z7188 u88 88),Z1364,Z1364⟩,(R u113 Z2527 113),Z3880⟩,⟨⟨(R u79 Z660 79),Z6571,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1736,(R Z7530 u88 88),Z1736,Z1736⟩,Z2768,Z4424⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6776 u4 4) u68 68),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z2031 38),Z7829,(R u38 Z2031 38),(R u38 Z2031 38)⟩,(R Z3200 u64 64),(R (R Z4971 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5103 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,(R (R (R Z6803 u4 4) u68 68) u88 88),Z948,Z948⟩,(R (R (R Z2080 u102 102) u112 112) u120 120),Z3417⟩,⟨⟨Z300,(R Z5342 u100 100),Z300,Z300⟩,⟨Z1094,(R Z6932 u88 88),Z1094,Z1094⟩,Z2326,Z3735⟩,⟨⟨(R Z511 u90 90),(R (R (R Z5787 u100 100) u120 120) u126 126),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z1428,Z7274,Z1428,Z1428⟩,(R u49 Z2551 49),(R (R Z4199 u26 26) u90 90)⟩,⟨⟨Z712,(R (R Z6725 u4 4) u68 68),Z712,Z712⟩,⟨Z1824,Z7614,Z1824,Z1824⟩,Z2912,(R Z4765 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5202,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z975,(R (R Z6831 u4 4) u68 68),Z975,Z975⟩,Z2130,Z3489⟩,⟨⟨Z353,(R (R Z5514 u26 26) u90 90),Z353,Z353⟩,⟨Z1167,Z7012,Z1167,Z1167⟩,(R u38 Z2359 38),Z3813⟩,⟨⟨(R u79 Z557 79),(R (R Z5991 u4 4) u68 68),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z7408 u88 88),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R (R Z2645 u119 119) u123 123),Z4264⟩,⟨⟨(R u15 Z731 15),(R (R Z6742 u4 4) u68 68),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1930 38),(R Z7728 u118 118),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R Z2991 u26 26),(R (R Z4819 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5232 u26 26) u90 90) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1023,(R (R Z6853 u4 4) u68 68),Z1023,Z1023⟩,(R u108 Z2163 108),Z3575⟩,⟨⟨(R u1 Z424 1),(R (R (R (R Z5547 u26 26) u90 90) u100 100) u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1248,(R Z7092 u88 88),Z1248,Z1248⟩,(R u63 (R u15 Z2421 15) 63),Z3860⟩,⟨⟨(R u15 Z621 15),Z6199,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7510 u88 88) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R (R Z2699 u100 100) u120 120) u124 124),(R (R Z4396 u26 26) u90 90)⟩,⟨⟨(R u15 Z763 15),(R (R Z6761 u4 4) u68 68),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1948 38),Z7795,(R u38 Z1948 38),(R u38 Z1948 38)⟩,(R (R Z3096 u44 44) u64 64),(R Z4920 u126 126)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R Z5307 u112 112) u120 120),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1077,(R (R Z6873 u4 4) u68 68),Z1077,Z1077⟩,(R Z2212 u44 44),Z3651⟩,⟨⟨(R Z482 u26 26),(R (R (R Z5580 u26 26) u90 90) u126 126),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1370,(R Z7200 u118 118),Z1370,Z1370⟩,(R u113 Z2531 113),Z3884⟩,⟨⟨Z679,Z6619,Z679,Z679⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z7544 u88 88) u118 118),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u63 Z2811 63),(R Z4512 u126 126)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6781 u4 4) u68 68),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2035,(R Z7838 u118 118),Z2035,Z2035⟩,(R u63 Z3238 63),(R (R (R Z4976 u26 26) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5111 u26 26) u90 90) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z952,(R (R Z6811 u4 4) u68 68),Z952,Z952⟩,Z2086,Z3434⟩,⟨⟨(R u15 Z309 15),(R (R Z5381 u100 100) u126 126),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1110,(R Z6951 u88 88),Z1110,Z1110⟩,(R Z2343 u111 111),Z3759⟩,⟨⟨(R u15 Z518 15),(R (R Z5849 u112 112) u126 126),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,Z7279,Z1452,Z1452⟩,(R u113 Z2575 113),Z4224⟩,⟨⟨Z716,(R (R Z6730 u4 4) u68 68),Z716,Z716⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z7683 u118 118),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,(R u49 Z2932 49),Z4776⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z5207 u126 126),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z983,(R (R (R Z6837 u4 4) u68 68) u118 118),Z983,Z983⟩,Z2136,Z3496⟩,⟨⟨Z377,(R (R (R Z5519 u26 26) u90 90) u124 124),Z377,Z377⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z7018,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,(R u38 Z2363 38),Z3827⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R Z6007 u4 4) u68 68),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1520,Z7467,Z1520,Z1520⟩,Z2656,(R (R Z4314 u26 26) u90 90)⟩,⟨⟨(R u15 Z741 15),(R (R Z6747 u4 4) u68 68),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1934 38),(R Z7746 u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R (R Z3015 u90 90) u124 124),(R (R (R Z4824 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5248 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1051,(R (R Z6857 u4 4) u68 68),Z1051,Z1051⟩,Z2167,Z3589⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1274,Z7134,Z1274,Z1274⟩,(R Z2478 u64 64),Z3866⟩,⟨⟨(R u79 Z645 79),(R Z6391 u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7519 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2719 49),(R (R (R Z4410 u26 26) u90 90) u120 120)⟩,⟨⟨(R u79 Z786 79),(R (R (R Z6765 u4 4) u68 68) u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2004,(R Z7813 u118 118),Z2004,Z2004⟩,(R u63 Z3127 63),(R Z4942 u100 100)⟩⟩,⟨⟨⟨Z276,(R Z5317 u100 100),Z276,Z276⟩,⟨Z1081,(R (R (R Z6881 u4 4) u68 68) u118 118),Z1081,Z1081⟩,(R u108 Z2224 108),Z3680⟩,⟨⟨Z486,(R (R (R (R Z5584 u26 26) u90 90) u120 120) u124 124),Z486,Z486⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z7212 u88 88),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,(R u113 Z2535 113),(R (R Z3994 u26 26) u90 90)⟩,⟨⟨Z690,(R Z6695 u118 118),Z690,Z690⟩,⟨Z1770,(R (R Z7550 u88 88) u118 118),Z1770,Z1770⟩,(R u63 Z2824 63),(R Z4640 u120 120)⟩,⟨⟨(R Z889 u26 26),(R (R Z6789 u4 4) u68 68),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2040,(R Z7851 u118 118),Z2040,Z2040⟩,Z3318,(R Z5050 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5068,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z913,(R (R (R Z6795 u4 4) u68 68) u88 88),Z913,Z913⟩,(R u38 Z2045 38),Z3342⟩,⟨⟨Z290,(R (R Z5333 u26 26) u90 90),Z290,Z290⟩,⟨Z1087,Z6902,Z1087,Z1087⟩,(R (R u108 (R Z2292 u100 100) 108) u124 124),Z3703⟩,⟨⟨Z500,(R (R Z5770 u100 100) u112 112),Z500,Z500⟩,⟨Z1403,Z7245,Z1403,Z1403⟩,(R u49 Z2543 49),(R (R Z4068 u26 26) u90 90)⟩,⟨⟨Z702,(R (R (R Z6717 u4 4) u68 68) u88 88),Z702,Z702⟩,⟨Z1791,(R Z7556 u88 88),Z1791,Z1791⟩,Z2875,(R (R Z4712 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5186 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z966,(R (R Z6822 u4 4) u68 68),Z966,Z966⟩,Z2108,Z3456⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5427 u26 26) u90 90) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1128 u88 88) u118 118),Z6981,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,(R u38 Z2350 38),Z3764⟩,⟨⟨(R u79 Z543 79),(R (R (R Z5870 u112 112) u120 120) u126 126),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1478,(R Z7292 u118 118),Z1478,Z1478⟩,(R u49 Z2597 49),(R Z4242 u120 120)⟩,⟨⟨Z721,(R (R Z6735 u4 4) u68 68),Z721,Z721⟩,⟨(R Z1919 u102 102),Z7708,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2965,(R Z4789 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5223 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,(R (R Z6844 u4 4) u68 68),Z1005,Z1005⟩,Z2145,Z3525⟩,⟨⟨(R Z401 u68 68),(R (R (R Z5529 u26 26) u90 90) u120 120),(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1189,(R Z7036 u118 118),Z1189,Z1189⟩,(R (R (R Z2395 u102 102) u112 112) u126 126),Z3832⟩,⟨⟨(R u108 Z601 108),(R (R Z6027 u4 4) u68 68),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7485,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2666,(R (R Z4372 u26 26) u90 90)⟩,⟨⟨(R u79 Z748 79),(R (R Z6752 u4 4) u68 68),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1939 38),(R Z7764 u118 118),(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u63 Z3025 63),(R Z4897 u126 126)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5276 u100 100) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1063,(R (R Z6863 u4 4) u68 68),Z1063,Z1063⟩,(R u108 Z2177 108),Z3620⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5571 u26 26) u90 90) u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1287,(R Z7156 u118 118),Z1287,Z1287⟩,(R u49 Z2524 49),Z3876⟩,⟨⟨(R u79 Z657 79),Z6539,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1725 38),(R Z7527 u88 88),(R u38 Z1725 38),(R u38 Z1725 38)⟩,Z2762,(R (R (R Z4416 u26 26) u90 90) u124 124)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6772 u4 4) u68 68),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2028 u111 111) u119 119),Z7820,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,Z3196,(R (R Z4966 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5085 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R (R (R Z6799 u4 4) u68 68) u88 88),Z922,Z922⟩,Z2050,Z3399⟩,⟨⟨(R Z297 u102 102),(R (R (R Z5337 u26 26) u90 90) u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1091,Z6910,Z1091,Z1091⟩,Z2300,Z3716⟩,⟨⟨(R Z508 u90 90),(R (R Z5779 u100 100) u112 112),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R (R Z1420 u26 26) u32 32),Z7266,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,(R u49 Z2548 49),Z4192⟩,⟨⟨Z707,(R (R Z6722 u4 4) u68 68),Z707,Z707⟩,⟨(R Z1815 u100 100),(R Z7565 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2883 u64 64),Z4751⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5198 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z971,(R (R (R Z6827 u4 4) u68 68) u118 118),Z971,Z971⟩,Z2116,Z3465⟩,⟨⟨(R u79 Z343 79),(R (R Z5470 u100 100) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1150,(R Z6999 u118 118),Z1150,Z1150⟩,(R u38 Z2356 38),Z3774⟩,⟨⟨(R u79 Z551 79),(R (R Z5959 u4 4) u68 68),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z7400 u88 88),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u113 Z2623 113),(R Z4252 u126 126)⟩,⟨⟨(R u15 Z727 15),(R (R Z6739 u4 4) u68 68),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1927 38),(R Z7716 u118 118),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R Z2988 u26 26),(R (R Z4814 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z5229 u26 26) u90 90),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1020 u68 68),(R (R Z6848 u4 4) u68 68),(R Z1020 u68 68),(R Z1020 u68 68)⟩,Z2155,Z3559⟩,⟨⟨Z406,(R (R (R Z5544 u26 26) u90 90) u100 100),Z406,Z406⟩,⟨Z1198,(R Z7088 u88 88),Z1198,Z1198⟩,(R u63 (R u15 Z2411 15) 63),Z3849⟩,⟨⟨(R Z612 u68 68),Z6135,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z7498 u88 88),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,(R (R Z2695 u120 120) u124 124),(R (R (R Z4384 u26 26) u90 90) u100 100)⟩,⟨⟨(R u15 Z759 15),(R (R Z6756 u4 4) u68 68),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1943 38),(R Z7768 u118 118),(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z3086,(R (R Z4907 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u38 Z256 38),(R Z5296 u124 124),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1074,(R (R Z6868 u4 4) u68 68),Z1074,Z1074⟩,Z2187,Z3641⟩,⟨⟨Z460,(R (R (R Z5577 u26 26) u90 90) u112 112),Z460,Z460⟩,⟨Z1366,Z7190,Z1366,Z1366⟩,(R u113 Z2528 113),Z3881⟩,⟨⟨Z669,Z6579,Z669,Z669⟩,⟨Z1758,(R Z7539 u88 88),Z1758,Z1758⟩,(R u38 Z2769 38),(R Z4468 u126 126)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z6777 u4 4) u68 68) u118 118),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z2032 38),(R Z7830 u118 118),(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R Z3201 u64 64),(R (R Z4973 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5105 u26 26) u90 90) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z949,(R (R (R (R Z6804 u4 4) u68 68) u88 88) u118 118),Z949,Z949⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3418⟩,⟨⟨(R u15 Z302 15),(R (R Z5378 u100 100) u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1095,(R Z6944 u118 118),Z1095,Z1095⟩,Z2330,Z3739⟩,⟨⟨Z512,(R (R Z5832 u112 112) u120 120),Z512,Z512⟩,⟨(R u96 Z1437 96),Z7275,(R u96 Z1437 96),(R u96 Z1437 96)⟩,(R u113 Z2569 113),(R (R Z4200 u26 26) u90 90)⟩,⟨⟨Z713,(R (R Z6727 u4 4) u68 68),Z713,Z713⟩,⟨Z1830,Z7629,Z1830,Z1830⟩,(R u49 Z2920 49),Z4769⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5204 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z977,(R (R Z6832 u4 4) u68 68),Z977,Z977⟩,Z2131,Z3491⟩,⟨⟨Z356,(R (R Z5516 u26 26) u90 90),Z356,Z356⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z7014 u118 118),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,Z2360,Z3814⟩,⟨⟨Z562,(R (R Z5995 u4 4) u68 68),Z562,Z562⟩,⟨Z1500,(R (R Z7409 u88 88) u118 118),Z1500,Z1500⟩,Z2647,(R Z4304 u120 120)⟩,⟨⟨(R u15 Z732 15),(R (R Z6744 u4 4) u68 68),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1931 38),Z7731,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R (R Z3012 u124 124) u126 126),(R (R Z4821 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5233 u26 26) u90 90) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1025,(R (R (R Z6854 u4 4) u68 68) u118 118),Z1025,Z1025⟩,(R u108 Z2164 108),Z3579⟩,⟨⟨(R u1 Z426 1),(R (R (R (R Z5548 u26 26) u90 90) u100 100) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1259 u26 26),(R Z7094 u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R (R Z2475 u44 44) u64 64),Z3861⟩,⟨⟨(R u15 Z622 15),Z6203,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7512 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2700,(R (R Z4400 u26 26) u90 90)⟩,⟨⟨(R u15 Z765 15),(R (R (R Z6762 u4 4) u68 68) u118 118),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1977,Z7799,Z1977,Z1977⟩,(R (R Z3097 u44 44) u64 64),Z4921⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z5309 u112 112) u126 126),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1078,(R (R Z6878 u4 4) u68 68),Z1078,Z1078⟩,(R Z2214 u44 44),Z3654⟩,⟨⟨(R Z483 u26 26),(R (R (R (R Z5581 u26 26) u90 90) u112 112) u120 120),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1375,(R Z7203 u88 88),Z1375,Z1375⟩,(R u113 Z2532 113),Z3885⟩,⟨⟨Z682,(R Z6623 u118 118),Z682,Z682⟩,⟨(R Z1762 u100 100),(R Z7545 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u63 Z2814 63),(R Z4560 u100 100)⟩,⟨⟨(R Z885 u26 26),(R (R Z6782 u4 4) u68 68),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2037,Z7839,Z2037,Z2037⟩,(R u63 Z3241 63),(R (R (R Z4977 u26 26) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5112 u26 26) u90 90) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z960,(R (R Z6814 u4 4) u68 68),Z960,Z960⟩,Z2095,Z3437⟩,⟨⟨(R u15 Z317 15),(R (R Z5415 u120 120) u124 124),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1119,(R Z6952 u88 88),Z1119,Z1119⟩,(R (R Z2344 u111 111) u125 125),Z3760⟩,⟨⟨(R u15 Z519 15),(R (R Z5850 u120 120) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1466,(R Z7288 u118 118),Z1466,Z1466⟩,(R u113 Z2576 113),Z4232⟩,⟨⟨Z717,(R (R Z6731 u4 4) u68 68),Z717,Z717⟩,⟨Z1871,(R Z7687 u118 118),Z1871,Z1871⟩,(R u113 Z2946 113),(R Z4780 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5208 u26 26) u90 90),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z985,(R (R Z6839 u4 4) u68 68),Z985,Z985⟩,Z2141,Z3498⟩,⟨⟨(R Z378 u4 4),(R (R (R Z5520 u26 26) u90 90) u126 126),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1183,(R Z7020 u118 118),Z1183,Z1183⟩,Z2364,Z3828⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z6013 u4 4) u68 68),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u96 Z1528 96),Z7470,(R u96 Z1528 96),(R u96 Z1528 96)⟩,Z2658,(R (R Z4315 u26 26) u90 90)⟩,⟨⟨(R u79 Z742 79),(R (R Z6748 u4 4) u68 68),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1935 38),Z7750,(R u38 Z1935 38),(R u38 Z1935 38)⟩,(R (R (R Z3017 u90 90) u124 124) u126 126),(R (R (R Z4825 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5269 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1052,(R (R Z6859 u4 4) u68 68),Z1052,Z1052⟩,(R u108 Z2173 108),Z3591⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5563 u26 26) u90 90) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1282 u90 90),Z7142,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R (R Z2479 u44 44) u64 64),Z3868⟩,⟨⟨(R u79 Z646 79),(R (R Z6395 u88 88) u118 118),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7520 u88 88) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2745 113),(R (R (R Z4412 u26 26) u90 90) u120 120)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z6767 u4 4) u68 68),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2007,Z7814,Z2007,Z2007⟩,(R u63 Z3128 63),(R Z4948 u112 112)⟩⟩,⟨⟨⟨Z281,(R (R Z5327 u26 26) u90 90),Z281,Z281⟩,⟨Z1082,(R (R Z6882 u4 4) u68 68),Z1082,Z1082⟩,(R (R Z2241 u111 111) u123 123),Z3683⟩,⟨⟨Z489,(R (R (R (R Z5585 u26 26) u90 90) u120 120) u126 126),Z489,Z489⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z7213 u88 88) u118 118),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u113 Z2537 113),(R (R Z3995 u26 26) u90 90)⟩,⟨⟨Z691,(R Z6703 u118 118),Z691,Z691⟩,⟨Z1773,(R Z7551 u88 88),Z1773,Z1773⟩,(R u63 Z2826 63),(R Z4648 u126 126)⟩,⟨⟨Z902,(R (R Z6790 u4 4) u68 68),Z902,Z902⟩,(R u38 Z2041 38),Z3320,(R (R Z5053 u112 112) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19844 ok19844)
