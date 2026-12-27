import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s21766 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084252369413516525592) (lf 57349) (lf 57349)) (node (lf 1319067) (lf 1098989367538212938) (lf 1319067) (lf 1319067)) (node (lf 15906463885) (lf 1098976173398556722) (lf 15906463885) (lf 15906463885)) (lf 16980353213)) (node (node (lf 11342585993) (lf 8265006121918684200988) (lf 11342585993) (lf 11342585993)) (node (lf 128655344099466) (lf 8707610877302113878028) (lf 128655344099466) (lf 128655344099466)) (lf 15101272279) (lf 3162419)) (node (node (lf 720655664502898824) (lf 1116994970222805044) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 801722102901522452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123709823844512) (lf 3375457)) (node (node (lf 84122774184073) (lf 9298140915524447191126) (lf 84122774184073) (lf 84122774184073)) (node (lf 139101174472861) (lf 1062942977796210730) (lf 139101174472861) (lf 139101174472861)) (lf 62129722695761) (lf 7084252365015470014480))) (node (node (node (lf 1089541) (lf 9150368770466037219352) (lf 1089541) (lf 1089541)) (node (lf 6509830161) (lf 8707493781512778776584) (lf 6509830161) (lf 6509830161)) (node (lf 62128917192783) (lf 1062950674377605176) (lf 62128917192783) (lf 62128917192783)) (lf 2072769)) (node (node (lf 13624270987) (lf 1080959579355742254) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 76972793659404) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 51133398278219) (lf 3440955)) (node (node (lf 12013723795) (lf 1117010363385823284) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 828753594659766310) (lf 35737953542169) (lf 35737953542169)) (lf 1876069) (lf 3375473)) (node (node (lf 3959660571) (lf 76972189679628) (lf 3959660571) (lf 3959660571)) (node (lf 106115557171361) (lf 101160438923312) (lf 106115557171361) (lf 106115557171361)) (lf 16443662515) (lf 783705503489703952))) (node (node (node (lf 2617319431) (lf 9150449835259330035736) (lf 2617319431) (lf 2617319431)) (node (lf 1376388) (lf 1062924286098276360) (lf 1376388) (lf 1376388)) (node (lf 16309248211) (lf 1062968266563715140) (lf 16309248211) (lf 16309248211)) (lf 3326217)) (node (node (lf 1140973579) (lf 1117005968560816206) (lf 1140973579) (lf 1140973579)) (node (lf 7583703057) (lf 846753702739410956) (lf 7583703057) (lf 7583703057)) (lf 53332555816989) (lf 3162439)) (node (node (lf 10268876947) (lf 9150593966940080570422) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550600218) (lf 1062940778772856870) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15503777959) (lf 3219847)) (node (node (lf 18143888187405) (lf 108858027065392) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 5369266224) (lf 1630279) (lf 1630279)) (lf 8121147479) (lf 7084369458605781860368))) (node (node (node (lf 1188959098322862084) (lf 1080956280015552540) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1035927981128999046) (lf 6124985642184786214924) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1761367) (lf 3391773)) (node (node (lf 1187857) (lf 7600923345159537033262) (lf 1187857) (lf 1187857)) (node (lf 133053390676114) (lf 765693303735009300) (lf 133053390676114) (lf 133053390676114)) (lf 1843421) (lf 3162451)) (node (node (lf 12282159239) (lf 8043744299713359953998) (lf 12282159239) (lf 12282159239)) (node (lf 4094124061) (lf 6936804527508742930474) (lf 4094124061) (lf 4094124061)) (lf 8389533805) (lf 981902379597906006)) (node (node (lf 121508719730837) (lf 103360469008444) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663051) (lf 129749620490288) (lf 1663051) (lf 1663051)) (lf 8389615731) (lf 9298086833846011674640)))) (node (node (node (node (lf 548869) (lf 9150287705672744402968) (lf 548869) (lf 548869)) (node (lf 1269903) (lf 990910671653404760) (lf 1269903) (lf 1269903)) (node (lf 15839346828) (lf 7969840217733447778360) (lf 15839346828) (lf 15839346828)) (lf 139104127525053)) (node (node (lf 1006739467) (lf 8043708243428550230044) (lf 1006739467) (lf 1006739467)) (node (lf 4093992973) (lf 6936741460621285212172) (lf 4093992973) (lf 4093992973)) (lf 15101272279) (lf 3391797)) (node (node (lf 87970662154376) (lf 981890277923356724) (lf 87970662154376) (lf 87970662154376)) (node (lf 100617327796375) (lf 846758099175309332) (lf 100617327796375) (lf 100617327796375)) (lf 942183) (lf 3490145)) (node (node (lf 119307817394325) (lf 9150666042126304673878) (lf 119307817394325) (lf 119307817394325)) (node (lf 138551150198940) (lf 97861098684464) (lf 138551150198940) (lf 138551150198940)) (lf 13577312605488510992432) (lf 8855139796094808195088))) (node (node (node (lf 1409392645) (lf 1080947480969248792) (lf 1409392645) (lf 1409392645)) (node (lf 12953329821) (lf 6936723444023752441864) (lf 12953329821) (lf 12953329821)) (node (lf 1513271053890756686) (lf 9002983986652628320312) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1974497)) (node (node (lf 1140957189) (lf 136350717116468) (lf 1140957189) (lf 1140957189)) (node (lf 11745444006) (lf 6936804511016068513804) (lf 11745444006) (lf 11745444006)) (lf 104575551798932480008470554) (lf 3408193)) (node (node (lf 14161436819) (lf 1117015860944044084) (lf 14161436819) (lf 14161436819)) (node (lf 11511308765289750364184) (lf 990883183661023270) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 7852630117) (lf 3506545)) (node (node (lf 10537361555) (lf 76972794044428) (lf 10537361555) (lf 10537361555)) (node (lf 565315) (lf 1062950674377408560) (lf 565315) (lf 565315)) (lf 68727597867123) (lf 9150368766067990708240))) (node (node (node (lf 10134560903) (lf 8855364980474223640600) (lf 10134560903) (lf 10134560903)) (node (lf 1867908) (lf 8707691939896383438856) (lf 1867908) (lf 1867908)) (node (lf 8929206034056095482002) (lf 118754235842640) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3490065)) (node (node (lf 5301723143) (lf 1080983768611553370) (lf 5301723143) (lf 5301723143)) (node (lf 32439284441139) (lf 76972793823244) (lf 32439284441139) (lf 32439284441139)) (lf 1567305453124927516) (lf 3162443)) (node (node (lf 10268876933) (lf 8043744288718243676218) (lf 10268876933) (lf 10268876933)) (node (lf 846779546229620890) (lf 1062940778773151782) (lf 846779546229620890) (lf 846779546229620890)) (lf 1621361844068098150) (lf 3473789)) (node (node (lf 51131384569869) (lf 120952655151152) (lf 51131384569869) (lf 51131384569869)) (node (lf 15503843527) (lf 6979878960) (lf 15503843527) (lf 15503843527)) (lf 66528440393833) (lf 9297978747454954586128))) (node (node (node (lf 92918464454791) (lf 8264925057125391384604) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168335497) (lf 6936642381429482881036) (lf 101716168335497) (lf 101716168335497)) (lf 103367511432038939215052822) (lf 3440927)) (node (node (lf 18143082815497) (lf 9298023799943902789678) (lf 18143082815497) (lf 18143082815497)) (node (lf 33538661834773) (lf 9002776801278559600660) (lf 33538661834773) (lf 33538661834773)) (lf 2072797) (lf 3473751)) (node (node (lf 1253401) (lf 9298122896727891165262) (lf 1253401) (lf 1253401)) (node (lf 35738221977629) (lf 7969822195638356869162) (lf 35738221977629) (lf 35738221977629)) (lf 16980517101) (lf 684626311687372816)) (node (node (lf 8117414157133615939732) (lf 118753631862852) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12175328519691862294538) (lf 1062968266563715120) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 2072701) (lf 9298122862643030704144)))) (node (node (node (node (lf 1106053) (lf 864783497632940056) (lf 1106053) (lf 1106053)) (node (lf 2214830105) (lf 6124949611188743929864) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929465358) (lf 101160439021624) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1007711)) (node (node (lf 2885804043) (lf 8265123215508996046876) (lf 2885804043) (lf 2885804043)) (node (lf 7315365937) (lf 801717702841729036) (lf 7315365937) (lf 7315365937)) (lf 15101272217) (lf 3408183)) (node (node (lf 3422724115) (lf 1135012667535654964) (lf 3422724115) (lf 3422724115)) (node (lf 100617260679318) (lf 1098959680724140052) (lf 100617260679318) (lf 100617260679318)) (lf 1925349) (lf 3309923)) (node (node (lf 119309428007049) (lf 9150666047623862812768) (lf 119309428007049) (lf 119309428007049)) (node (lf 516151) (lf 972875381952888880) (lf 516151) (lf 516151)) (lf 1990771) (lf 92368640835600))) (node (node (node (lf 10000343173) (lf 8264961083723387158552) (lf 10000343173) (lf 10000343173)) (node (lf 15100813465) (lf 8707628889501600137224) (lf 15100813465) (lf 15100813465)) (node (lf 1513271053890756624) (lf 1062952873400762428) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 3162371)) (node (node (lf 9731940491) (lf 1080966176425508922) (lf 9731940491) (lf 9731940491)) (node (lf 4362477615) (lf 7748461250260765179916) (lf 4362477615) (lf 4362477615)) (lf 120410684874907) (lf 3522881)) (node (node (lf 29139004465157) (lf 1135043453861691444) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288604825) (lf 6936804525309719674918) (lf 106115288604825) (lf 106115288604825)) (lf 1941733) (lf 3309941)) (node (node (lf 12550627475) (lf 81370236354580) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 103359462211632) (lf 1630403) (lf 1630403)) (lf 13724936103172250681444) (lf 864770297587728400))) (node (node (node (lf 13355835527) (lf 8855419023669752184856) (lf 13355835527) (lf 13355835527)) (node (lf 10847144912192639614982) (lf 846751503716155400) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16443482329) (lf 1099008059235991632) (lf 16443482329) (lf 16443482329)) (lf 3293461)) (node (node (lf 11745239183) (lf 1117024660258488432) (lf 11745239183) (lf 11745239183)) (node (lf 92487031319406406267060242) (lf 76972793921548) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 15101305051) (lf 3408207)) (node (node (lf 5838675991) (lf 8855365002464456196160) (lf 5838675991) (lf 5838675991)) (node (lf 102816283967642) (lf 846770192460939306) (lf 102816283967642) (lf 102816283967642)) (lf 7315742795) (lf 3383707)) (node (node (lf 85837127663781805736230924) (lf 129749620613168) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466157489704943750) (lf 1062958370958917680) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 66527500640313) (lf 8265006115321614434320))) (node (node (node (lf 11342520455) (lf 1008892084880834588) (lf 11342520455) (lf 11342520455)) (node (lf 3959808043) (lf 9002677717688710758412) (lf 3959808043) (lf 3959808043)) (lf 118761685827734) (lf 3309863)) (node (node (lf 44532435656713) (lf 9150593962542034059310) (lf 44532435656713) (lf 44532435656713)) (node (lf 64325524332597) (lf 81368424251412) (lf 64325524332597) (lf 64325524332597)) (lf 794719) (lf 3227993)) (node (node (lf 48929945329673) (lf 9298140911126400680014) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723839311901) (lf 846770192997908522) (lf 68723839311901) (lf 68723839311901)) (lf 7584211023) (lf 8264825971336519286800)) (node (node (lf 270359) (lf 134148203995204) (lf 270359) (lf 270359)) (node (lf 13893197963) (lf 1098999263142838320) (lf 13893197963) (lf 13893197963)) (lf 68727329235005) (lf 9298140877041540218896)))) (node (node (node (node (lf 1138823) (lf 1116985076766146584) (lf 1138823) (lf 1138823)) (node (lf 2214797329) (lf 6936606350433440595976) (lf 2214797329) (lf 2214797329)) (node (lf 13893189830) (lf 8707755016679445807160) (lf 13893189830) (lf 13893189830)) (lf 14093861976347205419070)) (node (node (lf 10403029131) (lf 9298167905236374257692) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 891789696731316236) (lf 1433647) (lf 1433647)) (lf 16711950553) (lf 3178809)) (node (node (lf 10134659219) (lf 1117005965339246644) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 6936741474914936373286) (lf 66524279136309) (lf 66524279136309)) (lf 1990887) (lf 3309929)) (node (node (lf 7969822186296669536392) (lf 74773166587912) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11806208975238779568176) (lf 1098976173398310960) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7852679219) (lf 1008898685172187152))) (node (node (node (lf 1220741) (lf 9150422813661565763608) (lf 1220741) (lf 1220741)) (node (lf 319523) (lf 74771354484744) (lf 319523) (lf 319523)) (node (lf 12470512453668770955282) (lf 1098981670956695612) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3350935)) (node (node (lf 10537279629) (lf 1116998271979421760) (lf 10537279629) (lf 10537279629)) (node (lf 62126769446959) (lf 9002839847275296391180) (lf 62126769446959) (lf 62126769446959)) (lf 120960977551514) (lf 3227973)) (node (node (lf 10182836929063844724740) (lf 8043744286519220420662) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1116998273120780440) (lf 846767993974652966) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 7986815079) (lf 3449251)) (node (node (lf 1286173) (lf 93464864260138) (lf 1286173) (lf 1286173)) (node (lf 178125514752004) (lf 103361072824368) (lf 178125514752004) (lf 178125514752004)) (lf 13724936103172250566708) (lf 1008885487811067920))) (node (node (node (lf 7305658333200028598407) (lf 9150593950447406153752) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100616656707719) (lf 1062924286098538504) (lf 100616656707719) (lf 100616656707719)) (node (lf 120960776290452) (lf 1099008059235991656) (lf 120960776290452) (lf 120960776290452)) (lf 3424537)) (node (node (lf 11745222791) (lf 1080959575597154350) (lf 11745222791) (lf 11745222791)) (node (lf 133603213598867) (lf 1062926485121990668) (lf 133603213598867) (lf 133603213598867)) (lf 14832853149) (lf 3211601)) (node (node (lf 12282175639) (lf 9150593972437638709312) (lf 12282175639) (lf 12282175639)) (node (lf 68723839311931) (lf 990885382684278826) (lf 68723839311931) (lf 68723839311931)) (lf 15906726059) (lf 3539327)) (node (node (lf 103914654638229) (lf 846777889243758648) (lf 103914654638229) (lf 103914654638229)) (node (lf 1622152) (lf 115454224498736) (lf 1622152) (lf 1622152)) (lf 16712114393) (lf 7896134284241535614992))) (node (node (node (lf 10268778629) (lf 8264961085922410414108) (lf 10268778629) (lf 10268778629)) (node (lf 129205167055019) (lf 6936723446222775697420) (lf 129205167055019) (lf 129205167055019)) (lf 53332287348761) (lf 3359023)) (node (node (lf 82209907429036952849072136) (lf 1008906378532012084) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11363716799950966136882) (lf 990873288056373268) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 1843297) (lf 3178845)) (node (node (lf 84628054252200188107210772) (lf 9298239990318203011150) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107741) (lf 909820588183814186) (lf 8389107741) (lf 8389107741)) (lf 1974385) (lf 756690508969115664)) (node (node (lf 778267) (lf 945866978798223434) (lf 778267) (lf 778267)) (node (lf 120410416439435) (lf 828760193340211250) (lf 120410416439435) (lf 120410416439435)) (lf 14020088509751603462204) (lf 9150666003643397701648))))) (node (node (node (node (node (lf 90117) (lf 8043483061248158040088) (lf 90117) (lf 90117)) (node (lf 1319063) (lf 115455701016658) (lf 1319063) (lf 1319063)) (node (lf 15906611341) (lf 1062947375842918450) (lf 15906611341) (lf 15906611341)) (lf 139104664527069)) (node (node (lf 11342651529) (lf 8855301932278463594524) (lf 11342651529) (lf 11342651529)) (node (lf 4094042155) (lf 9002758782482003574796) (lf 4094042155) (lf 4094042155)) (lf 1777879) (lf 3309875)) (node (node (lf 79724123619464) (lf 1135009369000722484) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407757334) (lf 828743700665794580) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 843877) (lf 3408225)) (node (node (lf 119307280507029) (lf 8855446079352376918102) (lf 119307280507029) (lf 119307280507029)) (node (lf 105565801365660) (lf 1062942977796407338) (lf 105565801365660) (lf 105565801365660)) (lf 62129722695729) (lf 7600761199080276983824))) (node (node (node (lf 872488965) (lf 819738698689445912) (lf 872488965) (lf 872488965)) (node (lf 6510092321) (lf 9002641686692668473352) (lf 6510092321) (lf 6510092321)) (node (lf 53331750412305) (lf 1098979471933440056) (lf 53331750412305) (lf 53331750412305)) (lf 2040049)) (node (node (lf 11476885643) (lf 1116988376374771758) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 1062926485121531916) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 67626206978131) (lf 3506491)) (node (node (lf 14161207443) (lf 1080983764853276724) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023605) (lf 846767993437683750) (lf 66524816023605) (lf 66524816023605)) (lf 7315726437) (lf 3441009)) (node (node (lf 6107144219) (lf 76972189843468) (lf 6107144219) (lf 6107144219)) (node (lf 12953559225) (lf 972878680487821360) (lf 12953559225) (lf 12953559225)) (lf 16309182643) (lf 7084333429808762830864))) (node (node (node (lf 4764803079) (lf 7896134288639582126104) (lf 4764803079) (lf 4764803079)) (node (lf 1867944) (lf 1098953083654111240) (lf 1867944) (lf 1867944)) (node (lf 14698569875) (lf 129749620686916) (lf 14698569875) (lf 14698569875)) (lf 3326221)) (node (node (lf 3154255887) (lf 1008923975550238806) (lf 3154255887) (lf 3154255887)) (node (lf 62126769446929) (lf 8707709956493916209164) (lf 62126769446929) (lf 62126769446929)) (lf 68725718605853) (lf 3211591)) (node (node (lf 10537312403) (lf 9150666024534118629430) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648939) (lf 91266445082662) (lf 103916399648939) (lf 103916399648939)) (lf 66528037642343) (lf 3375485)) (node (node (lf 33537050976269) (lf 5369225264) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504854511682) (lf 115454224400432) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8121147447) (lf 8264961079325340647440))) (node (node (node (lf 1188963496369373188) (lf 1116985077034582044) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1035927981531652230) (lf 6272559594774731063308) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 48934106587159) (lf 3490077)) (node (node (lf 9346855575561) (lf 8265006131814288850990) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538930286643) (lf 6789167512429386874900) (lf 33538930286643) (lf 33538930286643)) (lf 15101304989) (lf 3277139)) (node (node (lf 14429642887) (lf 8265105228598277226574) (lf 14429642887) (lf 14429642887)) (node (lf 8389107771) (lf 828755794488393770) (lf 8389107771) (lf 8389107771)) (lf 13429788193594314408036) (lf 5756068777307456864272)) (node (node (lf 121508719730829) (lf 108858027065412) (lf 121508719730829) (lf 121508719730829)) (node (lf 12175328519692063694914) (lf 134148203872304) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 8389615707) (lf 8043744265628499492880)))) (node (node (node (node (lf 90119) (lf 9297861658262689251352) (lf 90119) (lf 90119)) (node (lf 1237135) (lf 1062968266563772504) (lf 1237135) (lf 1237135)) (node (lf 129757137682572) (lf 8117414170323392626744) (lf 129757137682572) (lf 129757137682572)) (lf 1139544861982818492)) (node (node (lf 1812045835) (lf 8265069172313467502620) (lf 1812045835) (lf 1812045835)) (node (lf 7315365931) (lf 765688907030675468) (lf 7315365931) (lf 7315365931)) (lf 16711885015) (lf 3424565)) (node (node (lf 1204243) (lf 1008911876090232884) (lf 1204243) (lf 1204243)) (node (lf 828762948696850582) (lf 1062930883168206868) (lf 828762948696850582) (lf 828762948696850582)) (lf 942187) (lf 3514795)) (node (node (lf 101715094446217) (lf 9150593986731289870426) (lf 101715094446217) (lf 101715094446217)) (node (lf 138551351550108) (lf 909824986230177840) (lf 138551351550108) (lf 138551351550108)) (lf 13577312605488510795824) (lf 9150287701274697891856))) (node (node (node (lf 4630618117) (lf 1116976278525083672) (lf 4630618117) (lf 4630618117)) (node (lf 15100813469) (lf 765686706665242632) (lf 15100813469) (lf 15100813469)) (node (lf 1513262256791076880) (lf 1062950674377801784) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 1974465)) (node (node (lf 1946296333) (lf 864791195288076342) (lf 1946296333) (lf 1946296333)) (node (lf 11745443982) (lf 828739301813977100) (lf 11745443982) (lf 11745443982)) (lf 104576584825608357357961242) (lf 3440961)) (node (node (lf 7748434236364146507923) (lf 1135030259721961524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719529) (lf 91266444820518) (lf 106115288719529) (lf 106115288719529)) (lf 7315693637) (lf 3539313)) (node (node (lf 10537361547) (lf 1062926485121916940) (lf 10537361547) (lf 10537361547)) (node (lf 581699) (lf 1098979471933243440) (lf 581699) (lf 581699)) (lf 66528306159669) (lf 9297942718657935556624))) (node (node (node (lf 11208302727) (lf 8043744270026546003992) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 846751501300236296) (lf 1368103) (lf 1368103)) (node (lf 14832836819) (lf 1062968266563715152) (lf 14832836819) (lf 14832836819)) (lf 3522833)) (node (node (lf 5301985295) (lf 1117012565630582874) (lf 5301985295) (lf 5301985295)) (node (lf 63225610018867) (lf 1062926485121695756) (lf 63225610018867) (lf 63225610018867)) (lf 1567320846287716380) (lf 3195211)) (node (node (lf 10537312389) (lf 7896134310629814681664) (lf 10537312389) (lf 10537312389)) (node (lf 103366643826858) (lf 9003074048749571244070) (lf 103366643826858) (lf 103366643826858)) (lf 1621361844068098148) (lf 3506557)) (node (node (lf 85835946946058649289785356) (lf 6979838000) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13893165191) (lf 129749620391984) (lf 13893165191) (lf 13893165191)) (lf 66528306077785) (lf 7600923328666862616592))) (node (node (node (lf 9731907719) (lf 8855220867485170778140) (lf 9731907719) (lf 9731907719)) (node (lf 12416524425) (lf 666609716033650700) (lf 12416524425) (lf 12416524425)) (lf 119311441748167) (lf 3490079)) (node (node (lf 26939175837705) (lf 8855364992568851546158) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325524299827) (lf 801722100888240148) (lf 64325524299827) (lf 64325524299827)) (lf 1810589) (lf 3490135)) (node (node (lf 13745439023113) (lf 8265123242996786741326) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311925) (lf 828755796904312874) (lf 68723839311925) (lf 68723839311925)) (lf 16980484325) (lf 6715299469142098378768)) (node (node (lf 8117414157133615939724) (lf 120952655151172) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99740291233317385788735498) (lf 1098997064119550000) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 68727732084845) (lf 8265123208911926280208)))) (node (node (node (node (lf 1138821) (lf 963862689435271192) (lf 1138821) (lf 1138821)) (node (lf 2214830097) (lf 6272523563778688778248) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929432590) (lf 972878680487919672) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 974959)) (node (node (lf 2885902347) (lf 8855419025868775440412) (lf 2885902347) (lf 2885902347)) (node (lf 7315267597) (lf 828739301008605196) (lf 7315267597) (lf 7315267597)) (lf 2040025) (lf 3424567)) (node (node (lf 5570207763) (lf 963883575726948404) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 1062930883168501780) (lf 1515577) (lf 1515577)) (lf 1990885) (lf 3342691)) (node (node (lf 6789122479188201341064) (lf 9298240000213807661152) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516143) (lf 990889780730806320) (lf 516143) (lf 516143)) (lf 7986913395) (lf 819747500822282256))) (node (node (node (lf 1122437) (lf 8855256894083166552088) (lf 1122437) (lf 1122437)) (node (lf 12953329809) (lf 801715503818473480) (lf 12953329809) (lf 12953329809)) (node (lf 1728595) (lf 990895278289190972) (lf 1728595) (lf 1728595)) (lf 3187075)) (node (node (lf 10537246859) (lf 1116994973444538426) (lf 10537246859) (lf 10537246859)) (node (lf 3288719377) (lf 7969822179145682452492) (lf 3288719377) (lf 3288719377)) (lf 120960977617098) (lf 3547567)) (node (node (lf 83417800140907063963435012) (lf 8265006136212335362102) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136902151184553) (lf 7969822193439333613606) (lf 136902151184553) (lf 136902151184553)) (lf 2007269) (lf 3252619)) (node (node (lf 14698111123) (lf 1062930883168428052) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 945859281344233520) (lf 1663171) (lf 1663171)) (lf 13724936103172250681396) (lf 927820693310439440))) (node (node (node (lf 11208417415) (lf 9150566928849641881624) (lf 11208417415) (lf 11208417415)) (node (lf 100617059377319) (lf 8707709954294892953608) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832836757) (lf 1062968266563846232) (lf 14832836757) (lf 14832836757)) (lf 3326229)) (node (node (lf 13892722831) (lf 1135039058768003184) (lf 13892722831) (lf 13892722831)) (node (lf 102816619585683) (lf 1062926485121794060) (lf 102816619585683) (lf 102816619585683)) (lf 123709890977949) (lf 3457359)) (node (node (lf 5838921751) (lf 8043744292016778559552) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 93463052156970) (lf 1548349) (lf 1548349)) (lf 7315742763) (lf 3408255)) (node (node (lf 86322065875085) (lf 134148203733040) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564253833) (lf 1098987168514752560) (lf 14564253833) (lf 14564253833)) (lf 13872496543863466164280) (lf 8855301925681393827856))) (node (node (node (lf 92918464454789) (lf 1080949679992504348) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154468875) (lf 6272640659568023879692) (lf 3154468875) (lf 3154468875)) (lf 118211594469526) (lf 3326247)) (node (node (lf 44533509398537) (lf 9150666020136072118318) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325255864341) (lf 891794094777827348) (lf 64325255864341) (lf 64325255864341)) (lf 778331) (lf 3359067)) (node (node (lf 48932092846101) (lf 9150593980134220103758) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094074909) (lf 846770193803214890) (lf 4094074909) (lf 4094074909)) (lf 7584210991) (lf 8855121781696298680336)) (node (node (lf 778273) (lf 909835982755938374) (lf 778273) (lf 778273)) (node (lf 15772377291) (lf 129749620686896) (lf 15772377291) (lf 15772377291)) (lf 14020088513050675347516) (lf 8855446040869469945872)))) (node (node (node (node (lf 1204359) (lf 783709901536215064) (lf 1204359) (lf 1204359)) (node (lf 4362346521) (lf 630578719186059272) (lf 4362346521) (lf 4362346521)) (node (lf 113813011087502) (lf 8707773031077955321912) (lf 113813011087502) (lf 113813011087502)) (lf 2072825)) (node (node (lf 11476770955) (lf 9150666010240467468316) (lf 11476770955) (lf 11476770955)) (node (lf 26941189349415) (lf 76971183046668) (lf 26941189349415) (lf 26941189349415)) (lf 15101272217) (lf 3309881)) (node (node (lf 10403094675) (lf 981902372551442484) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558553) (lf 7969759143044550311974) (lf 35737953558553) (lf 35737953558553)) (lf 1990891) (lf 3244397)) (node (node (lf 7969822190145161576584) (lf 909801897895477256) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11806208975238779568160) (lf 846777889042399280) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 8255332435) (lf 1080956279210246160))) (node (node (node (lf 1105927) (lf 7896071238244798824472) (lf 1105927) (lf 1105927)) (node (lf 352291) (lf 74772159791112) (lf 352291) (lf 352291)) (node (lf 102158438020456222074355730) (lf 1062952873401057340) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 3178761)) (node (node (lf 10537246853) (lf 1135012670488936512) (lf 10537246853) (lf 10537246853)) (node (lf 62125695688721) (lf 846753700323491852) (lf 62125695688721) (lf 62125695688721)) (lf 120410617757850) (lf 3260741)) (node (node (lf 10182836931262867980292) (lf 8855401025763917086774) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1116998273120665752) (lf 846767994779959334) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 7047274567) (lf 3506553)) (node (node (lf 15944730714125) (lf 990885382885965866) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459221259480481796) (lf 1062952873400696880) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16712114419) (lf 1080943082922737680))) (node (node (node (lf 1122313) (lf 9298167903037351002136) (lf 1122313) (lf 1122313)) (node (lf 127005875314855) (lf 1098953083654373384) (lf 127005875314855) (lf 127005875314855)) (lf 134154915823764) (lf 3473689)) (node (node (lf 13892706439) (lf 1116988373152989230) (lf 13892706439) (lf 13892706439)) (node (lf 102266796662930) (lf 1098955282677825548) (lf 102266796662930) (lf 102266796662930)) (lf 16980353243) (lf 3244369)) (node (node (lf 14429659287) (lf 9298167925027583557696) (lf 14429659287) (lf 14429659287)) (node (lf 4094124085) (lf 93465468076074) (lf 4094124085) (lf 4094124085)) (lf 15772246187) (lf 1116999920173121560)) (node (node (lf 103914654638221) (lf 846777891391242296) (lf 103914654638221) (lf 103914654638221)) (node (lf 14497136776) (lf 118753162035248) (lf 14497136776) (lf 14497136776)) (lf 16712114361) (lf 8043708236831480463376))) (node (node (node (lf 11342520453) (lf 8855256896282189807644) (lf 11342520453) (lf 11342520453)) (node (lf 102266259726474) (lf 7305658327697637818380) (lf 102266259726474) (lf 102266259726474)) (lf 66526426882073) (lf 3440943)) (node (node (lf 79724190736521) (lf 1080963973643681844) (lf 79724190736521) (lf 79724190736521)) (node (lf 11363716799950966136852) (lf 81370840170516) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 12986944728738600517664) (lf 3244381)) (node (node (lf 84628054252196339615170568) (lf 8265123247394833252438) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115557187741) (lf 1062942977796112426) (lf 106115557187741) (lf 106115557187741)) (lf 62129856946281) (lf 6420169578360718196752)) (node (node (lf 188431) (lf 972888576562495562) (lf 188431) (lf 188431)) (node (lf 8634058124478159274122) (lf 8117396152626348228658) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16980549869) (lf 9298239956233342550032))))) (node (node (node (node (node (lf 155653) (lf 8264843990133075312664) (lf 155653) (lf 155653)) (node (lf 1319055) (lf 1062964968028889170) (lf 1319055) (lf 1319055)) (node (lf 15839494346) (lf 846777889579302968) (lf 15839494346) (lf 15839494346)) (lf 139104664527037)) (node (node (lf 6198790635083801870468) (lf 9298023790048298139676) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288686605) (lf 765688905688498188) (lf 3288686605) (lf 3288686605)) (lf 16711885015) (lf 3326259)) (node (node (lf 87970662170764) (lf 927847081589604404) (lf 87970662170764) (lf 87970662170764)) (node (lf 101717107957927) (lf 7969822183543728963604) (lf 101717107957927) (lf 101717107957927)) (lf 942181) (lf 3440993)) (node (node (lf 119309428007063) (lf 9150593984532266614870) (lf 119309428007063) (lf 119309428007063)) (node (lf 138551351550138) (lf 828760191729549360) (lf 138551351550138) (lf 138551351550138)) (lf 62129722499121) (lf 8043483056850111528976))) (node (node (node (lf 1409359877) (lf 864774695634239512) (lf 1409359877) (lf 1409359877)) (node (lf 10805813401) (lf 666607514862911496) (lf 10805813401) (lf 10805813401)) (node (lf 62127843434513) (lf 972878681561825336) (lf 62127843434513) (lf 62127843434513)) (lf 2040033)) (node (node (lf 13624500363) (lf 105564391079988) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 1098955282677366796) (lf 96218744414351) (lf 96218744414351)) (lf 51133398278171) (lf 3350935)) (node (node (lf 12013756563) (lf 1117012562409111604) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119897) (lf 91264028901414) (lf 66524279119897) (lf 66524279119897)) (lf 7852597349) (lf 3457393)) (node (node (lf 6107127819) (lf 891789698409218060) (lf 6107127819) (lf 6107127819)) (node (lf 12953559201) (lf 990893079265738800) (lf 12953559201) (lf 12953559201)) (lf 134156727763122) (lf 8264925050528321617936))) (node (node (node (lf 4765048839) (lf 8043708241229526974488) (lf 4765048839) (lf 4765048839)) (node (lf 15302197380) (lf 6936804508817045258248) (lf 15302197380) (lf 15302197380)) (node (lf 133605361377491) (lf 134148204068932) (lf 133605361377491) (lf 133605361377491)) (lf 3375377)) (node (node (lf 5301739535) (lf 1080981569588297814) (lf 5301739535) (lf 5301739535)) (node (lf 11216124835161333678096) (lf 9002857861673805905932) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 68725987057693) (lf 3227975)) (node (node (lf 86321931657349) (lf 8855301948771138011194) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916399648923) (lf 1062940778772955174) (lf 103916399648923) (lf 103916399648923)) (lf 1621357445551800420) (lf 3391869)) (node (node (lf 51129237020685) (lf 6375997488) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736546106338197510) (lf 118753161936944) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7986667575) (lf 8855256889685120040976))) (node (node (node (lf 1188963496839159814) (lf 783712100559470620) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12416524455) (lf 666609713886167052) (lf 12416524455) (lf 12416524455)) (lf 103366625961301253300994070) (lf 3522845)) (node (node (lf 44531361898509) (lf 8855301942174068244526) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638579221) (lf 6936741465019331723284) (lf 31339638579221) (lf 31339638579221)) (lf 16980386013) (lf 3359063)) (node (node (lf 14429905047) (lf 8855401038958056620110) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860061) (lf 7305739408983605051434) (lf 68723570860061) (lf 68723570860061)) (lf 16175177963) (lf 756688309945827344)) (node (node (lf 6936696433977169445004) (lf 111057050353732) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175256455500754599946) (lf 1062964968028782640) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8389615675) (lf 8855401004873196158992)))) (node (node (node (node (lf 155655) (lf 92369177706520) (lf 155655) (lf 155655)) (node (lf 87971266216078) (lf 129749620686943) (lf 87971266216078) (lf 87971266216078)) (node (lf 15839494284) (lf 846777891995222072) (lf 15839494284) (lf 15839494284)) (lf 1007735)) (node (node (lf 2885787659) (lf 8855364982673246896156) (lf 2885787659) (lf 2885787659)) (node (lf 7315218445) (lf 765688909446594572) (lf 7315218445) (lf 7315218445)) (lf 14564384921) (lf 3506485)) (node (node (lf 1543675923) (lf 1080969471201902644) (lf 1543675923) (lf 1543675923)) (node (lf 101167352135830) (lf 81370840432660) (lf 101167352135830) (lf 101167352135830)) (lf 106994141370981130044981282) (lf 3539297)) (node (node (lf 119307280490633) (lf 9150666044325327929434) (lf 119307280490633) (lf 119307280490633)) (node (lf 532543) (lf 97861903990832) (lf 532543) (lf 532543)) (lf 13577312604388730732592) (lf 9297861653864642740240))) (node (node (node (lf 4630683653) (lf 1134990677303001112) (lf 4630683653) (lf 4630683653)) (node (lf 10805780625) (lf 6789167505832317108232) (lf 10805780625) (lf 10805780625)) (node (lf 1513271052884099088) (lf 9003074058645175894072) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 1843393)) (node (node (lf 9887580933094851559428) (lf 1080963977402253366) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11745411214) (lf 7305739392490930634764) (lf 11745411214) (lf 11745411214)) (lf 104576584825608357357895706) (lf 3473729)) (node (node (lf 1220629) (lf 1117024657037197364) (lf 1220629) (lf 1220629)) (node (lf 106115288719513) (lf 1062940778772693030) (lf 106115288719513) (lf 106115288719513)) (lf 7852564549) (lf 3178869)) (node (node (lf 12550643867) (lf 1098955282677751820) (lf 12550643867) (lf 12550643867)) (node (lf 614467) (lf 103358656905264) (lf 614467) (lf 614467)) (lf 68727597867109) (lf 819734300642934800))) (node (node (node (lf 13355786375) (lf 8855401009271242670104) (lf 13355786375) (lf 13355786375)) (node (lf 56628540137479) (lf 846751502105542664) (lf 56628540137479) (lf 56628540137479)) (node (lf 16443449555) (lf 129749620686928) (lf 16443449555) (lf 16443449555)) (lf 3178773)) (node (node (lf 9731956875) (lf 1080987067146436704) (lf 9731956875) (lf 9731956875)) (node (lf 92487031301390908245950482) (lf 1098955282677530636) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1567320846489067548) (lf 3260747)) (node (node (lf 702645114753925252) (lf 8043708263219759530048) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 103366643826842) (lf 801734195516145706) (lf 103366643826842) (lf 103366643826842)) (lf 1925227) (lf 3539325)) (node (node (lf 85837127663781805736280084) (lf 6980100144) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15503909063) (lf 134148203774000) (lf 15503909063) (lf 15503909063)) (lf 66528306077753) (lf 7896071233846752313360))) (node (node (node (lf 92919001325703) (lf 837755296490618908) (lf 92919001325703) (lf 92919001325703)) (node (lf 101166412513416) (lf 7969660049559096819724) (lf 101166412513416) (lf 101166412513416)) (lf 119311441649815) (lf 3522847)) (node (node (lf 44531361882121) (lf 9150548926545760272430) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 828743699055116308) (lf 64324987412501) (lf 64324987412501)) (lf 16980353181) (lf 3178841)) (node (node (lf 18143619751945) (lf 8855419053356566134862) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362575901) (lf 8707691958588081111082) (lf 4362575901) (lf 4362575901)) (lf 1135039063399416036) (lf 7084234350616960499728)) (node (node (lf 8117414155484147122316) (lf 6980100164) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14698537163) (lf 120953259130928) (lf 14698537163) (lf 14698537163)) (lf 68727329366109) (lf 8855419019271705673744)))) (node (node (node (node (lf 1204357) (lf 1008898685709058072) (lf 1204357) (lf 1204357)) (node (lf 4362346525) (lf 630578717843881992) (lf 4362346525) (lf 4362346525)) (node (lf 100949364644899552838074382) (lf 1062950674377506872) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 974943)) (node (node (lf 5033517067) (lf 8855446047466539712540) (lf 5033517067) (lf 5033517067)) (node (lf 7315365901) (lf 846753699786522636) (lf 7315365901) (lf 7315365901)) (lf 1777817) (lf 3473719)) (node (node (lf 3422773267) (lf 1008919572671742004) (lf 3422773267) (lf 3422773267)) (node (lf 35737953558581) (lf 9003074038853966594068) (lf 35737953558581) (lf 35737953558581)) (lf 1876163) (lf 3178857)) (node (node (lf 7969714099905612644488) (lf 9298276037806919712880) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581121) (lf 97863514603568) (lf 1581121) (lf 1581121)) (lf 8255348851) (lf 864783497096069136))) (node (node (node (lf 10000375941) (lf 9150404799263056248856) (lf 10000375941) (lf 10000375941)) (node (lf 15100813457) (lf 828737101985349640) (lf 15100813457) (lf 15100813457)) (node (lf 12470512453668972421186) (lf 103361072988220) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 3219847)) (node (node (lf 86321394720901) (lf 1008911880922333248) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583703087) (lf 828739304229896204) (lf 7583703087) (lf 7583703087)) (lf 990912328639266970) (lf 3178821)) (node (node (lf 10182728842672787832836) (lf 8855301946572114755638) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136901614182553) (lf 8707691956389057855526) (lf 136901614182553) (lf 136901614182553)) (lf 1892455) (lf 3375481)) (node (node (lf 14698111115) (lf 1098959680724262932) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 972880879511109680) (lf 1728707) (lf 1728707)) (lf 13724918087124272316468) (lf 963849490866274320))) (node (node (node (lf 13355901063) (lf 9298140881439586730008) (lf 13355901063) (lf 13355901063)) (node (lf 96218610196615) (lf 990866690986868744) (lf 96218610196615) (lf 96218610196615)) (node (lf 16443449493) (lf 9003074076237361938520) (lf 16443449493) (lf 16443449493)) (lf 3375385)) (node (node (lf 11745222795) (lf 1135043456814514296) (lf 11745222795) (lf 11745222795)) (node (lf 133603213631667) (lf 1098955282677628940) (lf 133603213631667) (lf 133603213631667)) (lf 1810651) (lf 3490127)) (node (node (lf 10268893331) (lf 8855419045659984740416) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026805) (lf 891806189405732906) (lf 35738222026805) (lf 35738222026805)) (lf 7181262891) (lf 3441023)) (node (node (lf 103914386186381) (lf 134148203995184) (lf 103914386186381) (lf 103914386186381)) (node (lf 1769670) (lf 111056043720752) (lf 1769670) (lf 1769670)) (lf 13872496543863466033208) (lf 9150449830861283524624))) (node (node (node (lf 9731907717) (lf 1116978477548339228) (lf 9731907717) (lf 9731907717)) (node (lf 90068884532267569981440010) (lf 747674507178983436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1777753) (lf 3162411)) (node (node (lf 82208726765350394861289480) (lf 9298239972726016966702) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 64325524299797) (lf 909808493555744788) (lf 64325524299797) (lf 64325524299797)) (lf 778327) (lf 3391835)) (node (node (lf 48932092846089) (lf 9298167932724164952142) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389107765) (lf 846770195413827626) (lf 8389107765) (lf 8389107765)) (lf 7449731119) (lf 9150269686876188377104)) (node (node (lf 221207) (lf 1062958370959122502) (lf 221207) (lf 221207)) (node (lf 14698504331) (lf 134148204068912) (lf 14698504331) (lf 14698504331)) (lf 14020088513050675216444) (lf 9150593946049359642640)))) (node (node (node (node (lf 1204363) (lf 7084333434206809341976) (lf 1204363) (lf 1204363)) (node (lf 6509830169) (lf 630578719991365640) (lf 6509830169) (lf 6509830169)) (node (lf 13893189774) (lf 972878680488017976) (lf 13893189774) (lf 13893189774)) (lf 2072817)) (node (node (lf 13624254603) (lf 9298239962830412316700) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 972854491231944716) (lf 25841409253391) (lf 25841409253391)) (lf 16711884953) (lf 3359035)) (node (node (lf 12013707411) (lf 1008923970718318644) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 8707628905994274553894) (lf 66524816023607) (lf 66524816023607)) (lf 1990851) (lf 3211631)) (node (node (lf 7969822190145161560200) (lf 74773770788872) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11806208975238779502624) (lf 101159633616944) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 7718199347) (lf 1116985076229275664))) (node (node (node (lf 1006706695) (lf 8265006119719660945432) (lf 1006706695) (lf 1006706695)) (node (lf 417827) (lf 990866690986606600) (lf 417827) (lf 417827)) (node (lf 14698602707) (lf 9003074060844199149628) (lf 14698602707) (lf 14698602707)) (lf 3211529)) (node (node (lf 702640716170477700) (lf 1008919577503727694) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362477585) (lf 846753701128798220) (lf 4362477585) (lf 4362477585)) (lf 1810525) (lf 3293509)) (node (node (lf 10182836931263069331460) (lf 8855419040162426601526) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1531963) (lf 846767996390572070) (lf 1531963) (lf 1531963)) (lf 7047274535) (lf 3539321)) (node (node (lf 33537051025429) (lf 101159298072624) (lf 33537051025429) (lf 33537051025429)) (node (lf 1459221259480481796) (lf 1098981670956531760) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1135043461982863588) (lf 1116971880478572560))) (node (node (node (lf 13745036271623) (lf 9150666008041444212760) (lf 13745036271623) (lf 13745036271623)) (node (lf 100617059360903) (lf 1062924286098735112) (lf 100617059360903) (lf 100617059360903)) (lf 134155184259220) (lf 3490073)) (node (node (lf 13892968591) (lf 1135002771930906670) (lf 13892968591) (lf 13892968591)) (node (lf 133053390700723) (lf 9003074034455920082956) (lf 133053390700723) (lf 133053390700723)) (lf 14832853149) (lf 3260753)) (node (node (lf 12282159251) (lf 9150666030031676768320) (lf 12282159251) (lf 12282159251)) (node (lf 33539064504349) (lf 1062942977795948586) (lf 33539064504349) (lf 33539064504349)) (lf 1941613) (lf 136352529055796)) (node (node (lf 103914386137229) (lf 1062950674377465912) (lf 103914386137229) (lf 103914386137229)) (node (lf 14497136776) (lf 120952453726256) (lf 14497136776) (lf 14497136776)) (lf 16711884985) (lf 8855364976076177129488))) (node (node (node (lf 92919001391241) (lf 7084387479601361141788) (lf 92919001391241) (lf 92919001391241)) (node (lf 128655344124075) (lf 747674509326467084) (lf 128655344124075) (lf 128655344124075)) (lf 66526963769369) (lf 3522863)) (node (node (lf 88520417976457) (lf 1116992771199516724) (lf 88520417976457) (lf 88520417976457)) (node (lf 1499191) (lf 1062930883168043028) (lf 1499191) (lf 1499191)) (lf 12986944728738600452128) (lf 3277149)) (node (node (lf 84628054252200188107210760) (lf 8855419057754612645974) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 139101174472891) (lf 1098971775351947306) (lf 139101174472891) (lf 139101174472891)) (lf 62129856946257) (lf 702640710196887568)) (node (node (lf 778263) (lf 990902975072010314) (lf 778263) (lf 778263)) (node (lf 15906611403) (lf 8707691962986127622194) (lf 15906611403) (lf 15906611403)) (lf 16980549821) (lf 9298275985030361579536))))) (node (node (node (node (node (lf 286725) (lf 8855139800492854706200) (lf 286725) (lf 286725)) (node (lf 1269911) (lf 1098993765584724050) (lf 1269911) (lf 1269911)) (node (lf 14765605004) (lf 846777890384609336) (lf 14765605004) (lf 14765605004)) (lf 139104664395965)) (node (node (lf 1138699) (lf 7896134290838605381660) (lf 1138699) (lf 1138699)) (node (lf 7315267627) (lf 6789167508031340363788) (lf 7315267627) (lf 7315267627)) (lf 14564384921) (lf 3375413)) (node (node (lf 87970662170760) (lf 963875879145439284) (lf 87970662170760) (lf 87970662170760)) (node (lf 101717107957911) (lf 8707691946493453205524) (lf 101717107957911) (lf 101717107957911)) (lf 876647) (lf 3473761)) (node (node (lf 88520954912905) (lf 9298167937122211463254) (lf 88520954912905) (lf 88520954912905)) (node (lf 1135012671898730652) (lf 846774590507466800) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 62129454063665) (lf 8264843985735028801552))) (node (node (node (lf 4630585349) (lf 1008889885857579032) (lf 4630585349) (lf 4630585349)) (node (lf 10805813393) (lf 747672308155727880) (lf 10805813393) (lf 10805813393)) (node (lf 62128917192721) (lf 8707836081472738623544) (lf 62128917192721) (lf 62128917192721)) (lf 2040001)) (node (node (lf 1155085) (lf 131952670539828) (lf 1155085) (lf 1155085)) (node (lf 96218677297294) (lf 6789203536828359393292) (lf 96218677297294) (lf 96218677297294)) (lf 104576584825608357357961290) (lf 3375425)) (node (node (lf 14161240211) (lf 1080987063388209204) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023577) (lf 91264834207782) (lf 66524816023577) (lf 66524816023577)) (lf 7047258181) (lf 3482023)) (node (node (lf 6107389979) (lf 972854491702034444) (lf 6107389979) (lf 6107389979)) (node (lf 106115490054304) (lf 101162049536048) (lf 106115490054304) (lf 106115490054304)) (lf 2007157) (lf 8855220860888101011472))) (node (node (node (lf 9597689991) (lf 8265069170114444247064) (lf 9597689991) (lf 9597689991)) (node (lf 15302197380) (lf 828737103596027912) (lf 15302197380) (lf 15302197380)) (node (lf 120410953375891) (lf 1099008059235991620) (lf 120410953375891) (lf 120410953375891)) (lf 3457297)) (node (node (lf 5301723147) (lf 1117010366607327318) (lf 5301723147) (lf 5301723147)) (node (lf 1466419) (lf 76971183210508) (lf 1466419) (lf 1466419)) (lf 1567320846489067610) (lf 3260743)) (node (node (lf 10537345173) (lf 9298023806540972556346) (lf 10537345173) (lf 10537345173)) (node (lf 103916399583387) (lf 8707836071577133973542) (lf 103916399583387) (lf 103916399583387)) (lf 1621361843598311524) (lf 3416479)) (node (node (lf 51131384569877) (lf 118753631862832) (lf 51131384569877) (lf 51131384569877)) (node (lf 14430101703) (lf 120952453627952) (lf 14430101703) (lf 14430101703)) (lf 2039929) (lf 9150404794865009737744))) (node (node (node (lf 1188963496839159812) (lf 7084333436405832597532) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11342766217) (lf 6789068428839538032652) (lf 11342766217) (lf 11342766217)) (lf 103367511432038939215151126) (lf 3359007)) (node (node (lf 44531361898505) (lf 9150449847353957941294) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864371) (lf 765693307493105684) (lf 64325255864371) (lf 64325255864371)) (lf 15101304989) (lf 3424599)) (node (node (lf 7896026202252887867526) (lf 9150548944137946316878) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575925) (lf 7748461266753439596586) (lf 4362575925) (lf 4362575925)) (lf 16175177957) (lf 6420151563962208682000)) (node (node (lf 8117288054694580748428) (lf 115455096930372) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175328513094792527882) (lf 118754235842608) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8255135803) (lf 9150548910053085855760)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819747501359153176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 134148204068959) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 8707709980683172020280) (lf 1695823) (lf 1695823)) (lf 1007727)) (node (node (lf 5033271307) (lf 8043744272225569259548) (lf 5033271307) (lf 5033271307)) (node (lf 4094042125) (lf 8707628891700623392780) (lf 4094042125) (lf 4094042125)) (lf 1843417) (lf 3359031)) (node (node (lf 1812111379) (lf 1116998268757737524) (lf 1812111379) (lf 1812111379)) (node (lf 101167352037526) (lf 1062930883168305172) (lf 101167352037526) (lf 101167352037526)) (lf 1892581) (lf 3162467)) (node (node (lf 119309428072601) (lf 9298239996915272777818) (lf 119309428072601) (lf 119309428072601)) (node (lf 516155) (lf 945853783786012720) (lf 516155) (lf 516155)) (lf 1974508) (lf 783718703803252752))) (node (node (node (lf 9463472261) (lf 7084369463003828371480) (lf 9463472261) (lf 9463472261)) (node (lf 12953329817) (lf 6936741458422261956616) (lf 12953329817) (lf 12953329817)) (node (lf 12396716473473078771728) (lf 103361072889916) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1135043461647171776)) (node (node (lf 86321394720907) (lf 1116992774421282870) (lf 86321394720907) (lf 86321394720907)) (node (lf 96218677297294) (lf 828739302619283468) (lf 96218677297294) (lf 96218677297294)) (lf 121510733439179) (lf 3506497)) (node (node (lf 29139004497941) (lf 1135039055815114804) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107875993) (lf 1098969576328527910) (lf 101717107875993) (lf 101717107875993)) (lf 16443613413) (lf 3277173)) (node (node (lf 14698127515) (lf 81368088707092) (lf 14698127515) (lf 14698127515)) (node (lf 680003) (lf 891816085010481200) (lf 680003) (lf 680003)) (lf 68727597867061) (lf 837748699420852240))) (node (node (node (lf 11208351879) (lf 8265123213309972791320) (lf 11208351879) (lf 11208351879)) (node (lf 10847144907794593103878) (lf 8117414143935113560072) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564352149) (lf 134148204068944) (lf 14564352149) (lf 14564352149)) (lf 3277077)) (node (node (lf 9731956871) (lf 1117015864165466208) (lf 9731956871) (lf 9731956871)) (node (lf 92487031319405306755432466) (lf 990868890010124300) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 15101305051) (lf 3359055)) (node (node (lf 3691192343) (lf 8265069192104676802624) (lf 3691192343) (lf 3691192343)) (node (lf 103366643761306) (lf 828755793683021866) (lf 103366643761306) (lf 103366643761306)) (lf 7449976939) (lf 3359103)) (node (node (lf 85837127663781805736280076) (lf 129749620351024) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14430036103) (lf 108857020432432) (lf 14430036103) (lf 14430036103)) (lf 66528305946681) (lf 8043645186436697161744))) (node (node (node (lf 10268778631) (lf 864776894657495068) (lf 10268778631) (lf 10268778631)) (node (lf 1400875) (lf 666609717644263436) (lf 1400875) (lf 1400875)) (lf 118761685926038) (lf 3162407)) (node (node (lf 44533509398541) (lf 8855446057362144362542) (lf 44533509398541) (lf 44533509398541)) (node (lf 33538930286613) (lf 846758097833033748) (lf 33538930286613) (lf 33538930286613)) (lf 16980353181) (lf 3211609)) (node (node (lf 31337759285257) (lf 9150566958536455831630) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389140541) (lf 9002839863767970807850) (lf 8389140541) (lf 8389140541)) (lf 7584211047) (lf 7600743184681767469072)) (node (node (lf 8117414157133615890572) (lf 129749620613188) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15772278987) (lf 1062970465587003440) (lf 15772278987) (lf 15772278987)) (lf 68727329366077) (lf 9150566924451595370512)))) (node (node (node (node (lf 1597573) (lf 1080956279747117080) (lf 1597573) (lf 1597573)) (node (lf 6509830173) (lf 6789032397843495747592) (lf 6509830173) (lf 6509830173)) (node (lf 113813078204559) (lf 7969885253729721565240) (lf 113813078204559) (lf 113813078204559)) (lf 909407)) (node (node (lf 9597722763) (lf 9150593952646429409308) (lf 9597722763) (lf 9597722763)) (node (lf 1351139265865924620) (lf 76970377740300) (lf 1351139265865924620) (lf 1351139265865924620)) (lf 16711884953) (lf 3506487)) (node (node (lf 5570453523) (lf 1080977167783411764) (lf 5570453523) (lf 5570453523)) (node (lf 31339772813337) (lf 765703199339659302) (lf 31339772813337) (lf 31339772813337)) (lf 1925351) (lf 3211625)) (node (node (lf 7969822190145161576596) (lf 74773166424072) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35738222010417) (lf 1062947375842476080) (lf 35738222010417) (lf 35738222010417)) (lf 7852679251) (lf 927833891879370768))) (node (node (node (lf 1155205) (lf 8264979098121896673304) (lf 1155205) (lf 1155205)) (node (lf 8265006124671490523280) (lf 846751500763267080) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12470512451469747699730) (lf 1062952873400860732) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3285391)) (node (node (lf 9731940485) (lf 1080969474960392256) (lf 9731940485) (lf 9731940485)) (node (lf 35737416622097) (lf 8707691942095406694412) (lf 35737416622097) (lf 35737416622097)) (lf 120960977617050) (lf 3195205)) (node (node (lf 10182836931263069331474) (lf 9150449851752004452406) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1116998273120780456) (lf 9002839861568947552294) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 7449944167) (lf 3424633)) (node (node (lf 14698373275) (lf 846767993639108646) (lf 14698373275) (lf 14698373275)) (node (lf 178127595151426) (lf 990895278289027120) (lf 178127595151426) (lf 178127595151426)) (lf 13724936101522781798452) (lf 981863889644191760))) (node (node (node (lf 13356032135) (lf 8855446045267516456984) (lf 13356032135) (lf 13356032135)) (node (lf 127005338443943) (lf 74773770665992) (lf 127005338443943) (lf 127005338443943)) (node (lf 134155184308434) (lf 1062970465587101788) (lf 134155184308434) (lf 134155184308434)) (lf 3408153)) (node (node (lf 13892706443) (lf 864786790262145070) (lf 13892706443) (lf 13892706443)) (node (lf 133602945163411) (lf 972854492306014220) (lf 133602945163411) (lf 133602945163411)) (lf 16980353243) (lf 3178833)) (node (node (lf 10268893319) (lf 8855446067257749012544) (lf 10268893319) (lf 10268893319)) (node (lf 4362575931) (lf 972870983906361386) (lf 4362575931) (lf 4362575931)) (lf 15906726091) (lf 3506559)) (node (node (lf 88521223348365) (lf 1098976173398679602) (lf 88521223348365) (lf 88521223348365)) (node (lf 14497136776) (lf 111057654333488) (lf 14497136776) (lf 14497136776)) (lf 13872496543862660726840) (lf 9298023783451228373008))) (node (node (node (lf 92919001325701) (lf 1134992876326256668) (lf 92919001325701) (lf 92919001325701)) (node (lf 102816082649227) (lf 6789149493632830849036) (lf 102816082649227) (lf 102816082649227)) (lf 66526963769431) (lf 3457325)) (node (node (lf 82209907429036952849072140) (lf 864791188308672564) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11363464596172608782356) (lf 81369229557780) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 778319) (lf 3490139)) (node (node (lf 84626873552489231146975240) (lf 9150666037728258162766) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570810909) (lf 8707709972986590625834) (lf 68723570810909) (lf 68723570810909)) (lf 110620845065368920025317422) (lf 9297843639466133225488)) (node (node (lf 221199) (lf 1098987168514957382) (lf 221199) (lf 221199)) (node (lf 129207314800843) (lf 1099008059235991600) (lf 129207314800843) (lf 129207314800843)) (lf 14020088513050138345532) (lf 9298167898639304491024)))) (node (node (node (node (lf 873778601320824964) (lf 8855220865286147522584) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 4362346513) (lf 630578721601978376) (lf 4362346513) (lf 4362346513)) (node (lf 13893157006) (lf 101162049732664) (lf 13893157006) (lf 13893157006)) (lf 2072801)) (node (node (lf 11476787339) (lf 864786797241565230) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 990868890009862156) (lf 61026049777679) (lf 61026049777679)) (lf 1794139) (lf 3391803)) (node (node (lf 14161191059) (lf 1080981565829988404) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 801731996492890150) (lf 66524279136281) (lf 66524279136281)) (lf 1089999768121016514) (lf 3285391)) (node (node (lf 1269787) (lf 1098953083654496264) (lf 1269787) (lf 1269787)) (node (lf 11806208975238511067168) (lf 909828284765110320) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16443662547) (lf 1134999474738790416))) (node (node (node (lf 1543577607) (lf 8855301930079440338968) (lf 1543577607) (lf 1543577607)) (node (lf 15369314437) (lf 74773770403848) (lf 15369314437) (lf 15369314437)) (node (lf 14430134419) (lf 129749620490308) (lf 14430134419) (lf 14430134419)) (lf 3293449)) (node (node (lf 1171471) (lf 1080977171541786702) (lf 1171471) (lf 1171471)) (node (lf 7583834161) (lf 8117414146134136815628) (lf 7583834161) (lf 7583834161)) (lf 68725987057755) (lf 3342661)) (node (node (lf 86321931657363) (lf 8855446061760190873654) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558541550665754) (lf 8707709970787567370278) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6912794663) (lf 3187075)) (node (node (lf 51129237069837) (lf 6375899184) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459221259480481796) (lf 111055641018416) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8121147507) (lf 1134986279256490000))) (node (node (node (lf 9739988966106397196292) (lf 9298275989428408090648) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035923583082487942) (lf 9003074032256896827400) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 134155184308372) (lf 3375389)) (node (node (lf 7600842263877932630150) (lf 9150404811357684154414) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133053122240658) (lf 747678905225494548) (lf 133053122240658) (lf 133053122240658)) (lf 139103053766813) (lf 3293521)) (node (node (lf 14429642899) (lf 9298239982621621616704) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860085) (lf 1098971775351783466) (lf 68723570860085) (lf 68723570860085)) (lf 68727060930667) (lf 1008919579315667022)) (node (node (lf 121506572181645) (lf 1062950674377728056) (lf 121506572181645) (lf 121506572181645)) (node (lf 1769608) (lf 6979977264) (lf 1769608) (lf 1769608)) (lf 136905573990584) (lf 9150512881256066826256))) (node (node (node (lf 10268844169) (lf 9297996768450533867548) (lf 10268844169) (lf 10268844169)) (node (lf 128654538793098) (lf 747674510937079820) (lf 128654538793098) (lf 128654538793098)) (lf 1549304248956297302) (lf 3326257)) (node (node (lf 720655664502898824) (lf 864793387331960884) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772796967) (lf 1098959680723877908) (lf 31339772796967) (lf 31339772796967)) (lf 12986944728738332016672) (lf 3318163)) (node (node (lf 84628054252200188107194376) (lf 9150566962934502342742) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 139100906021021) (lf 93465468338218) (lf 139100906021021) (lf 139100906021021)) (lf 62129856913489) (lf 6715317483540607893520)) (node (node (lf 86441664369572614215221262) (lf 111057654505546) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14832722061) (lf 846774591849726002) (lf 14832722061) (lf 14832722061)) (lf 16980484285) (lf 702645108243398680))))))
set_option maxRecDepth 524288 in
private def p21766 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x190a320c6a50c811a1635286848dbf1bfc36f47258e4e1c92369c7270da519de39386768d171ce434546e78e721b9a38fc7470e891bd63a386f48d3f1d1c34f46898e8e1a22336c7510cd90e3e3a8838e8de71d4437946e58ea21b92367c7510d9d1a763a8869c8d1f1d44347471d8e3e1cba37ec71f0df91bee39986fa8db71ccc36d45778e8215da377c7410ddd1b663a086d88a1b1cfc286400f8e7e003a370c73f0dc118663ac86188e271d4c30c47118eae1862387c7550c3119b63a786188aef1c742bb450d8e1e1432335c7130a1919a6388850c83ff19ac0ff46678cda07fa318c66903fd0e3e33381fe801f18c4007433f871e0cfa1a0c38f068112ae27984aa88cf13d4233446589ea1192234c4f508d1105627b8414882713dc20943e5875a0f921f4c3ad07d10f8e1d683e288730ebc21c4d0b844613ea66ac26719a902161338084994f15046534cb1844232c2656c5a3195932461d48c909a13137c6374c7f807231fa1fdc3b307f511261da844887a30ec41e84ceb876233aa683c531194934162998246996f02e465b4d038e0a196639c86589a03051c0ca4cff805a0efa67ec13b19760efa67dc5190b7933e634b86eb8e161baa349c7390d2533de24a819899eb08b40834cf38b6a0efc678c6bd0e6133be08883bc99db19443984ceb80ae15041e84ce981b2035400f44fb89e213ea673caf9176e070c54f4cd580663354287824499cb06840e646658d66199266dc22319b513fe27884fe99c705641854ce18e0a1cde39c8736901f3384408831d101d3386193831f11550ef61d4802d027232ec1de48af915e206266fc3cd08e13376118849b032d336e27884fb18260e7266cc201040e064a042c03300960212457c8b9063622ba66bccd3044a081c0f44cd580960982166c23d0599334e1128192990b1c6431fc6ff0c7d19e6642867899a3030c1514ccf89de33360d681ea9997156c052828098bb16bc2fa4ac384520e9a547c53304912a266658a8f15120a1c5614a8f98ba0a0c5474ccb950a2a541458aa296ef0a3c5bb4a6d8a4e151a0baca6d02ea05c45334a6d956605bc53648fd84ca0c3413148f791ee28d40768a9291ef03bc0798a16905f28b4571817116d1208e4178823199623dc19388fc99970c6c18f890e904720bc4158823063a2092664c0390299331e2d08350877700ac1dd4cc58b420d2a35ec6ff0d79330e29985bc8ca31bfc3284cc1806e090265fc037049132f61d481c5192218cc65dc6bf0ca71a9432949378a8224da65cc57307260aec06182a0996f03440824cb58ae632ce2b0858a996313c421384fc995f0ea41ddc52b0775326e11a8c9a8d0305c409c41098e7e1a02081c109040a040a123c039048d0676069810083330664101819c995b04a4224430187220c0202fc0270776017c1dbc3b70d6d2c161c68b049957009c1dd4ca98762014406e83d0994f0c1449b42d7803e058416b830c994b00dc1224ca38ea219e2650c7030cc31d1c3304c9f845e056c0cd4c9d8466326e0688106992b0ec4119810700a2034c1e84c29834612b2612c0dd0839307622084b698271abc384c70b0e1130261198106960b088c1cf4717806a046c00f463d82b208bc196819a8c6b168c09482de83df034411980fe83db07b410081ee8c670bb4088813a876f1d0431e4073984a0f7c0398531184d061e1d483b680e73074290858100e6304c1d480130c660eda039c0731566061c31a43bf87520efa31acc1300560ea40198521077e18ce31a86b6830f14c40c38c2680e701cc319466f844a065a319c66f181101ce01980730a2a007c3198b0518260ea42988c270a6630a42908c9117461adc2c186358c6a1c5c12082670a8a14f45994633992e077408d80fb017901ce28a8011003618cc3378c09182600ac0168ab3160a077405e8073048119be298866f184d305e05e81d303ae0832337c291174518ce64a8b6900962ccc609804d182e14ec1d5803b0a420eec35a86330cde08e4288827f0532093a64cc6b90e371ccc38d4c958a6232546134c9783b603f405e4c95850e2e8a31bc6370e5e16da649c16506191b26364873f0d69061e2c18ba28303061c0c0820c992314b401683be991f05942374c8d842e07fc27d86670ea21c02645c3af0b2e044c21c464f8e3e193a644c65d0e161cea643c09b01792df65b185cd16f9046e08d8119041931fe13282408e5b1a0439f872c8ce731fc33746398c7219ca642c7510e41320e39f86c88d8318cc3604007800e000429e824e99031b0463fc73f0e2919d639f867496f3154c2a88b788dc718dc37140098012000463ec53b078931ee2a38c798c6a1c5a63bc5470a1216c2361c6350d8531d639f866e98e714f42a346478e0e058e393864682bf057c0b1801e82c305840ae801e98e3055c0aa801e98df06bc25b493780ae098241ac3ed08391d0e34e87510e850e761c6839c80e701a4039801e905f20d449b8325063220ba49bc835126e0c5c420483586460c54190883496ef0a4c1428b7698db161c2c28c2a98d704742d082de98d3081410481ea98cf146416a826298cb06b41a64c63823a007c28e82e098c331842c28581177131865dd85871875300e6308b970b0e300a630c5850b022e5262fc04f00a608321dcc3a90771317614a829105162a1262dc2230735) (ReplayFast.packedGroup 6 0x13141b88bb68da31bd436847218e42162a6bfc1ad069d32e60d4814303d120ae1108ca309fe32c42b0882b014e35ca651c57301861c043838ca302c61c9465c8d7f01ed361625e84ef1a320dbc4984d83845233326c0c039151d35fe146858a9afb00e41244d7b8e1213fa6bcc21f0442243c6bbc62d125120ae25e8049097e08041128925105611e44908d75887a12da024c0a9097a12fc02481ea9ae7030c2b9864a9adb0dc41ce4d59898a13f269dc62d121d12b61bc8d5881f317941a040a9895a35b405480f90ea718a449440f981f21ef405483530442108c48c862b121e0af41ce86af0d521a9438f8d3b0ea624c269dc0a90c5612b42f48385035a35cc69d8d73015218ac48784ad06a612fc2f18cdb0bee129c2ae84049ae713ac25640f9815218a407c4d71873a17dc322c71f0d5103e63de892901f2191415e890e9adf051409f801e9a4b094c1878d1584160ab207cc221095a0d4c322890f1a320e7425e86af0e1213fc23a8753126212fc07c892503b208944158479124210f422c47538c3a02a207cc645121e08841a9839d0d5e1c2427f84750c92346425e84ad0eba12fc49281af197a1ab448c80c501f2016c1ef46ad906a0fb406d80d7096a110c00f46458c5602a22c6c4b9124902a605484ad0adf139c1c0c22b1a8102a649689291ade12b468a8381121e088c1a982bf073a1a9c651837f120222a4054822701723494040810081531ef41a9892d125212b46b78d150702243c11182bf073a1a9c34e86af0c92346425e837f120202a4053864501ee236c05f81f7018a246469c89250556179c3a940a98f7a24b44948d6f095a34541c0890f04460d4c15f839d0d5a1c9468c84bd15362f0420680a90772157435b858b0b1a31e42b78a6c9a7306bc69c4d6f895a22a421384210f7a246411380b90102067268acd15095a35b605c8d57115133ce679858a9a2b24c44968929095a0d4c3de82211ada243c6ae82c3097a12fc1ce89250d5a06bc3928d149adb12b41a9875d06f608a448085610582179468688db0daa12f425f8925035e32f46b54d0389fe340c0be4d6b897212dc665844319d20aaa65ec0bb0296079a36accbd196112b62568d69095a359c25686010c42243c15f86d49ad3187c4944d678c3a24b2322c2c1018609c407b8cb91946191236ac4ad0bfe17f431086d49acb082c0c94d6382c20c3a6acc4c51a3512b649888751ab224a41c584ad1ac318ac49644ad898a22a41a98d1b0f7a08cc6b08421123202042564d6186a6131468d87bd0ac2085c45484fd0e061c1c38f87250bee183c2c582b511b6020464e4d1b842e109c16080ab1962346c38381f702c603da6afc07d045a03fa6aec427058634626adc1590619345e2b88d1685b306c416c83509ab318b41c5474d8bee1996332874c9aaf020408144ad81a6041a253c47507c20fb449285e3094e17d421985a709d6115a0d3c1a709593556169830a9aa70f841f686ff1249354603f8cf49a9f012c12f4d4d997a13f26a5c15102f9352629882429a6f06bc25c46d586a621d44878d290d5e198c36a8709042e34dc68c84ff098211d4492845f025a103420280a707c20fb40e5891903ee15c42084d3786a621d44878d290d5e198c21384210f7a246469b80d31a6b10741f68d349a8f15742064d45841204026a1c2351a83123c2804d3f8346130c2f184ac9a6f21d4487821506a6336c69b8d3d833e068c69dc9251a730fb425c4d3788ea0d4c0e781cd014e04b4206860508bd346e10b8d1a9a6b13044924d33844a051c0f34d15926215842c584b90ae23452698c0b9044e349a686c5e5196a15cc138872119461a7468682a09a5f0fb4696c1b7097134ae10b84fc9a5308541ce4d2781a60412692c0bf01a2236c2b982710541348e32486ae9a4310f46844d1f81a20aaa68ec0330489346e6588ca19942073a68cc39d182613f268bc0c5082134561f689189a2733c42dc472b8d621caa688c00f0d6933ce67984fe9a1f19743574d0d83ee0d02680c4fd19e71c2439446cf8d9e1912668c6e30d7532f62fb8cb78e3e1c0a614c83518521072655cba9169e0a345494049835e2492023c0470092083264bc143003d1c460ff87108c9703dc2c5864b0e5532362968cf298fb12546804c778166007a62dc3c708e130a649283e10dff178c37f4c17818a03e247ec033048122be26284fa901f2854520828d14551d665508bf3051a2d6a3abcc87017a035415347558e4a162a3a9c26f06811d4609485a305c11d3e520852b14711d1e01a8c168e8b23f412f474189e2323239fc52518ed017e1d4805e8d0300943404739845232da399c39319a11cbe40788ae8e4f0ea4655470b805a32f237fc4f318510eae1d58c7c8def00bc64b4633805a18ca1cfc38d073d0a861c982a084eb08ec13a43eb875a0faa27ec4f109f90f0e1d583c286070e44181425184720942127c239049d0a8e1c982a287cf0eb41f342d1847a0b42167c23d059d1ace1c68c5a87370e341cd4399871a0e6221bc3af086d0f161d583c4886b0ebc21a443b875e10ea254c4f3095112b627984ac882313dc20844a789e6129a333c6b30ccd1ac635986b08cfb1acc33e464b8d66192a0ffc70b03fd198e38586628dab1c2c36a46a58e161bda324c70b0c911976385865c8cff1a9433f46438d4a)) (q (ReplayFast.packedGroup 6 0x191c07b4d3b82a617140ff86970601097606c825d055905060a08149003d34d601780bc996f10f423741778cb205da65ac52f0b79325e0208250991f178c2fb4c778576162a185c15d061510462088c698da61c1a619c1a90286079a55fc11d05b5293e67482ac896b0ed41d984b482af0374156415589d6081c0ab81551a6632f463b4931887a12d423783f502bd24b66128ccb015d24a61fa81b50971249600d814c923313846a0490f87da21d246dc2130ac202ac32548a98cc6073243ac4b9041210723f7c32b1a491d5633281ce8e9b06842f2874d039d1b562b082c1084e32c436a87070c1e1d523dec2b519691d7629383be8ea7178c3f746f589aa12e22c6c0ab039d129e26a8d2e870300d405e419f84a60aa2080c43d191d02be06e82aa8153190c35f407d8a8e01ae63c86b6809302bc4968753009202bc49686f5015e04044964049815e24b437a819f0f7a01ac43a822700fa02e4024406b80d624c40578d6680d7131403e819f0f7a08b410280a9015e24b4315890f00d60e0415888db11520ab41298339094d0e060cf87bd040a02bc496862b121e01ac08182b111b622a4134c267055901f60cf87bd015202bc496862b121e01ac1c082b111b622a406882ad020e094c134807d094f208c2c7840318150e060cf87bd015e24b4315890f00d6041406882b111b502be03580af057e243a057c19f0f7a02bc05482330c5a1884494893108422464069841d020a02e4200887506f231820cfc19f125a18ac48782bd00d5067e160806b833e01ac498419f8c3a0e02035c38100d604061b7862b121d01ae253819f044e1634054875d017207b463481eb00d60402253c381094e1bd630e8930894f1ef40cf86f5040a08a4253890e8deb02bc0cf858d070218a449487bd08462464054875d0dea02ec0598a4f121e129c10480db192e07a2253c0af033e0e04314892904420e74354871f0d5e1a943848423123220d420e8925097e129c6854a4f8c560e0237ac381015e067c2c686291252108c48c80a90eba07b463481eb00922afc20f81a9035603b41e5801f0062293a1c0c92d07021ef437a8919033e089c2c680a90eba02e40ce81ed03d601ae018806b1b111bd60cf82270b1a02bc2108d4112510e062c6819f015e109c1c089288b1b13ac0cf456b8062011c00f44a9996e13ea0cfc4a9125216346a1819e89531bd44988d670ad6243c43a819f09520db4053858d042a02bc210891901a634f469a8d84895315ac487887506da1bd44988d670b1a21d40578421123212a42608c32895302bc21089190ad6243c43a8215073a1abc33186a50b1a336c23a840707c20fb449281a3039a12a4096843308b11bd62b5890f0b1a21d405486f49a4f08240834d1986da3612490c6590d560e7a2c6c4e90b1924062ad841c8b1b21d42b5890f042a24c46b686a90e3e1abc33186a506e212f4270892919b611d425e84d5124a068c2f181cd0bea12ac09685a70866116a0cfc19f0f7a359c05784271ad1067e49887bd0b1a24a40cf86291259067e480858d125221d42b5890f042a35b435786630d4a02bc21289191242029c0cf84c3124a333e1f6848f0a02080425c419f86e208546a9819f039d248605784251232240443a8921098630ce4928c2987da101a490c90110ea15ac4878371015202ac55f49019b36163643a856b121e08546b686af0d4a1c241c680af015213c421184c51a1624646148d53017e10641e3892108c6249426a86f488c71a940d185e303fe118c255456b90ea15ac6bb858d1b19106e1e5841a8b1b02a4315892d06f215846c380a908062eea2b5cd770ad618ac49680af04661084693891880eb020403a82408ad71ef46b080af084e35da057c56b1866089c057858d121e22a415888db01a20ab413381068b1b02bc2b58c33044e02a431583a7125a0ad445488db01a2163464e40b584463462057c56b1866089c054875d176234ec487836f06ae24c448081ad069a0d3c66780af016a363c13f80d1020e08340238121003d333e1138cce9a7702a45d8856b1866089c310862b126224b41b1856112022f840d6834f0ab202e439c827f019a0412619cc331a76188448782bf1acd366629982429a7730cc43a80a90c422ec41b6890e986724c443a80a91b3234ec1bc8c33098a24a4316890f0c520afc4964d3b9b3221d469d8929098a2f726ccc875015236642b580a906f236842018c370ac2163c4964da182062af41498c371b3f00cc6cec5310491366e27089289a7721d46cd83711a75366e0548bb09b330de45d84d978dce1c126cacccb080936161ce81cf1af3198c357482b818a03da2b5c7bd015220ac48782bd17620dbc498861d1056243c3de892d01520af45d8836d10ea0d5c48081ad06de24c41a7856b0136363c13f80a70c3e24a46bc8d85017636542ae8401184a24642b880c50c953656547860a9b1f144465f456b81520af45d8836d10ea0dbc498861f125235e454d829517c236142b58d7d03d920ae3de80a90c5a24a46c786210c5624c449682c1105615845d888db17c20d8c48081ad069e09e46c9c5310ad9364602d83d89b1f358443a80a90f7a0b045d883791b1b18844984d8b8dca1c0427f40f9834203e26c4c1a90356007a2c6c269055903e61b280f8833f067c0d1858c9b0f13141bc8bb68deb) (q (ReplayFast.packedGroup 6 0x3aee34985c49b7f36b46df839a8d07166408886829d730d1c1404cf581a633d275bc09b054d3ad60f1845e9d6710cc6c541cb82f207d40e54eb182360532685cd0b18261aca757cc8500c13ab60158eab8a7a01f262ac5cd18a93aa60ee814d003a02f2753c5c30bad3a9615e88b699c3338427f4ea381a23a8611381069d3f009c02086c71cbe018274ec49307bd3a6e29e8e998a8a1c5438c8c750d7a001e00383be9d2f166408882ce9d2b00ac70cce19077d3a4e29e85449d2300e412040ff844e03fa182c1111cd1006e182801b1c293a3e39a85d49bff37fc1488283170137fe61b828716e535ce160879480fb149c03e4d3b89ea34ea651c2bb1ae514761608ca285af147416b44658a4a37fa0a9c15308c9104621184108cf315cc33c415584060552686c3631a1939b62608e6c9b1711dc6c54e8d8a4e33fa70bc53d1c2d386e01583be9b5f03646d74cbd89d632f26aec2211ab934a61b68d2898fb056470d44dd89ba31f26b6c2151ad9356610b8d5887770ea41dd4b4396fe0a6c5a14e8b840208240824e89870a3a1e1c581ad06a13a1629387269d0714b41df43018b860c02740c09b012e0aaa73fc22b0a0139f6103820303cd0146028820c882b032c2ba84149cf714f41274e79843605e273bc4771b5139d6111821b10b1333e2688cce9a33085c68c4d29857e34a2209c0c5084a15c42094e7381360a02738cc71032539b60d18e6c9cdf085c0e64e6d842e073a582c70d0d622c12735c2651a9139a62cc82cc9b1708746c584669b230cb40cb45bd8b4216f2372c3c11b2112866d486e50e6910e6299826504890fa6250843907d1399e0dc80bc9ccb007400a80bc99f303b4056446599f211926f7c2f31bdd398e1338dc48037006c16f43bd805a0efc35a810902220b346d683bc9cc31ae438d85628317062c6da4e5f98ea18ea72ec09b04fd37ae11d85231bd5343e0bc898f9a1e0e6a44ec98f1139396e0358a6c9cb3114c206498f931e13044c94e578ad20e2a72ac11d0299394e2ac82809ca3088c1cf8c131a151b2636483be9c9f00c413582409c9b15642b64e4b89423822724c11d05c1391e1358d1c9c8b14cc71f4e43802a2a3a720c52f1c7f00cc12443c5808a14fc1e24e3d8a220a0271dc52b030d38e631b86ba9c6f14b41de4e35814a156c1fd464f8c9e1aec1dc40c9803202f2063c0c70192003a719c6450be538c62998cbe99db366c14048558a6632fc206484f99da16da401c8031c62213c26288549c631304261885a9c5f14b417983bc826b32ec09a46ef8dde1ada716c07f1b69017e020805e9c57088c2f184bf06d63704714c6450be9389e2bc856c9c4b04746644e0f8b3204441df86b50d7e1aec08486531c1d32b61da8cac9c4714c468e4e218a6235f270fc56d0aae101a70ec1b7069d35c62f18d70901733842ea48039006202c4024e1b865e0c3a70cc06b0a89385e2938dfa9a8b08046a244398a1610e20c7c5cb08fd022e045800e830b063c0c2820c8d8f14f4020824e875710e436383aa9c2b0c141304e138a7a325a708c30505bd383e38e8e0d859e18cc1b285b69c170e6c70285d4871f35b41c786a69b0b08546c24e09822e167421c4e0782e2018a702c6b10e791a166fb8a6c8cd70b3c342866a9c070efc1db80628c7318e435f4dd39ba619c2341c2cd1ba61a0a700c0411be137fe2e685b487d3023c25083e89bfb018464285449bf717442a34df98a8a37de38c86bd030d239615982bd11c937d629d85449be707741c04df1804e0efc1db80609913009c35f86b70c8231e4031831f14d91ba634986308da71b4c3744733991205e233cc2bb18ee19e43994def8b9a01226f6c51b0b79373e0b48dce8c970b043254deb8aa614326f4c55507cd091e13282469af735ec34b4de78226165c21b46c78dc61b1a6f2c7e70eea11e43fa4de38ed60c743b64de18a82015c13143c38a760f0a6efc0950aaa0fa26eec95d063e24d233ec67d0c31376e09c8ced0b690ade48682b711b1376627581e69baf14c465f4dd58b3216da6e9c6bd077d33e667c85c490db21bc436835910ed37462c387ba9b9f171c19c4dcd8a7629b26e5c59d022e10da6e4c5990b69371e38e85b49b8b00cc6e1c533048931de2b98c7688cf11ec2334dc186d60e6a6dfc68f0d4d36f62f285f69b77081420e40a18142025c20444118442031420884fe83d702e411381ea9b7308bc1d34db78082009c03183b7077136d624a83de9b6706dc25b4db1819a033c00f4d239a460e7a6d7cc5f055920ae1108423105517162e281530605119e0a885c108cd1d361b2874c8e2f026c38b4ca1842e068c2608ca109f536b618f814f0b860c0a6d5cdab1856173c62c4dab8b961744616480b897e202a0bec21d02f936a62e085d4824f049c091820c999b07ac66681ab0501340e10e847d1a05369e10d836b06420e6a6d2c1ad041931f60d783f387e612e24bbc22502aa31f24b9c4eb197a30cc00f4901920209fa3efc7df13221fe421189768fbf1f7c213842512e51f7e3fa84210fbd368e06e841e9b4314b41df8cf10b61366e00982489b1b02cc1f8840683b3076408d4d87813635a203ec07d077d35de04081069ad3156413f4d6786fe35fa2f3c2230739069e2f381a69ac30c543e347218cda1c826a9c0c50426108c6a0cd591a7b) (ReplayFast.packedGroup 6 0xb4689458b9a02162a409cf13103211dc4094f1388fa3c4a6f4c0951bd134460888d109a27344c1df4e778b0229021dbc727004e0eda6bcc02d1919200673b88011af139be0d184c11cdd3d9655085cd15492f9e5d18be70b9a2faa395c22309fe304c2f345898b121cac1ce4b4981622d227b1c4b9089139de400821b042a2012255c5e30346130c2554ce188ee338473b433f810609b20fac30103ea0cfa761ce051d853d8647b8a47955e03ac5234f5f8fae0ddc3d8417780b605da022c04504a1343e23d8d0e9ebb0c9423e8ef68d131a2478347438e8603e21aec35d06be221279cc3771e71074609781d0888b11141e84da98b5e087c1918dc11c0a36a27adc22309fd3bb67768f5b0faa0c943b64f5b86420c8c3ba4eed80921ec419387689ac3358477687d49ac33584191831d0f5935866b080489bc73d6c6f18327063e1f027adc7d50eea0c6c3e34f599eb20dac1b8877c9eb31e341b487be98af315c3d042b7856e0b0c15d88d698af1eec15c87b08397084409781ca986b0d3c17044a9898a12a24c4c4eb1cf9260e2c28c56909b26244c1884d10ad260e23e847b1305213623b884c94bb30dc52cc5831869295e52b85870b06296252bca570b0a297279dc52b1c013c2e419831d107d37767858ddc96272c4c2c3858518a520061118800927f255c6df893e9003085c10e880098db0074170487f98da24321aac35506d20dac43f4e8b84063a2a6bcc83d04222202687c1511a1d07461b48f3b1af207427abc52b1be1330e2d08cc29eab026404b820c891b0f641ef848d07a1349e1008d269ea70c944524ae995ce2ba42e68ae29e6b080c79a4d379a6e0acc15e881c8e871d0c6de4f518a4e37c27a7cf4f0f520af44734f4f85660ac43ea4f37825e08442d78f369e73178c26181a31e711a1e34382f8983b06dc60e47418982068c3a04f4d89aa36ca619cc33076613ac05c84069e970a1c54646eb8dd61aba7a4c957057a1fca60ec4d518393d1e18f832712692dde01b8c8696db2ddc148828316d92dde5b08287181d2a265bb8a889e8b0e2c1a64f4389aa12da7a0c31f08fa087458783670d561aca587c14f0b862c3a3bcc77910c13cfe46982c10f3d3cf605881049e7708541b4839a9e730734332c66518b93cde0a785c30e653bee1908048994b3294122803302053bde09784c51df518c677b86309d17082c0834c33817213ac08181051d1630cc0f380311b613cd610581049e6715742c74f2b842e3caa798c0b902093cbe01a814c9e5b13ac0f64f2b86ee3caa77dc21109f61c1438186590cc23bec0bc4f2b898a18362d7860d09f53ca61908d0e9937020464d4d0f843604bc1b48d0e9e3313b422e45a3876a168c28f463785ea18da471cf190566238a06fc0df04193c9e26d84b89e4b056c2438cb68c1b1c1438187370e3e17543068c5c9e47027c13f4f2189d6103278fcc9507b112a62548dbc8be71cdc38f85af0be53c761ec8f1b87be120c64a4f198fa23c5e15887a49a6f1d9c158876c89bf137c69b47338e66175244fc5670b1d1e3e44f878f05621e5244fc2bd0566227a2fcc4a90bf133d603f8cf49e2b0ad416087a09e2711e446346578b5e195c32e871f0e7617ce2f9860d0ba93c463c482b310d53c3e15a82c10f513c363b982bd107d3c2e193831b12853c2626283711a153c1e0a783009e0b201c65088509e0717042344d7b843a35ea769ced307bd35ee6d6847d1af53c061b988829dff3bfc15a82bf10393bfe41f82b1103d2d2605b8160931f170c18f85d682f7086c0978369131e05ea5a1cb430b0a2d2414d8b829ce31454738416582ca0c3a72fce5f0d8d3bf62758d32991f13541fd470f83461d5464741f188ea0f7a0bfc5e30e1d05ee0bf81f102f53bee0fa81cc9df307842054ef59dea229a77bc69306013bd616087908ef30b043bc4ef399d632a415349899322217423c8988922f245c3dd8423124d3bc63b582c11dbd3bbe05284089ddb1f0418c87b09d9f3b3c15f82c10fa93bae0f1838a9dd323cc15987f88ed73ba4775876906321daa775c31f064a1eb2774c7c700920c5c3ba4ee78f3a0b044684ee589060f7a771cab9052630b2770c77b0ece04bc3d04edf9dbe012447d831f10513b7e76f8325063220ca76fc943062e21723cbc79b0f2e3b76210879891cb239415f82c1056a1e8a636c83f064a257260fcc6d1842160c60f4955910632844aa48f591ea0acc3fd4ebd81323af276dce7306f6321a767c7f9057a2572752cecf05820ad43c74d739d4a0afc6b94ed984d623f276bced7057e0ad444f4ed7916e0ac4450425f80ae097a1dbc3b700cd3b5623e87728d23125419c46898d121a4275bc0d51d6d3b4e1ec8ed1890633aa339c53d0d8e19cc2a24dbf843636fa4a8c9510846255a49dc151029e24ea405c5af101613fa58acb15052629c2767c79b05662282766c7730566207a46cc7bb05662362765c2bd0f753b2648682b111b13b1610e8ec491cb23943e982b10f4d3b1623e85c3029e3b12752cea50f353b1e26a843d08ad3b1627f8705161f19643498737060205e417685d4961b2c3c5864c4988fa3282589cc490b06312a587c5870b0a2c4a586cb0f0b062c32761c5af0ba91c462e1814f0e213b0610e847d09fd032600880c89d7f18e47464ebd83aa02f2754c0351d51)))) (q (q (ReplayFast.packedGroup 6 0x26720c7c09507da13d424184f70ddd025624189b280130f4c4ce89ed1406009c29689f6800b025400180050012063c4d18cd10b020f0a0c7c003000a002450340958006001400489eb0006267c00240098a4a0022002c003012a14944f7847f1416061c35a86c10dc2001421a89f5140a11ac4d9844b135502561f2818f07d6100420186e307c627ac4f284f709e613c46dd89b9012a1b3436586fd0db2131c21485e91c4d0f8e20089e509ee13cc278854d07c6280436543eb8802100c001852509e613c40c389f10d6a1aec07086c10dc21bf4002843507d627f44f989f9099211ac0dc89b3125210ae01b80bc87d713dc27880030a4a061c35b86d9085215e435d86fd0d6a320c37184f307c602542a68dbb0ada26ec2f484c687cb0f940c783eb1346279421d86cb0d861b64364899907a627321f5c3e5031e000c29281870d6a1b0400283eb0d8a061c35b86d90d6a320c1e9899a87d726942aa89f287cb063c001852509ee13c41f281870d6a1adc36086d9000a10a42c389c109ee13c40018525030e1adc36c84290b0e268427b84f10a4a061c35b86d90852161c4f880ed07a6265a1f2c003031e0ff427984f1134627ac21789e307a6266436486d70dba1b8437e8435099226c44f3418f8006149427b84f309e20fac201840108be00d40c789e913f628240c389f10d6a1aec0708c830dfa0f9426480871ccd063e29284f709e211fc0c789e513d61bb43788c830db61bec04a842b13a226e407081b9190d0fae001852507d627a44d389f101de271a1f5c0030a4a11fc0c789a307d61bc24cdc6c90876266a364c4f709e21b226ddc4f709e613d42788e731cba34b46128961091225aa4dfc4f709ea13c44b3862512c51b26076842a8d8b13dc27886b70db210a42c389a08aab00ac364843a885f001436283eb8db626fc27b84f10b0e03bc217409589ee13cc04a855507d5283e27b84f309ea13c44bd83c712d5275e1798464878713dc27883c308521b6436549d189e613c426449ad8b0e2742371c53113ae1b8c27b84f113de283c6dd86d7135a10a26ddcc83078633461ff89e4941f1b8c4d189ef140f0a4c4df418f89ea13c40c749d78dc627b437189d70005280636c84290b0e26fa4d8c1c5089e26c24ebc9eb133e14c44f749cd800a278a4cfc4f709e2160421486dd0dfa267a371c0030a422734371853108fe061c35a8a010dc210d2004c9d70011280635a86b70d821b640028009140a27d4505846b136626ae20283ed1355002627b84f1001126ce27984f509e2123c4bd49ab89ee13d4377c4f1091e258a371c9cd0006148427b84f10dc600ac23f89f7077e1adc36c84290b0214c437746e3800614844d584350dc61aec0c349ab939a26ac2018003139a148427b84f108fe26cc64886b70db210a42c086ef940a112c505447f89ea13c42e581870dde11fa4d9c52109ee13c40c386b70db210a42c08a051366113c50549ab8a4213dc2788531135616044eb8428887713dc279843a93ff077c1c049a989ee13cc25789ff0e4e1ad464183c307ca28340478403135127362908a0109ee13c40c386b70db210a42c289cc940314c450649f7877e334421ac4f309ea165c21a49f189ee13c421589d78b1a061a4cfc4f309e2267a4eac09d003d26d604d801e935b16144df499f8bda131a2a8c097013a10721e1c4f709e615441f1400589ee13d41e1400393e2000c4da802d09ee13c45078527077e1adc36c80048877023c1f24003800627c2004c58108510016214858713a9000e27b84f309ea13c401c8e79135a283c2938dbb133e27542c384290dae1b643608c830dc21adc1df8003000a00241f289f714020ec4026809d003e047c08e8a0713ae167421d4e79805613dc27889d501de10ac36c86b70eba283a6ddc4f709e236ec21586d90d6e3a145074dbb81e6275264bc5d10a95322629e80410d6a322463a8c969b2f13fc6cb84689abb13141b88d5c9a3b34742878d4e922b109c21289148c63043c08681110c61340e6dd8500924308c428046a798be098a2ebc3b5087e33a22cdc4310b1b1b6c35c457f84260de42c6439d86de0e72251c143029633a21d5c223073e1aac39b85c10bae1abc38484ff02a2248419385c1044613c41c684210b0e15fc728839f0d561a9c32c86e70cda39e462b84670b36128c08980430755248619382231a0605f42c389209e070f1c62dcc5b0416107a689c2c3073d315e0a8847b1e050f761e383dc909f0f1c6d140678442109c27f406580ce0004032467d9922344c26545758a5a18cc2cc884e82f70c840bd42b78aae0fea0d5cba5175217b45d54145856e315a09fc145027e33a410681ab1add012e00f8ce900960ab21c9c8b90f3a0b0c46842a389ee0e4c2ba867d0545064e0ac81929eeb139c73f4ecb9d96243416087b09d970afc7654f7389ce08ac24d85009ee3143c28b856c9edf084c1bc80ab0e1d38a61b58e291b4d13b6276860a9edb13a43054f6b98c22ec209ec159067504de09e8005026d07260e281c915dd3da601283be9a1b0ad46864f07863e3c1a6b5c0271d05097e2a0825e896b12d46b5446389e6118a335c23d0cd524c625a89308d5b12d43564c998ac632640c34f6797ce173c2e88bf49e272f7c2e68be29187172c6804815919e230c23d88149a271bec35c4d018a5a) (q (ReplayFast.packedGroup 6 0x1246248892083eb166417381f48913396c742447f97ee2a941468b5e832708bc0c944738a7a37ea238c2530559119624e82cc8293082c10280790292065222cc14f0dd23c1a21dc3311b710d76261870e86ab0d54041807f0f210d563b4808110190a5e436835506ba21f2126c10904721664088850d001e093473441b7852e21740db862108750a5e30e81b7836e210414b82bd0ee90a5e14b8809088f0344220c2271e610a5e220829710b911060db843b857e210214bc29710be06dc4208371087621642628e751032020408180a70882214c799870e888308042c78403080212e214bc0d11aee20620dbc85f08761d6c223877501a208cc15682ab052e17942f1883910a609dc0db820d00a60414083802f003e049c7a64297809208cc42f8859088211641ba80d1055609bc26285f70e92041433b80a7052d116639c880888831584220444785821106315885c887b10f47a6443b88761dd4160862910b910ee64d8818886b15842c5442f8b2e044c6ed43f99bba21721f9c391029e199a1f1c1a3098636121afc3750da905de1af8176879f019c213851c87872b642e68adc815302a405642b7880e0adc20643b58a56149c2968c58859b020c0cc414d803a004c0a642c98436087c3b841c9839229940e38a948463061c678846483eb14f417f85470e2a31d40848251001a0b320f9c02b0771023611d808d001d0736191839b0d5617cc35441b5902e218409788a682ef0c6416485e50b5e1a1c347869d03e900c60338c131a25000e001848f0061000e01881b509c213dc0bb84f3006218b44a680030b4e18440f98501124239fc11a884511121894314861f0fb625bc4b6897105860c9c1b881cd073d06d60188003076a145429783e3036a0804101823107e612dc25c83c3088e11c420683df079e10a21f9c4d1006106d60da803087c700c40da803104020f8c27a803107e605dc27b8887088e134400183b507aa0f7c026852f0a2a12e4214840c876b00c41f9817709ee13d41da81b5040608c41fc8cdf110d0fe666f83c38062187c31681770006169c30884f703e613d44a5896910860dc44df8629064e0f0c4b241cd839a38ca1dac03100060ed42cf83f887e7134c73f43b580620fe41da81b50402147c26783f287f306d410083e3899e12da0dac4cf0a0106ce26d8928806313d427884f702ee258c24184f312d610f41f183cf0ebe0f7c21781b50366007c01883f8885f13d427884f702ee258c279896b087a3d0a214c02f13a90f8e278817709ee13d41f1896287f3135422c43f7844a06521f5c7550be905de0bb83d789aa243a1e1c1cd06b338cc1cd417786b205dc1e1862d07d63c0c1f583d709c224821f5c48109220f5a1f2c233074d0f0e27984f109ea0f0a0bbc4f309ea13c40bb83c392f60ece2418f0282ef123c1ac84f50c5213cc0fe897d0c5a254c0e6800302ee14bc1d9417789ea13cc3b08177123213841f283c31a05073600185a70c2a07cc2c0858503990d661ac84f309ea13c44bd862512fd0d660fe800309e613c44c585d91e0507f62448f02831f138411a850082ef000c2d385a10b3e0fac1fb86250c3e18b40bb8475031e185427981f309ea26044a9897f06b2382c27a84f312a60c4c21483d682ef0fdc316861f0c4a0fac00185a10b4e184427981f309ea0fe44c0895312fe05dc49084bd06b207f41898429863a356c49c435989e613d41a9837106b2223c632894883fb17d4322839a82ef13d4279897f12a6212c1eb84f509e626040f981fd0ade246c4478da707be04bc0bb86aa87f3000c2cf818e87ef0fac001859f09e613d4278897b031f0f1c0c743eb8006167c1f6841907d610720c7c18f083d0f8e24183d487af13cc27a8953064e212a1d9c9ad141907e61f6840483a30c840e841cd873e38142e9400987660f0a001c42f000500162678cb704061402001c3d707c613dc27a80030c4a333c4b3400380120f5c31683e3000a000c30b84f703f207cc27a83f71296133c30f89211cfe14044b488430c52221c11a832712ca0dc43ec839b05861abc2c486630bda0734096845e87ef0f5c66783e287af0f5c1f1800908510f5e21a83e300120ed41fb83d70886106420f83f9096212bc102856b08bd0fde1da843507c61b8c1e484410a3e0fdc20e82090de910d627b84f109ea258c217c3e300123b1a214c4d508ad0fae104841709750f8e27984f507c60fac214861f130110a600483e30c5a13d427983eb12a60014001861703e618a44be856f111e0dc421484bd0bda14042c4823505861f8a214c4f507d613cc1f180090c5225f4316895309c2140411a87e3058627221f5c00907c60fac1e384f709e610a430f8970885313dc001800500120f8c1f583c709e624641188845046a1f6c2b788890c5a253430b81f903e60dc427086250c52117c4b7896d025a0c9c161839b0b121abc2f688a887d72464101847087cb13dc27984f50406081466f89610792107a1f1c4f109e613dc4b584f512f600245078c5a87870fbc28f418f841611ca04ac1b709750026247818f09ee13d42788009012a0f0c4b18975087a135c25943c3812a0024247818f09ea13c4241898709ae21d2004c483091e000c27a84f1092626142d684f509e2123c27b896309e625ec0c7841d0832082425c800500060f4c00489ed1352) (ReplayFast.packedGroup 6 0x2942ad827e90a7089466c81e49097036c00f4849884a3b72380c001001a04e204acdb307fe02522a5c5e3097e19b438084fa8a93152c2818548908b0094703484389d634e2280c3231d86370200bc0170a01210600b8a4e8853005c214404b802e012a251c017094520e600b8d88827f005c09f4833802e358a416c0171691208600b8db0903f005c4bb4815802e35ba0a0c0170281204e00b89728e2f005c38b4155802e05522b5c0170ad5058600b81609013005c638415f802e057a00fc017003d147e00b851e8fe73c3c774466b8222166433547ed896e0ada254c21709511a76117869c87c70dc41f14031844600c2376c1b10dd9052624a81488fcb14b470d4193865a064a164c22305911f8e1338d1c8fbb000c4e247db802e33a2388c3910e211f667a3893e8f530c6458746ad89aa1ab23d3c3131ecd1e961938d0e83a3086c0e8476186323cda3afc3771ded1d6e1c88d3a86370c6c6df4755815e3bca3a4c3251d891d0e069841c8e731c9463b470f8006278237fc1af09b234ca37dcd3d09f91bd61a883828de3125c2ef44e38456138c0f346ef88fa1832376c2d306a11ba6414856110591b8e2838e60826b00b409a83be83930724673438f8442109c651438d871a068c1c746dd804e380a36dc2bd10551b560978e6e8da3149433946cd960a3d6a1e7c221079d1b2e2628cda8d930d9467246c584c20ab2232c33508c9118e1c684630d5e35b2361c3130bbe012229fc1ad0691011629f80448b170884213858a8d531384248469d865a14541a183a68d0f13bc2054515865a356a00bc515002e092233bc4e90809191623a83da8b9f173c3cc4617844a369230ac4e908b918461b287428b1b163421645f7898a085c6a645f589aa24c20bec47d029e0c7c0be45cf857a22d206fcf5501bd15561bb8f5c800f388c00345018a3e156415544f78a2237b21d8c8bf08462332017c02f0b9e0c6c18b890c85773154629400780ea3b6401983d311fa020c1338007057613dc60f83b10aaa208a1d8c01d0762358a27bc8fd04ce001c00e8ed900660ec46b185f511fa020c76c80330b1e0f4c76f85f711fa020c2c785f50576099c003801d00660f4c4728ecf04920aa4156850f0a220824102820b19520a0427b85010c3e11bc31a834d0a3b139c1c544f789ee0af428e45f59db200cc1e985548b9f20a418a883e85773b6401983d30aaa173c1e980331db223f40418267057618b42c785f51099173e1e980331db223f40418267000e0aec2e785f780e609222fac3d3006623f41338007003a0f1c12485110a6610fc22d845713fe323c20445cf803a163c1d885551ac63b7a15dc2bb0aab2a3c2ef42bb983e2c4c316858f049214cc2e782bb0fde3bc215dc5f502ca155415d8de48beb01243b582bb10420c5c46f45cf9626307c2e88dab0b9e161462745d398c2297227ac8131029028660880ef155501367188eb4805f23ec41983211269001e017800707620134019801f0ba602841e985f50a4e061c2c186b718f20a1c2a2853d163500be00385d30142160c2938611000e174c0508583006617442e588fd04d62a3c29383d3166e13d474d871905361af45b78e1b005e2ae22fac02f1ddd001e1d8804d0066007c05085d30a4e0f4c2fa8b45189614f42fb86170a8e1c5438c8c750d7a185404d8b810536001a30bc5d10b96307c2d68c508bef02842fa8b450a7a0f4c62583b1009a00cc00f85d30a4e163c2a287190d7a185404d8eb70bee2e042e8829b184209ac45046158a4e386c56945f78bea2d141d8804d0066007c2c783d301363adc5c0829b114223cc718826b0bbd17d605085d30a4e0f4c2c385f5168e17dc308cdf70a9517de2e885cb166a16b45a545f58142161c2e985f38a4e14f46fc45d3809a0ec42f985f50ba62dea2fac5f316820a6c0508c3f0b0e17d41428aca8beb0ec40268033003e0f4c620858f1d6e2284041826b103e30540b985d11616167c47945f38142163c1e9804d0762160c14982870be62a2c0198e311db2007c2ef8b7d1d6e23440408ee88be701341d885d3805e00cc777801e805f01341d8802f136916b61358dc487eb077479740a1876200cc52783b1009a00cc00f83f507a602845a180751626163c1608ea511ca020c135862d0ece307c3d2817308fa2c343d4859f9b02177a1fac0a501361022050c3b1009a00cc00f83d30b3e16b42e983d307ea0ec40268033003e02840778ad9050e3bbc54640a187620134019801f0b1e1e6c04187730142293c3f9862d11c9174e626829315a102861e080a108f21f741e387e487eb314c1498ad68143102420680a107ea13a41f080a5097a13ac3f687fb054e3c443d386ff0da210522d6c58f014e026c75b809d012e3a94472808304d618b42d685d30ee61fcc10e80b3080a13542748f11097a1fb43fd81a30bc60de41f58c490b4e177c3fc45d3856623bc211841d11d516b6626828716fd167e1d880331b620204026801f0b1e0ab476b82331e7916261e8851707f5155647688f108f22082268c55909a1147641f847d12ad13de76a87f289eb151429e8b330b962cda278c5271d35135e01584d38a4e14f470c41bd837a043c09d44d19ca609f404f82ac899f00b467e44c98846212225dc083104912e606882ac8967124c2ef4235846a2462258c5591ce5))) (q (ReplayFast.packedGroup 6 0xd3c15582e10e890e5e2988249002638841338265037e03f412584311ad2158c1cb86b88db303f40df8e210a6209240098d6904ca158c1cb82670496252c534816f19ee34da35cc6d9050a2b044a58abb14d226ac35c439785060a3c1cb898b14c510c64a2843104a60a641338265037e25f431189969357252c4ccc0f315792516218826704ca06fc07e82530ad2188c4a289979b6a208a218c29904ce09940df843112fa09941298e2104ce03f467b802e92fb2aa45228c0d13b6276460280ad180d10c612982571c42099c13281bf01fa10c44bbc02f072e11946b0863785823c044be4431851e14c42b18ab5142e2aac53382a50ab239342938727002e10c42f486bb0b2218dc55c49658e360af415988e906f2219a4a2c28f155e23dc38dcf5913550f0e148828f078516162c28291051e2ada36fc9991581122e1ec83df09161d522b1c56305060a3c54341bf998203f413281bf197e1b7c561889f11c91b7e65f85111cba144c287803701fa02f444f8019003a026447283a7040630d43a245018b1e2392017c02f04360afc16087c1062e1ec210dc6df057e3c320dfc265006e03f474080bd1586095412982570532375c133824b0b1e32fc718852107be11d438d81bf107e309405780dd07fe014c66b802f0a0225120dfc58f180e29146068c05181e03cc2ad83b7043606fa38dcdd70b1e099401b80fd1d0202f4561825504a6095c133871b072e20fc61280af01ba0ffc0298cd7005e26fc36f483f87be0f642468ceb0916208a38dc2910b1e307c6108c2b149203cc2ad83670f751b7e3b682c1107d0fe61fc82c11bc51b665b98b71145e2dd457280f30d73149c4bb458595520a4c607456395520a145b041b1945e05bc57240fd8362158c04080fd0205158e652826384be143c6a783d881fb375c07e8037036202041ec805704c637fc630826516da163c1f280e11d92158c2078cf50db210b477f82870dbe0c945ba87190a91158e1ec80570a820f7c2468ceb1dfe122c1928321132d06c607e81b10fc633041f287e31bae03446a8829901c2092c0408c9b04a63a8c40089450a02163c65f8e310a420f7c23a802f037e2912280c58514b106fe2c78c1f181a30144e08727004e268c35f86b70d72141c29c867f18f21c6c16281bf0a92158c28088fa928b163c61b8a531876303c63083f90b8e152438c86bd12c91f8e1328cc08db330dc5298c3b1862318436c40fd81fa1f8c4a249bf94ae05bc5864945820600dc69380fd1376163c148828307b2097c02b826504c60f946ff8b8316da161c1cb894511de220a4a2c361069e251207ec0fd0363040c13388fc81fb034401b89bf04ce335407e8ca50a223a040258d1f02c239cc0d8820c937f32740688d51137603844df8cc093830ed41db49bf84a609941ef829109260f7c1ec88231842307c6158a49182a1b642078ed0937714c465289b98102375c08149b584c220e40b0820c8b1b14ac2c6872682a71f040a987cc93631f240a987e8935b05c47b481350d7e0034320884480a7026c029838093573d7c3c0455b8b0e03cc3e943fb805a268a04ac09b0ab6332c04a83fa8e8f0db443046d98b1a3a12218c52f0bf615b20dfc2c506361522056c527004603ac2c38e1b076e37c435f86b7001600fc01e86430cfe31e436c80ad058a15242188215064e11f41cd8d0b0d5e06fc0ff4717933a0b0474f405381361d1c0eb80530e2d1f1618d87c492e735ac2e589730d6d26a62c384f0934f24dc1ec487d9012185a31dc5cb10fa35aa281c041004e018431d864118ea1afc12785030e4d269647280811dad268e2938e18933b010429e80270a4e26724d0c5271bf1267e2938e94933b19cc2a282b31d5d266e020853d1bf9041611681049333173456242639cba026c28b826304f5265e47382b512b9098e00f826303620b4c1a6498b85de1ec415988d6930f1e3c3158ea4930b20e41064981823a007a41dc89f1949184e2d7822119c220ec23e84110c26202a1f5c1a30bc60faa337c0bd101219ba499c319126525fe18e804892fb0af4160890c87f3377478583f892f70074420497782de0eda4b9cc790a9125c61ab872a92df08146b2496d82b208324b5ce87069525a611680d10419259e210877092cb3a1461849638a4a31ca182c2ed060918ce3198cbb1d05258620e8c251e45255e11481ad06f607924a9c20d10723ac24a6c2271865252e53c82671431142e28585b687570c9c1d548bd884e22f22cecc791be90b3e2ce82ce8e5b166417f83050e5a275a4a4cd8f1cb924fe2cb8dea91e714b447941a5834a1d6a49ccebf008924c672182de924b004449249299212242c25f89109237396c74648f385da33ba09cc11105ca04e2478cc910d6a04240888599060a14b46488e370d760c7c6e348ef81722392342c1c5099d193e29386848277044c016864f027515d6176857491db1e343c284bf0f0d23ae29985a111bf0b7c00a8248916b3224742464b818a15c42b0864a9153088c23b85c10a0122862b285670a3d223e0ed8c86911304741fa442f85e605bc2174437822610da443c5cb030e21f635d86b70e3a31e439f48758156350209ec13d062115fe63c8e1305fa15fa330c22101ed15fe2a38dcf00c50656330857e80ab20240ca405180aa0142436c4c31edd217e41c81e6814b) (q (ReplayFast.packedGroup 6 0x140214dc61b0c3e06de10d8ecf07f20a6c1e1843a82eb14040db817505260c3a0bac175142d1406771882f05261402417cab30b962ad23facaab156a285c55683b50ac51f665338293160d1f16745812a8ebf2d2c1498a828d2f078c643455b8ab60af415f87fa8a0336ac61343c39b5a1a5c32e83c308fa14040be46b98d7202046eb85ff0ebd1f0613282a88ebf0204298824900261d7c00a80110fde15b4155851b0412081416f835110260e223afc94506fa394a39ac7350ebd1bc636886f1105e05c41428a168ebf2b9c1428a6e8eaf2aac1428b628e6b2ba42e6828514e11c3e55c828516dd1bc65b4828515651b46533828515c51ae66cf8dd70102388429886d104da094c12480150d720aac10482050de2079c304856d070a146c16f896a8de317fc1c546b98d720202368c26501020aa435cc5ff128918de13b8347101208322cec1e306f636522c2c53d14f5158e0218e851be21adc160859c8ab71f5c160895e8a0336b4347873507863a9c2ad8d7a87873d2415f83c289e3144473944d190ae1f644c8448b854a09dc43e446d89a20aa221dc7c1058224d21e1c2c10fa10506093845c80ab081419c8149092a050402a429b81020d4c15e82bf0f890a463fe87f50ebe1e2a147c3470146394a057c0af1da507d6057848b091a0ce20c2c1850bba0ce20d8c2b511ad04ee404896881fb0ac443540818102330412188fd0a620a6a040c081027606c456180fd04da00cc4d2809f913e0922040c1f5027606c456180fd04da0a3c019808101062a242c282490a22027c1e141f5827606c456180fd1bae09b4040850101fa06c465f826d0106020428885211bae00dc09d8ac305320aa404f889f005e07d41488c0d16623014218c53d0b063a62187cb07149205c461341f598562cd460a8c1f09e106fe2e6852503e906c609d80fd04d606fc14d85310492004c1478d6903610a3e35c82ac837f09ac09d80fd197e375c28881bf1ce639740d682ad040a0a3c27581e8851f32fc01b826b1bae06fc07e85111cba21040a1813a85070f6423683de827704ec21d80fd0506355c147826d0c560e9c01982030c4e092418785311de21612147c0fd04d60a6c31b81b1851e10c40d88563050a2dd438b8b708c6f18843158944853703f44bb8637107e158c1498c3b0e2e30c2141c13b087603f401b86d1190e32fc6eb889f037e09ac1d38b6d0406189c1878ef0837f03f41418853053606fc38b8b75050e30ea368c0fd010232fc6eb8e3109721b42141c28305222c745c18a310e2e2dea14dca53050e28ba0dfcb71050e30c209dc0fd129604ec019826b010609242888531037e2a242c283c30536027e15688410416027c6aa8280837f06fc14dc89f134904ee4a5813b0536140231bca530526286214dc13b01fa0a6c54481570812103426a8e34853700dc3ab413b8a62375c71082490026008409d8d690535158e560871715750a3e141828f14e62a34509871715150a6e472857901fa15a44b284310ac60a6c378413b81fa0aa42988249053200846eb80fd0276158e31b870f0ac6255a3c7c78f1579255e020850300c2397c617470f94a2292c4d48a4c8c6f1c3c4db8a2914f22cec59e80ad167104ee29882490042375c07e828f0c6e15a438d8957027603cc5688717158d255e53e80f3142118de1478531049200847108dd701fa251431b82990bf6255c4be813a8c6f0af431b413b943e286c50e853d027525f62818acd158e2b2429285870ce5255e53e8a1114c22a0c53f80f305ea37424a5c0811372252c4ab8d5692ef0a441478a2115b22a0456587178e2e0ad44ce4957997e38c4368c5210a22397407080fd12ae214c2e986d1145e38045b8495785060a4458e8a311c022dea4a5c0fd09711b46143829b1876294c3688c3c90a72c641438b3e907f29e41498b3e8de32b945ba8b710db314f41fd4099813202f22b1c78f133110c658c828514f10e5e05e801d1eaa11b40b341bf9d6e34d20d8ca2f050a286209dc587134503f609d8397037e03f40d88a890482090c00980390a220a044ab889f1ae506c66a4813b872e03f41328ac3027614040df8265027616141cb8ac304ce03f412981b110a60f0e0178623104506c60df813b04a609941cb8ac304ce03f46c08d7d113e1614218802f0de20f0a09dc13b0a620e5c1328ac304ce06fc07e86d91c420924142828f002635a42b181b110a634da09dc1bf072e0994133825704a6095429886b9002e146c1558299158606e4710824907be07b400983fd08a2394c4b08c65107e18d44be828f0276299c17a8ab88f1f03bc0758a4c8277299c555813b15611ae610482051c4207922cfc62b0f1d0e5e1cb81bf01fa167c31586b90ef125162988e4c8d73352435c86211e7d1b7e28782608d731ae41218ef50a66189c77385af158a0a4c61e46b986e63bd22cfc39701fa35cc2c78d49072f06fc1cb8a890b3e02940df84088b3f06fc13283970b0a03f4129859f0c5636e43138ef08b3f06fc1cb825304ca161413380fd0d72163c218c585005e10c41498a5301d63584232849d0b3d10c64a286df08611ae635c862310460f0c4a2cd8119ed0f0e147829107862b7417880488d7300bc4bb8d81078610c63788ece872f09942988249002200541cb862b0c420e9c726856d1ee2080410182050a36) (ReplayFast.packedGroup 6 0x22ec15e879e809f1e6416088cc805f085c1098798802f00bc315802f0b1e00bc00b80810ad20e1200bc02f0c3a00bc2c7802f002e013c15482570556035403d804b05b22282027c19b002e0aac154804f01aa02041c5881512de094c12b81f4833700bc00b82a904a6095c15582090a62388413283510c6a375c124801500420b7c2c8862310460f643ab86d10eaa0ee423086b50dc210dc5b382851561027e413831f11f1005e00b809f005d054e49989588283170c18c880a813f00cc04f40a18a360a0200bc02f0c5600bc30e802f0b1e020400b828f1bae020477e838a802f00bc311802f0b1e00bc040838506860504136825310460a9412a825704960d1c13b833d071606e4314857906a615742988e211bae005c1248d570b22005401083df07b211d41e080a10b4e11442268483102630743f6820f081e3d84411819b02a6067c1cd86ab0d161a4c17d82f9022606dc35a86d7077210b460841b782121b8416885c51b95067e3eb87d10f9e12fc2fc40a1878211d441185a5086611ac0b3820d041e054c47b80a117f2308c3198b0282a7208c4d8819b02a60e6c0e686ab0f8e3aec3f3419b8f6201243d6831b0ed1050613283c3067102b610e876c80ab0a0c0b3402f81021ae402a819b015a347c01787ef0f82189c114837b04da095c1558209028237640bac4a30555050615580d5041608240408037197e07743ed85210a2639c416e8ef10256175c3aa8279050e2d945168b630ac62daa06ccb6f050e30b2017c055033602b468f86b90282067c136824b055603640ba84a312de086c01784930de105d606c8e31096503667658ecf05560364104820501aa06dc0ba8d8112de079c10d84510de106de0408037197e07747388919036d066e13382a8815b015435c822d0fde1f043138d1f05320aac06a842b041608140568495033508b602a86b901020e0c0a0819f04da092c68f82ab1d96082406a8351085608b42598174845b331c49841759d9e03642808495091e06da0a0c7c100ab020402a823f06f605d40198267028105d602a823f0c4e02041bd862104d2115c66587ef0d7207bc116817504d909a629984f719d905d60dc826919ee3bc40ba87d909060aec1498029149230546158c1b01d63a1404780a884d33be404041d98ebe09a414981d918b109a65668adb0e2e288a11fc0550fde1ae414c822d047e09b4019826904920344290862716ee09b40418ef1058a0a4c59a8c15185614f401583bf0d6e31e460f8544858b29dc5558ab508622ada13ccc19182a29242b18c2a847f099c02a822d0fde1ae414c8c9d16ee08fc6c082790bb20f7a13cccf7015b0e5404083531de209e414980ac84f32aac55a8a17156e3a142c186bf0cfe0b1447b8aae847f01541338c9d045a08fc13c84b3045a01543f786b919ee0a4c14c808106a63bc4056cc151492277c61589dd015a308211fc22d096601541338c9d16ee08b43f786b904f208fc67b82bb9de22aac55a8a17156e1fd42c18ceb081e2abc47b858c84f301541528081007209e41178637053718841c4427980720e94758423f8906327c7788ee315562ad450b8ab71566160c4b9422d80aa0e8c04041e19996102a0eccb4b188e1c5c52f411f98a2173462640ff9b560aea02ac6b90102015407f837f1996115c34340ff83b2047c0408385067e09dc040834303b2015408f80ff1d961ae4133825304aa0a9424588150c2e00dc0cc8e7d08ca3b3c22880d90459076608f80550d72099419a81d91ee618ba02ac11f01fe3b2c35c808107060e2c5bb834300aa07841368ce300660924299823f19c6063411680d90c363b3a0f0c6b901fe047c02a808107060d0c5bb838b1d96094c0f080390c363b3c06c85fd0459078615282530d7203fc08f805501020e0c1a18b771d96092431b853303c208fe2ef8ecf01b214020f0c189045a036424b8ece81b30c64191843a80ab09940408ed9070609dc19a82ad01b20cbc02a411f8d72020414d811f06fe332c0f08cbf0d0d0786040837f19961444739868683b302041bf8ccb028200dc3434141849214444bd8280823f0a6c0a0811f002200dc0408385068e09dc15682051025047e0a0815701020e141a3834301fe0a6c35c8841055a081410581d9023e079c204812b095e38d20ecc08103c63aa409584431c6a101208fc08103c2047c2058c6f1c6905060408385068e09e41a180ff0ab60a6c76586b90496099412b825304aa0a940178141007200dc11f87d90a3e138c0db85bb0b4a0c3c771844b05da2fec2f68bfc828309dc04083431d96092400f853303b20504116c22d1dc5050604081d9111e078c0a043c39a2a0c4214dc0ff16ee02041c586b90536055c2048e3509b6103214dc0810716092c129829a845b1f641768bfd05262a9a07fc08101a209a41e180ff07060fe46af822d006e18da07fc37f01fe115e2788cbe87f30fe401b8d5687f30f0c06882690d72092429984b90496099412982551aae02041c18277003e0d1c1a9845707be187c053808107060d1c1a1835308ea1f14221843f0c36208c60f84d11e0a0fe449d804911363ca44ae44578c3e029c08f84e908ae12dc23a861b1046307c2688f0507f2226c650898c87f32554359831b0d5e23ec43d893d0cc61b521e1c0d104d203440408ea107150c3e2ef8ecf07f2))))) (q (q (q (ReplayFast.packedGroup 6 0x209c42c883703c2216a159c1250419057e0af846e80b3057c23580588563367c13642a386ca12a20e6c36b03990a5e1c58b9a84af095c41d42938a4a266a054c02b015207ca143c20f10de0dbc43b40cb81960a8a142cba7173a135c590428395362f045f18af7171a1c2c5ee427d8b36386a131c263048509ee012842e84f314ac2f68c98845b08b414b4269901a2044191881884c3001c5a78ba905162e6a12eca9317520a545cd42579aae08fe6eb858e845b0db41bc8361128d086e0038aa1052a2fca107c36706e60dd444241f585a60e120f0c177106107665a98a97051a2f2a0dbc5270a462f2a0d8c007101d066e003847e8277001c65541238c12147206fc0a5080d028e0518eb8802f005c49340d986860c4205bc3171281020618f832511f1012e44e84c5097e224a00bc857025e2252003c00701be012c00b86231d49005e0cd858f0096005c00389a5066638fc03dc5330965012e06f8007130e012c30e804b002e001c31089a48097066c2c7801700f6020c0cd80df000e2694025813b0fe602dc09185af064a02047228ee2810302040d88e3101b106c6643809b06f609ea0cfc53b07f5066e6cf801682fb14bc27b856c81bf01d400b40b79db2005a017c0b1016d005e00b858f002e001c06f859f002e18ac00b856901020e1400385310492004c6b48011002e00bc13683d912d6150463388a0805f099418980810716001c2988249002635a46eb855d01be005c1a985650c520f641ef817d078211d43118f4f033631f40178d370a3e08741e483cd09d6101c1f0819f057a0ac43d581cd0f41067e69b819f056623a446b88e10846184a0cfc7cd0f961e8c62b86d30829066e05783de830b0fc420e417d91c60af478b411f843a1bba06fc1030172005c2c780170c56020472b801680ff09ec13e80130a220922025c8f505820ad43d54017802e0204025837b023e01fc0c98515019f35f42898e4880ff001c00b807f01be012c08f8ea502fa0cac3138621019d05f6752832b010218841bd85311c4215b4124851b002a0b844c4830c827f120c22f413b9d9a0b0415a876682473c5446c410589d21032025c0170c42005c08f804b0c4e037c003811f0246005c752832b019f037c00387f300fe0f7c204840d014a1144067810511ea236476685af064a3b8a091c017000e3a94195807f0a6238844a2856d0326189c00387f309ee04ec09188f511b216bc76683250e1d04ee39a86d082470b0415a8ee0823f0f6400380df1d4a005c0408de1074609b2082cc1f0b0e160c08f40df80fe040a067c0cf1e962b62067c28505262e0a03fc017019e001c03f8ea50656020406f837b1c62078c0ee826d04b2096c01b80b302c21d1407ec75108b9037e03f8007002e033c752842b012e027420e832b04da096412d83d91dca0f42067c08100fe001c00b8ea5006e3af471883d907be378413683a10662375c0288ea9072e02cc0f1801f080a033c091845c819f0144106841701bd01fe00b83d9197e143c78d4017800e239476b8d57000e3b5c03f826d006e005c472808111de02c41c183d91bc2015c05bc6ed003d01fe0038ed7019e0cbc77f808100fe375c18980b7014e005c472835311de187c693838310020f7c1a88475058e2224082812f027603f4441413b857e0ad44334105961a0bdc346868b0cc6197435581cb0736220a067ccbf0a1e001c4728d2707be17740c28339019e034c24640b7800e0204477838a815f124c348407f9d920afc0d84017800e239476b8d571292001e00b8006809f362c3dc404b892a18f2003c007015e0aa2017c38505aa25aa00bc01711f9001e00b88fd0096020405b822f000e1a740c9815904ba04fc14d40078096189c00b817d0c56001c0f78ee7010204ec79f8ef50482090c2d780110a1e14cc13081d8800f020404d807f1be6012c05b822f002e001c1bd81d51ce6145c1d18daf12de1b12003c017009602dc03f86270c563b9c053862d0c421de477a80811e7e0e242d7808106a600bc0278007098a15841f588ad11920c647958477087a231205bc04b0c56012c313804b016e07bc0be801701023b9c09d81050ef23cfc0cd8e911dea090c2d7812f0a662c52082c37b020904ee1be81058482090c0098e3c816f012c313801700fe012c0be862b0102188479f8ee7033618b4027859d0ef2155477a407f993a012e025817d0b1d012e00b8d7300960344082809b016e04ec03f8d268097067c00b8d7302fa0204025837f017213bc0f0404b81020e0c0408343009607d400b8d73033e3cd40db41f5809602040cf8343002e35cc4168017036f186c19d830c8097005c6b9804b024f23f408140958482090c00886de8097005c6b980b70102067c06882ad126e09dc0be81b71b461bdc02581270c02025420241b7802e269a0cfc0171ae60344220838b010105f604085ff128a18ac0be40078b5e02041a9804f005e13142fc847507aa001c6da419b8eca0b0440b417d81020e1400b828f071609dc0cf8623088e0d0c0be82251b5e066c4b68159054a0c420cdc337102a089477e8cbd092a19ba0bec01701020e2c0cf84470c52173c0cd855d0c460cec0be830d040632f40b0417d81020d4c39781b70f2a204445c88a5115611f432b874901e605f20dbc2bd0f221d943ce8f410f25067e2238d728337) (q (ReplayFast.packedGroup 6 0x14c465f8e1e8007100c1fe804b03860cac23a848309aa13a427589b300060124027843b0c62309431b800705660de4282404f8aba013c13289450551000e02581c307fa13a41fc832b0402000c61283c90b6605fe00383751779000e0e1804b065613ac27483f9040211d425e840309aa0c4c001817f1b3e0dcc07742018bba14c446f41c38386012c241845d056a18841d383f904020c84203839f8aae364a190c4011cca3d8a15ac62104520fe40f481a9035e11220e1c3fd00960e9c102841d000e0ad2027c00715ee2a6c5d881c3009d0ace46e892f0f7e07261e7892a809f21c4439851710c9012e2c6804b062611d4241845d08660724003804f1bae07b42d2404f80920e7c027867d0432209a0e4c58d08ba120c00382b31bae07b40e4848d06422edc2238bad177a2bbc65685af0a391636274862e809711d402581450b1a001c6eb86830b4b072431841459bae07b2025c55d07fa13a420184eb128a163400385a5087630940a2804b173516960248ba115363bb405586388b1b001c30b432186420d9c78084270f010c861b98367110105160a2804906423bb42c68633044215cc2138cf2856b185c024843b1e262e82025c22d0e360ad470e804b0b491a0e40086170392012431c839e8cff149444345178ae633cc10e851688cf117422f848308910e7e024845d08be10cc23a84830cfa242c413891d073e1bac233467d8d9a20946c589068cdf17344b1458d8b1a012232ec2210f6118f606182d08c2f18f430b465797362eac1758b848c7b18f457f82ef177918f617882f315dd16362c68327103518e643783270ffd18ce48683271051185e5cd8bab05ea2bb2250c78d0fae1ddc3d287fc88d311ec2e08151094211a2304ca3d01da2a7a28cc0151c22146470a441f8b6610ea06bc0d7083d061600f80d7030916e62dc87d28b070e8c317405183ae0142151c7b90f7e1df415187ae81df03bc2c145b98b721f420bfc2910c12085c79584fb0f92185c3bb4003800612343198639100a21e444c889510d2224410c83910b861ea42b9817e8c73109c11084fb100e185c43d46338c121dfc3c687630f121e143bd821d0722170c31946378f6a1eec3d687690f721efc3d087b70b820e4410886338ae6152a318c8710efa109c439404f8f6a013c3b442a78fb60a9a148c2910ee9182630487708bbb17745848c3905da2ffa080c4830201185e3d487048c27235446784c510c518263fb87870ec21f0a2fecbdd159e03ac52a42ad99520ab2245c48b07b111ae2358cea8bf3099465345dd8bba2c0417a8c008bbb0ba41758b10895f2f045ef8a3b095e2c9a17dcbbd15de2ee45d68b870a4a0bea2eccbb9146e2eb42578b2285670acc5d845d78c72384a2e7ca25147228cc1a38a428b8b0c4419c45bb998a32d22dcc421084e1f2a2dac425129d10c62188847084a215a025c427009516ce1e485af0fbd16962138e511219035e06b884a866f10843c1413d827a0cda2cfc7390d2916766bf8abe8b370ee43c384251115164640a8cd28b1b235c473832510390c761108874850b36d4142415382a60124485831d11f1054e0a9831506462502077c78f01de03cc50c4583952a2ec40768a368ac72024669455b817602cc404418383063d541c0427b8b9a149413d42858c460a12297c0070a5d0a16142862b04da09a22aaca6501da2bda297cafd15c20a34532428995262d3c1448b9a850b163c1368d070af214bc00382848a5f2ad450b8aab004e29dc29e8ab513462aaa28ec49f0cf90c8629783210a3a20f2190c325064225622a2c513049114be024890b064e209a28ec32310b101460a181d300a2007a28dc3bf0dc6268a28bc221042e1d8a28ac52b1cc232ba282c0ab1529048609082de84bb001c12e450185ce0122278c8f7148e2e82271c5810a910abe06e82ae89b7001c5e58bad052a2a5a268c5b90a0a16ca264c56110d90e76003839c895f14f424444a989861faa251c0ab1cd90d3e0038ba2824b04941a7449782420b82246c8970f16109c44d4461919e109c3ce43f98a360fe21e4c46107921fdc21289748793108421387e0868b0c1c1a2820c80130f2400441e5840e0792245cc2519d5115e22b8ba688ff10c421384c888df16045f744658b022bf2231c50f19f511863fd8993084625e222ccaef177a0bb45c342b395ee0bd45f1412182420aca22bc5811751111e5778bad177a0d1c5c343ab875600b40158a64888711545f1443b922e24543d984210f7109a6134843b08830c9c77d443b9ea622e21b6c37906da244221bc12f015110c63b989670edd0e9640b83a5116d10be5da8295153910b610482aa882b37242da8597171d0fe6289856c879b1e9c5f38ba70b962eaa1dcc88d0f12108c44a43b18f2e0ec43cb884911790eae54b802915e10e9619388d087372f045c68be3068e2bda0f2c20303c9012e27c804a872f0bcc396438d85da23c216cc21505b101360ee804c86fb001c68c436b800e1d621b2c00712e10d1e0168632866b001c6594333842e22ba18bc4251a2d0c3e1a185130a2231b414042fb85da1a0a17bc4c308c508c6296823085b313cc1c642c18582236a168c39108b10b161c88630857711ec1d542b5856a0aec1b5837110e10afe0b0830c857b00e463142bb92160ddc44042b59132256c1b4892a83c3) (ReplayFast.packedGroup 6 0x6040ee804f00a209ac561407383c2020405b405180e6113c660818103ba013c028862b1b02375c0ef860b075e35f429080a7025a09b43168313000e0bec1398357069613cc1dc80410a7a3a146f880270d6a1afc35b8c750c8231e4128824f00c6151c2e1814f018608640bc87330caa196c2f8868f02c63c1c07b82eb091901461328ac2809f06040a18073006a060c2278cc104ca36046eb818103be077430581d703a635f429082a7009e083415688e506ae049429f83070635013e01a8181012e014402783d8830706040278cc104da074c0eb8c5f041d013e0c080b30302074c0eb8047009d01ce0c081d703ba074c1d78d7d1982360401a818304d6099c0238ac30bbe01cc05982a50ad62604185882283070604059803500a20f6a0c0c0351cca33240c183810132025c0c083de875f00d41d780991cca0e046648097030207c21d7c0b303ae07740e981df08ea00d465c80510ad60f6a1d1cb87177a0b9c5cd43998d6a1afc35b8c750c8215fa1b1c1df0c150d5e5dc8bbb177a2d445d68bb31646061c29e829b0d690b8e32b82e305e20b6a1a4c5ef0cfd0496092834912220d5c481434986c60dbc47f431b835a16741a442dd9c5a00ec19d41898bb605f20c1c1891c5a060a025c0ed00950b6e0038b98859309ac01d415f8906057a0e7c1f701ca073a15dc07507bd0a9603688148037144c287801a85370ebc49f41ef80ea3a72034c06911f9049e6ab8126814323f40f7401d85b60b7400e80a085273c9c696838880a70a94029416185da3a5a098c7c90fae1ff418d8776825722dc72888cc80773a746ab803b006a04ac124850f1e3904ae05c803b006a38b47458e550672099418840e182c20ce2058c4490c2901662c3846e809716044cd403b8206375c01d8103006e099402c8233065612e4124850f0a22144c0258d271d16041c41080b10255017e2c3898280b300ec081826500b2038400384630172052a02ccf6d0077040c01b8cbf0a1e00ec02c845d00be08cc0838821016310fc78f405f929a0e2a02cc03b02060e8c775403b820632fc28985110a420d4c01b8265062638b412b80e10bd213a425c8e5d08be117423a84331a4e187c1d180b90162200437a829b0252186c17e8821003e00ec02c8449093e0f5c003840308d20a4c26584c70262012433e805f0576243448f839905921aaa15dc421120a0aec489405f9c5a095c070805f1052160429242938df21bf463a86bb030e2f245928e13147104c6282812f0262017c29285810526146c29e8b248a4b28fc1db8bc888d311a4578450595ee2f042828a3a8a3b14a42918bf48a2f14f41284505825e0eda281c5d31ed50c86190886289e72d6c1458bf2890f0b6c16e80150a8909ce1398a40876b0ed42438c450a52310a243c5230a4a311a231ca371646010423144699be22892231cbad146e3d445dc440397de2f1c7ab8a3c862b0c541918942880325fc47d415b890e056c0cb437d89820df21e5c52d1c71017e5e58b2d00be290214dc63511d61172090c29b0705012e0908f2300950b2632c86e71a961b9462b40ad859202b2151c2c9054608643e843c397962fdc5cb834715f90ee65a9828b17950d2e596828b162d0bee5db8bef05162d62156c0d90b1d0a8e16480ad10790a463e787d1097e1f5a139ca2b051628da06ccd4904d60362107c0b3009d036674e80d9041e17ec0be420f81b2083c13982910d52000a148c61f0c5a3dd41c54273891e083e1ef82730bfe083a139c0d9092a000a107c3df01b212542c1800282ff16e44a884270b6902b611080ac81b3188c2ae83130ad2227c1ef83d908ea0f047358e21197e092400880130c5203642d384630b7a114424a8483080e18ac1e883ed082e171415689011cfa3a244b58801077203bc151840307960a440e6880308d21f3206cc2fb1a920f7c735889f049200443148013197e388423a85650ad215e41898495090618ac057830706960b5428f8535041e11c41548209040a0364409814b02fd083e01080131ad2083c1c581b9000e14141e18293165628fc5e48b5b1542140c13980a88527268c5e68b25052628e21e1c4f3134628fc0768aa0841f3cb4003814b152a2eb44cf8bb88297083c0a5434b870a3cb4116817f81de100414884030b5e05fa17dce6b113e092400883df0c5600840098cbf1c4215a405782fd06220f0c10382031ad2204c744834b045a001c17d4505964e2f042698bde89e728e40768a9685130a245f8448d925624bc21387be8797070c1e587eb0fee178c24644a194b62b540758be2891b1dc43e88e290fed087e32e890a81eb087c69180f4888f185c024441b8c720122201c4a10fd110063be87b90f623c243df43eb81d629aa1e5cd0b0eda1f5408f87d68387070c2fe425f87b2097c14243b98b7608b218ec0070639047e192811e81b7036c20d43a786f6360a126c2ed04990166008805886db13cc2a5436789860faa1adc4250c950cde176866a85ef085417b40ff862603fa190c8cb0982233a06bc0d703090ad613583de8007000c159cd9f07bd0a265e38af9068e2e4a06bc3cb01ad0a1e003828884030ee42cd842707720cdc2cd40039a92123c71080028387001c304414b86da0a1a092c36706b60dd44a3404f8296050c00f404b85be049416e40038006188402540038006))) (q (ReplayFast.packedGroup 6 0x28ec5ef84d31b6e380470986c702d6167c18041c78b5a040c22880d9081905ce5ef8b8d05fe0b940e38bdb02e6174419486990d3631d432887010a2d071e189824b04da2e3417f8bc112720f4c5e7415f84d62e840af8083038d057e1338b2717be09ac5d0812d0552057c661860308a20a5a154c5c704ce2c9c5ef853d12362f0214bcbe10a462f6c5e0802d00d5071e135803317ba071c2e38a8f17c60bcc0c48d011781071e096815f19860054051862117620bbc0e3841a831317b46ce8be0810b01d4042406b88e601ac3ae403b81b201d412b8297031200ea14bc07504ae0f6415d8f711c5a124c2418c95067509fe0a5829684ef0a644a4404b8046148c025417582ea003a057c5bf0bc216a40578e8e84d316546f5426388fe10c212dc823067207fa12acaf705e60b945f18cc31719016602c8bec849b0d1424b418f831e0364314861f09c2063c7ba82550bbe18b4490824c84ab39041ef424d8716000a105c5a3061907fe0038aec80ef08a403b41e58b320bb46bc41258a82015c4da40cf8c4618ac00a81e503fe033a090cbf70b9a2fca067c313070a04940038bbd177237bc2e680fb0092033c09041ff841607fc189858f0562096c69281ad0ace228416a83511b3635a2105c6230c56208a0f2c62303fe0c4c3158015104613dc7188cc31b0214cc124830d1a4a004c0f2827f1d1107fe311862b04d1079e24a8159845e05646c840eb81d60932079c55501e60faa029c8ed00a61fc426087f6828b026c69a40a39c62181c302840c80cf191c0334015802a028c30186051b020512030c35700c102461ab8090811b0d5c046408986ae02220eec3570e4107561ab82d082eb0d5c162415d86ae07fa09ec3570ccd03561ab8618815f0d5c33640a3814638c400a40a389de1032036ce8d004a0a0200ac4ef01aa028c0578015129a18842f481b9027a0574305861b06fe187424388e502ea208c0368823197e076c0ea850f0d4e0cfa0bacb9d17562bb42ba8b8482bb17fc06a8144827b0354051813d02ba359c1bf8d8703d9057606a813d015e375c73e8f190ea20c3209ec0d5015e182c1bf813d197e144c01b83a319260c3415f815d013a117426f8448827b39f407e830c81ab388409e40a382ea02bc00a80a301aa0aa2051c015015e13bc0f380a30c1605d466582cd03ba102a0f3c175044a13bc0d68d6706fe09dc0f48daf1029028e051820a80db08940f38e7d041201b466c420b82ea02bc00a846d01ab0aac12a820b01aa020c2c840a382ea08942778559096233340518d3282eb098c30e817484c702bc692801482eb186c170826306fe0c440ee84ef0816332c0ba43118c42208c131837f015e17a40dc800717562bb45ce8575090e2e12170c5ff04c713bc4a6860b0c36000a070c581004e0602057c38109da0dfc277801504ca09ac30d82630c4202bc73e881f06720e8c18840af870213b41bf84ef002a186c1318621006e02bc059855b01c102be132845d0ea20c440574281808214f41cc4263870213bc09ec36308190056748839106fe188430d85ff0c02001c66082410486004c00a85110a260a04170836b0a5e066c6f78cab067604f41128263085a079a1d1c7511e310e466a484ec8703253406c436383ba0d8a1bec52d1d06323435b850918f50d5e00387dc842705a40dc8e2480ef06b41bd81e880db01dc036831a820f084c1b340cd819a041a1a6ce3102050d2e0038434868303dc2e68afa8347068c1be40a18172028208ec2e905d603da057c339015e047218dc22513090b3624a82cc860f121465b4303879a177c22342e385fa18d2102c26500360912052cda3014a106207dc00715dd034e055886081a303ec71880d100763302068ce31006e20840688205041232fc181850f01a61a9a090c2e30745034e07d83d901a633ac64982d3017204820afcbdf17422f8c6f78af6819b0c1c01b80fb01a603341ef83d908d6057c6754307806e2a3c181c0fb19820b2413642fb8b9a03da14fc2e71b9109ce0b78e2e849b2a8c0768be0847b010442285cb190a258a0f0c007179503ae07580f315a506ee2968e0e81f3095c7168816812314a42cc8025041e32446bc85eb0d6a1afc35b86530121022601683a90b3204440f083bb1c6e133c2f586b50d7608440dd81090e3a0c140b08dc9029e03e42e186a10d461a7c34981ff0e260c0c044854f04990686016820e818f17bc4614091868e23cc108810902c206841828599022208f401683a90d02031c1a085530a1a024413985370e21024601e8091001d031e2e18391029e044411e802d07521a84351869f0d261cdc0ff8713077a263c06385370af6153c14f8576811b06846de874d0c221d2c046803d03fd0ad625080ed01e62a92156c007146d018674286bf0c821ad463a853d00821b1c709864f1b6e18f403042a78a161452152c00717710a8e0148025005a286a139c3f30e7a263a128c52d02221664706420f87963a0a0f0c5290b6e33c41dd41df95de0a2c57041d7856a33020e9c16f00c9060e03a83dc815b0a8c27c80ac8303148c28d417f87da1d0a0bccc830d6a3a0a0b1c22510bd047604183f681ef001c57f40b781da3802040c209040a079a029c4c5095101460bf836f0791013e6be8511009e2ddc72e805303ba074c7398035108204741a6404f9982) (q (ReplayFast.packedGroup 6 0x1c5fa8bcd17a6160429d8163133e2a920b1c04f07f603da0a9c00717ed03d607a85df00dd054610280110a3105261cf8418813f027c024412589aa07e208ec1611711046e17a8aea81ff047422c40f59b5603fc1a740e597922bc45e68b25072e2e2205dc24d05bd02d601384d28147028c2de400589020012050cf65152501be03788cf0c5a01bc467856f014201bc467861f02a1028607a806f80de028400380bb117202d40a840bf863a35640fb81950e0502ee05d80a111aa01bc431837909f2085c0a9856108c2108411988c100ea0674053835d02fe232a05ac06f09f2028430988d510c603940a488ca814302d427c861d11a201bc4318217014212f41908d2d087a34bc1f088c10842046c3ce8e2d09ea13fc05f870c8237001c055831701bb1b3c41540a18c3a2344037886301ba1e740508d1a81bb13e430e88d100de218c10b8e2d017e1c34695818309f502fe3588d290c4222e205ac06f10c622cc1b080070c3a234427486211172179c05a86af0f3a1a9403a80bf01ae230421081f106c9035e274890e817f01bc43184f911960c840d181a7014e0f8420340b58c3a234421382c3000102861b9804880df02fc06b88d104ae1e7405a84231182028445c822309f20e74357806f0766210c38484f5119612fc27d40b581ae234412b879d014222e41118007002a23541ce836f0d5e02d43958649097e11d446583df1086058a06bc00709f225342308000814313e4050818908c202ea050c0a1017718ac46840a1817e062c45180a10f3a08841148197014e02ec059835b1182037406b8da3184a046c0d4812507de0ffc0f48edb055d065e0c588a301421e741148197097a12fc1d388cb035e32f425a419786be01220c5c561000e34343de88b30e5206b41bd870903161e7471681eb103212f410e84fc831715cc1c7858b014e12f41d3418984ae23442108d311181058e02d8c17118103d631488ce817f005446a406f800e0554112814709d6125440f819700b601e4037862b06260c6c0b188b9017e029c07a40e584ae1e741f18371016a336c21180e511820bdc1d988c68293233c12b879d0c3a23541b880b519b6108c46083ed106a106410483c709ea0524356415183122354431818b0d5205420c5c235031105464688393000222e46b686af0cc620641b88215046a1e7421288c103fa333c46388cb02a2130c0e782d88313234446a88b910c60dc446786131aba1e74716818911460ae466d80b5030711d427a8421030623020c4c8d110c622e446a88cf1aba1e74716861306e2001c66d80b509ea108442788c082a70de410b84c50ac20d2c30785f6819b0334081406b870a00541c140698a4e01aa02cc153084e016202fc87f088220a4191885c80b3016449a890d0632257202cc3150801011e02f80588033006400886f700d23af40234173973e37a45a740af815e14320afc0270a56374a048c2ed012102362cc802b07520bb43858111034232441a388f30d6a07040b58109011a05820a6c22b09ce07a20a1ccc11c620b2208cc5e50cca1b2201dc007000100a629d858113450006014800115ee2f04016811900762f8c5ed8bdf0a4e14cc7238ba100d6398c593403b80022bdc08c8bdb178200a45ef85cb03ca057c5c64001805204645ed8bdf1c9e2e8401d8d0504ce2c9c5e08e170e2a31d40a180010a2e0bf417f8c6b1719050e08c8bdb1c9e2e8401d8d0504ce2c9c5ef8bc11c2e1c6435e8e21195e2f8201dce4f1742050c5ef8be305ce00ea0a1c11917b62f7c5f185cb0d85046608c802980522f7a08cced91742046457b8bc117be050c5c6814d17c617340f2414d9742046457b81430a6600cc1228e6302e5050e08c815f15ed0466221818d17be23f4042826b164e2e840df803b85622e32014cbc11476009c1d489c307be0f6474282550d6a1afc35d81090ca61c7401d8af70052169c0a184bd02322e341cd81110b320bb4479816104a20684048816b0422023208cce850d7e190435a86e118ea0c4c01383a9058e17e408c8b2717b208e40e380410d8e044c6458de71ea2003c03180c3043206920a1c3df07b209545e08a3b1d0a1ad4370803b15ee00a435f864118ea0c4c0138bdd02860b1c2fc8119164e2f640e380410d8e322c6f38f5100c6030c25282190eb5050e5ee85a715ee2f045c682830b320bb401b81890341046631a85f905fa384c593402997c61144718802880770f7c221825507be00e42278bd903162f0451d8e850d761c7435a86e107b2149c2d38597091e120c249845317ba06242db803b1caa05346648925171a04647048e4b05d6127c5ea8bb10b12105c4a983a105ba08da01dcbc11476009c12a83df0072113c5ec85970a4e3a1435d871d0dfa062c2298bdd031236842db81b9002a00ec2668143171a081459381c70e9236da0a1c14305d62ec41fa8f2084ab2f0451d802717423a1435f86530c820aec57b816f00c60034380827305de2f8c5d880a31d3a095215dcba114762f0474286b718f21aec38e83df088600e42e6873f0312114c5ee42b197422f04293815f15ee01d40278a9b00560efc35b8c790cde2c9c154c2671d21057e0af88fc82e705cc59342978b9a0df20e3c5d71d0900a60e38bdd17c62a6c014831317821c2c29687e50d6a31d4206855d1a9239ac1358b27095e) (ReplayFast.packedGroup 6 0x42c07281691c5e0d0406f403d9bae08fc01b8e31005e0e2c05e81530c5a154420f4017997e144c6608dd7005e00dc75e804f047e38c405383530172001c070838b017a399404e8b77010e040c000862709aa18b400b811f17e628fc57d816f059a1ba200bc3b5026e160401e8def002e1eec318892f020e248a01ec0f715e228941a089af134225cc3fc8991131a265429b853901e20db200bc5811bde0b945e68a4313a62d7c16d83a91d1a009c0b7823b05be1ad435b86dd007e064c63c803d002e201c4288c970e8104de57e8def17ed040e149846681c302cc718802f006e08fc0278cc10172001c0f1826d1d7a076c62f8563003e040c313862d06f603840398000820700bc7188037198209b475e806b0206094c169894906a1040e259882281c303f415f40b9805e005404e8dd70ced00be7168075007626ec05c85e9005e040c0a1862101a2186c41140d1800e03445d38ba901c228d2017c0b90c4201d40818143006e32fc660826d00d6144412982591cba00ba068c007173902e603a810300ea02e40688c09071502be2af80ae826b16042694131826a003436e412f861e0922086c19b1bde14ba06bc00703b100fe01f810d001d033e31d856112e502b6008858e813f09940a84081802215b2029c1af060e17d41018cbc802707d418540119a920acc24a8d9f0c4618a411f801303e20042009c3fd026e0f62008c0d9047e15a412b80110c560e2c0a580ef1dda001c13f40118aca159c06c826d07b2150428f8249002208fc2038e210ad207b4315838500260fb42228db28027036411f85690c5638840f68385010239f42b382490026101c1ec826d056e014c6f082ab04ae02b406c8285049615a42b3855d06a60d0c1478d7d041a08dc067825b09e204c406b812f013e0bb40038b8481af001c5d2409f825e0a440e6875306b1014e20b83f107fa30a42b2856701b20a142a0851f00ae15a416b8141040e080c1848cbd00a6097c3158f451259014e06c85650ace095c14285410a3e015c16b83fd0282080c1038cbd0ad218ac238809f01ae0e1411680ef00a63bb460541418aca159c06c82850a82147c02b820b061a168416a82bd08b904de20385650ace095c06c82850a82147c02b85691dca13ac1e8848b083a2584315820901ae0e1c11680ef1dda0a1a097c7bf0f7212fc3db40df81be2bcc56f8c81078904ae17481ba822f045c167408985da0222092c31718d232c208fcbf505e62bea08cc2f305ce2baa06fcafb1b9a2bca04fcd8701bd016602c8d6080e71dac76f842700e6027a080c7df08760804131812f064a07fa04ec09d085503e60b786dc81b7088437d40d798ce0d42069c18f0936126400140778852101201ac653026d001606b88d300ee001406d8118800b0014466803500de040423e881708ee231409280d711a601dc0dc80f90f36088419688ad114e05dc1bb85af116210f446480d306cd04660928005119a00d4037810108fa205c1178477118a035c4698077098a03e43cd822102b604b445381191e7222c421e88c88203035c4698005119a01dc262803500de03e43cd83330e061c7c453837718ba178c464812b017d01de430803500de229c0928077064a0c6440b88ad028e079a03bc0d711a6229c1ba803500de16bc00288cd01f21e6c1108077102e11f408f84bf119204ac0a08ce1115a0404462412b800a03e40954077824a035c46988a706ea218401a806f01f21e6c00288cd0442051c0bd88c9097e183423a84eb02b201dc4568177116105ee01a806f01ae234c45385af10c203e43cd8005119a08840d784d91aea2314670812b87ae0ec2092c0d711a6229c01a806f0b5e001446688b7024a0c8c45488171c56231479288c8824b00d403788b7064e0014466847d02d2035c46980f90f36229c19d8da9069e120c46240db86ee229a01ac035007502fe26280be806b04ac00288cd01ae234c07c879b04420ec42498125119205ec43080d306f239b41b3865f0b4e1bcc2558d3f08660f8422d840901b600d4732818482f704ac6608f208257001c06b88d301f21e6c00288cd0442157409588c9097e05ec6b88627116d05ee4698375114d04ae2ae812b01ae13742b680d900f504ae0038005119a035c46980f90f36088443080d3098a21b46a9874d119222fc25388b081af229c31088b7002a21841b48005119a062435986af0c92198c07c801510c20014466879b01a6128c36d88c901ae22fa002c61f000a05ec462400591a604ac25e80050902232473f84c310c105ee09584bd0922205c316862500de22dc46980f90f3611ec6d488a6825705ec270862d116e03e43cd812b014e124440b81d1114d05ee2b78860825723f40e140f981f222dc11988fd019903e6003812b1a86253443088cd031603e446983710d9503e6466818b129a0e5471687470bce336c35586af0cb2198c30d83a5129a218426088c9031604ac1ca80f91c5a229c0da833b02f6072c0ff834f00b6029c2278d45096d04ae1ca8e2d097a001c27088cd031604ac0f783a4831703e423e81ef00dd0626191861b00dd05fe73b8a3e82c715c420840d9937603620a9c1631db218b40bf800717d60f3403a85df02a600ec3ef8ed90c5a177c01983d5078e2134041824082a7054c0c1c581000105fe0038bf482c701d41e9803b02a6)))) (q (q (ReplayFast.packedGroup 6 0x454045403b80ce025a00ec343003a01fc18782430fde01aa017c02f00da014c437803b015a243421284e109d2242c05f8910805f041c488805310de042c48580db098224240d980ad015600ec047861b009201b4062890d000e032c06e802f015e191206dc10b015a2434485803b011e01b421280c5024a0f8420580a7000e036a085c1070c3e2442083c05310de01b4056890d0076109406285710581014e086862512160054488806d020e209410c803b015a24342b88425023e24a4029890708f2042c27f411f821a18944858015122201b40838825043200ec056890d0ae210941a5410d809215bc03680ad121a00ec2128571002a2444083882512163b04085c7070e4a0cd201dc0ad121a01b401d8427121615bc056890d00da00ec213890b120a333c484886f0c3e132448841079ee6242c01d806d084e041a055c61f014e2434036890b0c36109c02480ab10de1bfc6908d09104a3acc48340dd80da102c1f0816308ea11f41ed84bb114902ae055806c819706e4485806d019612b448840cb878221bc065890b00da02ac06e8905078e241c085861b0091037606e84128217109c23b85c11b2e07ec0174107815a2432048c1030121014e2428052820700b409541018a5a0a9a030c02700c10226294808881bf008c67c4067828e158a017c42700ce1982008c011005e000a047c2b300f7123c001407580b20c9403a40098c9e14ec2c240039c42352403d80090bf6004406c82cd0bfe000a004c0070022375c4a2800100f600440be83f901b2040406f840f029214c4710856d00120eac2a6808f173a05e40b9408f8756040c0478c830d6a3a0c5e48def15e1023e6f483e7011e2a12081cbd71bde2bd2080c0d917562f3455281f30d7e19042988e211c7e03dc52182b503a501ee06c807b1c7e3a7207ec5510171034e58680d315f5038617d81fe81a71194000402f805e034a06fc02f083d01460178050819b00bc0a2404f805e013a065c02f043d000e0178002819300bc73240bd805e032205dc02f087502e6017842a816700bc5bb4099805e0262058c02f1d5102be0178d34813b00bc6434097805e02f203ac02f0ee501ce01787be80db00bc3d8405f805e1e4202cc7bb005f00bc0a18126805f00bc4a6805913763db403a834c80b301b402c81ef00760f94716825700be26ec630406d87ca052a02cc9bb005e016412b83e50076001c03a80d1019a2e6c1bc836f044e220a02cc03b000e115a02aca8f195604341b5404d815a001201fcd9917ed00f60178e31006e013c65f851300263b646608ebd017a39945bb8097007e01341c586f505be02ec30f803c809b02f473280c906620e841958f55027e059a01fc0971cca032401f8f5501761bd4198832b00a900fe1d0838b0dea139416f803d865e08da00fc02f197e004c76c8007007e330419585131bae013c7188353003e2fcc5fa8a3f17922bec026809103c62e5473282de803f004c660803f0656007c2f480070fc63b6465f85131bae38c41da802f009e00dc01e81b9017a399404e8389010e0b7c19e805900da07845788b25177e2de45c4853d075a0cda036c3a9030e1ad40848c8300da01cc2cc816115be2b8429e8dea80e728cc5c58b4d163e380405a84c91bbd01b657e8161172d016607b8bcd14862d7c59782db005a3a341d480410476344201ec013198200fc19583a10662001c3f18ed90626375c71883b5005e013c01b807300b201b411c853d01ee2f3452184891d1a17cc01e86b480e7078c05e80c91cca01547aa406d8fc632fc2898dd7009e016411c853d00da0ea40c385f30c9e1af42d785a90cd2157c57e83c3099e042c16f406d80da078201fc5e9000e004c3f18ed91bae38c41da802f009e0e2c77581b9009a016401f81e1179a01b62f68bc680b32cb459785ed165101365f98bf50bda2fb201fc239030e1af435a83a9062614f42f9864f007a16a4334855f15fa29040168280807b0ea407b8bf71486274c4d6857b015d007e00380130fc63b6465f85111bae38c41da802f009e00dc76d8b77025e1a5c0dc83c30b9e0a242f680f717ea2f340368b2e8027001c017804f002607fc6608cbf0a22375c11f80371c622ea45ce802d003e18b476d803d013a32bc35a8c8302e6103c3138001059a040201ecb9d175607fc0dc81e306f606ac2ba80fd1709007e0098b9d075200bc0278e311756375c5d48ba703fe0ed401b8353003e28d439380910d6a1aec35b8b850e3a1bf463c812f169e154c01e81b9002a078c4d681ab174a1cfc13c84cd0a8616043668deb0b56244201ecdd700262ea401b802f009e38c4035833d003e2e741a981ff175628d40488b85025e2d3c2a983b50e4e1adc63c86bb0e3a1ad46418675198209b4125802d07522e9c1c580bd013a17a4043817303021cfc13a85c90a8609a4065401f805e013c00981ff173a00b46eb8ba9174e33041338b21002f04d40004013997e144c660802f006e3af40278e31002e099c0098015017a39945bb81b3003e1bd416f81650161007e310801280332b7c57d81bf15d5004e0038e310966000400b80191982099c0178037009e08fc01e803f0166007c009882300b2055466e403f9bae005c01e81e31c6200bc02780191982099c11f803702a618b41bd841f081e3634026845d106606141e9812900e6) (q (ReplayFast.packedGroup 6 0x4bc5ca40678a92158433f4065800e136c0328a95054a2c8c015806880cb001c00d829504360d245524063942a0a54156405f800e03dc5128afb019e2bc2026c4751c8a0f7a025c2b30035011e274808f10aa13a40238475011e182c22f80b10819011e0258047011e001c00a84e9019202f403b800c8097012c2748015000e2a740648f2f1c62117a025c0a7008f023c08240038a62003400184070aae187c0404011800618b40918010801b375c00d804f008e003c00083d9009a012c5ce8a3915e200940b78e31179a173413d82f309c62f0c38c846b0ca218fc031800d026606e407e404b801e006c025804d006e000402f80d100ca2a3c5d540658bde007c5cd405f8a46013c71880591d0a1afc35b865318f215242e680e1000a05bc38086dc80b32894521802d0b9a0bcc1be404d809e28fc5e48ba715f614ac0b786dd001a38bc7188bf48097006c01b804f001e000422b817f01a616040b78bc90a561b740068e2f151e2fd2023c00f000209b402680471a0e013c00d845702fe034c2c0816f179236dc5954047801e09b40268001008e006c2c08bc90a56017a023c00f04da3522007c0471472016402380d90036148c0008581009a0994025804f164a38c465f8af11d2619cc5e685110e2a0a640848e5d16a609c4007811c8097036400d80010b0201341328b2500962a5a02ccbc9008f036400d8475000214ac0058a3f0e4e1ad4084803900be099402c804c8073000406c801b0a561c9c35d86fd0e3a1afc3298027139638c402787e317ea2bec59580911c0236dc5ca80f101ce05ac01c857d084e0194152803d003e06e40f184cd008d019617a81bd0bde083c09e85950b26035201cc04f15f62fd406c801b00ca0a9401c82f50201019601b801f025e14542a98b5a8017000406c801b062616040268265001638c40278045144e1b645124045804e02d40c08b2f003e17bc591400b8002160429580651d0a009c05a86bf0d6e060453a864318f203b42a48df104fa01140058f2b01bd019651384d71429017e51f8aa1016e2caa02cc09f01b20004601801b0b0231fc04a8d9901a60bf41828bf480af02b403a4051815a0142029c0ad0175012605686e8808b02b402c403f815a24ba01ccbf50bde0a9200bc29514c9003e29e8c750536384c1718bc2800b2f345fa80f7005a001430b803901b2027c00d8017165d001601f800f058e00141a98bcd17ea03dc01680451982004c76c82650626290c59782f91d56071c3448db6808b15740cd400f800a03dc16d82e5175603640cd80f705ca2eac76c8a4301b2006c0028b5f179a2fd429383a90fc62cbc29e8cff038e1ad41658dea800b03dc00e82db05ca04445d5826f179a2fd429380f7005a0ea406c8ed90036290c0028b2f0472010467f84d31d56380436e86b50af608640b88c75001e071c36380c10f5219ec1504005815a036400d8bf504ca060c002403f811e006a01cc45901fe046c16d4023809e01ec72c401b8036008c52082a90046290400d804f15462f2c0158e4f17522cb401c8be917e63aac22a812080732cb40118a410036013c5518bcb0056393c0338ba88047006c0118533007e091c01c8ba88047008c00d8121175231fc01fcb2d0036013c5518bf3179606dc0248e008073008c5f9801b0ba2048422a8be88047006c0278aa3004600e45f989cf179606dc74286b50d761adc33a871d18f200fc5d488b500fa37342a48b2d0a0e142429c853717a2015c0228bf700be2e5c4c08053010e2d742d8806501da19e40ee85e504e901961db82130151017e0228bf717e62f2c742803f17521aec38e81b7053d014e0228bf70036013c551802317962fcc01f8ba900fa142401c812f17760bc411840459b02006a01fcbcb0036013c551802300722fcc01f8bf708723aac596403f97e62f2c74286b718f2006c4b18c7f1659006e5f9805f036e006c5e583a9008a2bf4520802519fe1ad463a803f172e027c596823900823aac70986c7009236dc17e829901862a8c0b6805312920754007809316b900fe0db801b17962bf467f8a41007e2fdc35d871d139e01ac08182ed1baa2a8c00f8bba807f169c0db801b17962bf467f86bf0c821ad463a805f075201141898a41004a273c01f8b2d047201047558e130d8e0124422806305fa170c14c80c3154605ac0b680530baa2524007873b16ba024c0ae403f808a169c132803e80bf0114032826500be3304551405f808a006c520806504ca06dc5e5805f15f901ae081808c80bf37c41db805f001610da032c1b700362f2c5208e011659014e089811117ca18d45cb404595fa006c5208ba902de00945e580530d7e19040318065001a09cc5fb8e3101d5006e57e801b008a2fa45e5806b1db22ea2035c02d17e601a40428b2c8037020c00d8be9032212745d4806f00d6048200dc07901062f2c0b48afd1b8600b45f9875d0d6e31e423a8bf701ea172c4798e4712c62e5c00d8b2c80d7020c6e2406780d22fca022c8fd17962bf45f981b704d6099c5d48b2d07a600045e880450ce21af402940458a7a00b402283bf0d6a1adc3608c79078a3a4c536842506320c7c1aa405397962bf40168bf3036e0efa024c53d01c603a40768023008208e44e781b717960ea403e872709a61b7435a8c751c26093c0a78c770e461ca4349815d1e0e) (ReplayFast.packedGroup 5 0x28e2012c009006e001c00d852b19fe1afc01a816f147e2a3c02c4021800e077c5a98a2b16aa14ac02180f88033001c00d8017001a002401b831311fa020c0388047000e00041458019019a02945618839029a014200cc00703be2d4c5ad8b55005a00a200bc00d000e03ec5d782a5175a140c0cf400d80120f4c003800c8013001c00d802b0012005c010801907a6018c0b7802500662a8454a852305de000426d85810e4e060435f8379006900ce003801b00560f4c14a82a50a46001c00d806301de0edc26d4021800e006c004802104360eac26d8029000100860038a95054a14ec26d8503133d005e003801701f500660038a99052a2eba004c0190012008402a40198066002600c805b00110066297801d000e006c1898afb0042038402b80f70232012a004c02b000e006c034800915e206340324009800e00ac72284950012001c015801b092a01ac00c4069800e006c51281b1147e360400e8057148628cc2e682e70095015602b800700aa06c400e806c80ab04b402a80070546015c00d851d00d201bc1dd86bf0ca604e403a836b003a2e5203ac12d1bde1b74002870080df2a846f78aa480db28cc1c68a4280af001c0348bc901ae2f3400e85cd0a022e22010c0690056001c2998a8f08a2028c01080571472035c54b8af1178e2e240b782e5022204e4326810919061b842268bc307d2045c5df833d1995015e003801b0a56015c5328019144a05a407983b680af001c034802b08a2006c5478021195e1afc329852b0a66028c02b805582de015202bc139152228cc5c981c502610156003802b00661d3c51c8a150362007451982e502220e3452184510d0a28f2019c00707560c4c034801b0066391447e826700aa000400e80e500ae04641c682971729015e5fa8135165d0066003852f003a015c5128e45003203da02bc00700362bc41dd86b718f22bec00080d301e6015c271406b8056114c6a34069892600aa025c5290056001c02587310d7a0eec1df80271429012e29480071b92134420a85ed08962e4a015c3df009600ac033c08311f9012e0038a9d00960acc00d828d16ae0f7c0198ed91c8a04bc1a785df079a2fac2808b908097001c033804a80132a840428ed907a602840044067800e10ba032c55d0056001c72c8bc4803328940428ed9003207fa031c00700c501360b780488057013423a8007056607c401980851db20f340158a93173a2e9c7568b208057001c032802b179a035c5e48b25025e06fc5c4402b800e006c0158aa1154a29d433f85610be500ae003801b0a3a00ac1dd806717ea3aac59740678d6e31e435d871d000e006c14f806706d6))) (q (ReplayFast.packedGroup 4 0x6660801304ca3b6400380150002005e5788bcd14722f24592823d001e2f12000ccc10026099476c8cbf0a22001c6eb801b002a005c0008a2515f62b7c0ef804102be09dc73d4017800e290c5fa8b2f177a01040af8e7b05160a6472e8b5e800300b41d48cc10026099476c8cbf0a26001c6eb801b006e0034023800919221ad435b8c7518f2000406480b90166026404380170092006415282ad1646118c5a885d902da017411c81c71cf60a740ba4019800e040c1458c351699000664886b718f21ad41d48cc10026099476c8cbf0a42001c6eb801b001a011c0dc83470002005c02484cf021e00841458b5b1456006458b4021854a0ab4591801982da018200bc2f5054a2c8c5a8853d12c616ac6f5400199221ad463a8cc10026099476c8cbf0a22001c4a48e73053206b40a6800105ea0a9415686c7164500060ab80530001004e0038dd7003600dc00a800d008e00240ff8bab173a004c5d38b9b0c2e098406385ef013a15bc01f807312562b0c018802e802b023c718802b08a21032006c067092a00ac0eb81988013023c18980090026001c189800d060638c4004400d8032001c00d80170516003400480370042027404d81b9002a00945128af315e22bec013853b00fa2a3c1a04025801200dc189803b000e006c1778025009a) (q (ReplayFast.packedGroup 3 0xaa000c009000e0004015800300162e72001c0010056005400380051b3e00440014005800e0004015800500173b640074005800e006c0008015001226f40ff8bab1526097409d828d003a02245c24001802a001c6eb8cc10036004c76c8265000200f400f81b903c6005c71d86b50d7631d437e8005144a2bec56f805f15f2011479d86c7079e1332002c007002632fc00a80011bae006c00b8e3b0d6a31d400f803d0ade06e466082651db2148400680470016290c0028bf5165e01144d68f3b03921b1a005c0170002007c00980071db2002c01c8a3e80173b64003867f0015005e0038013002a33041328ed9002d) (ReplayFast.packedGroup 0 0x804f0046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21766 : (runProg 6 (evenMask 217) (s21766,get4 s21766 0) p21766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h82 h86 h88 h90 h100 h102 h104 h106 h116 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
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
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s21766 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4910,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),Z6627,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1960 102),(R Z7617 u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u128 Z3219 128)⟩,⟨⟨(R u100 Z186 100),Z5144,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R Z1074 u81 81) u86 86),Z6930,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,(R u106 Z2269 106),Z3553⟩,⟨⟨(R Z401 u104 104),(R Z5530 u90 90),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1364,(R Z7100 u104 104),Z1364,Z1364⟩,(R (R Z2502 u104 104) u111 111),Z3758⟩,⟨⟨Z593,Z5856,Z593,Z593⟩,⟨Z1542,(R Z7472 u104 104),Z1542,Z1542⟩,Z2871,Z4757⟩⟩,⟨⟨⟨Z35,Z4964,Z35,Z35⟩,⟨(R u15 Z767 15),Z6729,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2038,(R Z7671 u104 104),Z2038,Z2038⟩,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨(R u65 Z233 65),(R Z5219 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1153,(R (R Z6956 u88 88) u116 116),Z1153,Z1153⟩,Z2300,Z3593⟩,⟨⟨(R u65 Z446 65),(R Z5575 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R Z7308 u88 88),Z1406,Z1406⟩,Z2541,Z3826⟩,⟨⟨(R u15 Z621 15),(R Z6047 u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1644,(R (R Z7505 u88 88) u104 104),Z1644,Z1644⟩,(R u113 Z2947 113),(R Z4799 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5010,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R Z6804 u88 88),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R u106 Z2115 106),(R Z7761 u98 98),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3359⟩,⟨⟨(R u15 Z302 15),(R Z5290 u20 20),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u22 Z1198 22),(R Z6989 u116 116),(R u22 Z1198 22),(R u22 Z1198 22)⟩,Z2352,Z3642⟩,⟨⟨(R u106 Z489 106),Z5648,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1471,(R Z7360 u98 98),Z1471,Z1471⟩,(R u113 Z2636 113),Z3868⟩,⟨⟨Z682,(R Z6367 u88 88),Z682,Z682⟩,⟨Z1765,(R (R (R Z7524 u88 88) u98 98) u104 104),Z1765,Z1765⟩,(R u63 Z3024 63),Z4827⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5070 u20 20),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z967 u81 81),Z6885,(R Z967 u81 81),(R Z967 u81 81)⟩,Z2189,Z3452⟩,⟨⟨Z353,Z5456,Z353,Z353⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z7068 u88 88),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u106 (R u102 Z2385 102) 106),Z3697⟩,⟨⟨(R u79 Z555 79),Z5823,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1508 22),Z7423,(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u22 Z2768 22),Z4676⟩,⟨⟨Z716,(R Z6507 u104 104),Z716,Z716⟩,⟨Z1871,(R (R Z7550 u88 88) u104 104),Z1871,Z1871⟩,(R u63 Z3125 63),Z4882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4919,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z748 79),Z6675,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z7638,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,Z3223⟩,⟨⟨(R u1 Z195 1),Z5167,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1084 22),Z6935,(R u22 Z1084 22),(R u22 Z1084 22)⟩,(R u100 Z2273 100),Z3564⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5537 u90 90),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1381,(R Z7121 u104 104),Z1381,Z1381⟩,(R u49 Z2515 49),Z3762⟩,⟨⟨Z604,Z5860,Z604,Z604⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z7491 u88 88) u98 98),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R Z2881 u64 64),Z4765⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4976 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z787 79),Z6768,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z7681,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R u22 Z259 22),(R (R Z5233 u20 20) u90 90),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z6971,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,Z2317,Z3615⟩,⟨⟨(R u65 Z452 65),(R Z5582 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1418 u20 20),(R Z7316 u88 88),(R Z1418 u20 20),(R Z1418 u20 20)⟩,(R u49 Z2546 49),Z3831⟩,⟨⟨(R u79 Z645 79),(R Z6091 u116 116),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7510 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2966,Z4811⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5033,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z6827,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2135,(R (R Z7824 u104 104) u116 116),Z2135,Z2135⟩,Z3397⟩,⟨⟨(R u15 Z318 15),(R Z5304 u20 20),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1236,(R (R Z6998 u98 98) u116 116),Z1236,Z1236⟩,(R (R Z2370 u38 38) u42 42),Z3661⟩,⟨⟨(R u106 Z500 106),Z5693,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1494 u95 95),(R Z7395 u116 116),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R (R Z2672 u20 20) u36 36),Z3877⟩,⟨⟨Z691,(R Z6387 u88 88),Z691,Z691⟩,⟨(R u100 Z1797 100),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z3073,Z4837⟩⟩,⟨⟨⟨Z173,Z5098,Z173,Z173⟩,⟨Z1004,Z6890,Z1004,Z1004⟩,Z2214,Z3463⟩,⟨⟨Z364,Z5463,Z364,Z364⟩,⟨Z1294,Z7081,Z1294,Z1294⟩,(R u106 (R u102 Z2391 102) 106),Z3721⟩,⟨⟨Z565,Z5827,Z565,Z565⟩,⟨Z1512,Z7429,Z1512,Z1512⟩,(R u102 Z2793 102),(R Z4737 u90 90)⟩,⟨⟨Z720,(R Z6551 u98 98),Z720,Z720⟩,⟨(R Z1896 u38 38),(R Z7559 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3177,Z4893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4926 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),Z6715,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2001,(R (R Z7645 u98 98) u104 104),Z2001,Z2001⟩,(R u63 Z3239 63)⟩,⟨⟨(R u1 Z206 1),Z5183,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 Z1091 22),(R Z6946 u88 88),(R u22 Z1091 22),(R u22 Z1091 22)⟩,(R u106 Z2281 106),Z3574⟩,⟨⟨(R u1 Z414 1),(R Z5541 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z7157 u104 104),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,(R u113 Z2526 113),Z3773⟩,⟨⟨Z611,Z5869,Z611,Z611⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7496 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2912,(R (R Z4770 u20 20) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4987,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z791 79),Z6791,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z7695 u98 98),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,Z3317⟩,⟨⟨(R u102 Z277 102),(R Z5255 u20 20),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u22 Z1184 22),Z6976,(R u22 Z1184 22),(R u22 Z1184 22)⟩,Z2339,Z3619⟩,⟨⟨Z476,(R Z5586 u90 90),Z476,Z476⟩,⟨Z1437,Z7332,Z1437,Z1437⟩,(R u113 (R u82 Z2574 82) 113),Z3848⟩,⟨⟨(R u79 Z656 79),(R Z6131 u98 98),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7515 u88 88) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2986 u42 42),(R Z4815 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5048,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z941 u20 20),(R Z6836 u116 116),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 Z2174 106),(R Z7832 u104 104),(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3418⟩,⟨⟨(R u79 Z334 79),(R Z5310 u20 20),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1261,(R (R Z7019 u104 104) u116 116),Z1261,Z1261⟩,(R u102 Z2376 102),Z3682⟩,⟨⟨(R u15 Z519 15),Z5729,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z7400 u88 88),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u49 Z2706 49),Z3881⟩,⟨⟨Z697,(R Z6395 u88 88),Z697,Z697⟩,⟨Z1817,(R Z7537 u88 88),Z1817,Z1817⟩,Z3091,Z4855⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z5111 u90 90),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u22 Z1025 22),Z6900,(R u22 Z1025 22),(R u22 Z1025 22)⟩,(R (R Z2240 u111 111) u123 123),Z3505⟩,⟨⟨Z371,Z5504,Z371,Z371⟩,⟨Z1301,(R (R Z7085 u88 88) u98 98),Z1301,Z1301⟩,(R u63 (R u15 Z2411 15) 63),Z3727⟩,⟨⟨Z580,Z5831,Z580,Z580⟩,⟨Z1516,(R Z7434 u98 98),Z1516,Z1516⟩,(R u63 Z2814 63),Z4747⟩,⟨⟨(R u15 Z727 15),(R Z6567 u98 98),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1901 102),(R Z7563 u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z3196,Z4897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4935 u20 20),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z763 15),Z6720,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),Z7658,(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,(R (R u63 Z3247 63) u64 64)⟩,⟨⟨(R u65 Z225 65),Z5189,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1129,(R Z6950 u88 88),Z1129,Z1129⟩,(R u100 Z2285 100),Z3581⟩,⟨⟨(R u65 Z434 65),(R Z5564 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1398,Z7296,Z1398,Z1398⟩,(R u113 Z2531 113),Z3799⟩,⟨⟨Z615,(R Z5991 u98 98),Z615,Z615⟩,⟨(R Z1628 u64 64),(R Z7500 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u49 Z2921 49),(R Z4780 u20 20)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5000,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z6796 u88 88) u98 98),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2108 u42 42),(R Z7717 u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3328⟩,⟨⟨(R u102 Z288 102),(R Z5266 u20 20),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1191,Z6981,Z1191,Z1191⟩,(R (R Z2345 u111 111) u125 125),Z3635⟩,⟨⟨(R Z483 u42 42),Z5638,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1443 u90 90),(R Z7343 u98 98),(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u49 Z2596 49),Z3861⟩,⟨⟨Z671,(R Z6311 u98 98),Z671,Z671⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z7519 u88 88) u116 116),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R Z2991 u42 42),(R Z4822 u90 90)⟩⟩,⟨⟨⟨Z139,Z5052,Z139,Z139⟩,⟨Z951,(R Z6867 u104 104),Z951,Z951⟩,⟨(R u106 (R Z2184 u98 98) 106),(R Z7852 u116 116),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,Z3434⟩,⟨⟨(R u79 Z343 79),(R Z5428 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1280,(R Z7034 u116 116),Z1280,Z1280⟩,(R u106 Z2381 106),Z3690⟩,⟨⟨(R u79 Z544 79),Z5748,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1504,(R Z7407 u88 88),Z1504,Z1504⟩,(R u113 Z2733 113),Z3886⟩,⟨⟨Z709,Z6449,Z709,Z709⟩,⟨(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R (R Z7546 u88 88) u104 104),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116)⟩,(R u128 Z3109 128),Z4877⟩⟩,⟨⟨⟨(R u100 Z182 100),Z5123,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1064,Z6921,Z1064,Z1064⟩,Z2249,Z3536⟩,⟨⟨Z378,(R Z5517 u90 90),Z378,Z378⟩,⟨(R Z1310 u18 18),(R Z7091 u88 88),(R Z1310 u18 18),(R Z1310 u18 18)⟩,Z2454,Z3742⟩,⟨⟨Z588,Z5836,Z588,Z588⟩,⟨(R u22 Z1520 22),(R Z7445 u98 98),(R u22 Z1520 22),(R u22 Z1520 22)⟩,Z2859,(R Z4751 u20 20)⟩,⟨⟨(R u15 Z734 15),Z6607,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1912,(R Z7571 u104 104),Z1912,Z1912⟩,(R Z3203 u64 64),Z4901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4916,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z743 79),(R Z6663 u116 116),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1970 102),(R Z7630 u116 116),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z3220⟩,⟨⟨(R u100 Z187 100),Z5145,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u22 Z1078 22),Z6931,(R u22 Z1078 22),(R u22 Z1078 22)⟩,(R u106 (R u100 Z2270 100) 106),Z3560⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5531 u90 90),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1366,(R Z7111 u104 104),Z1366,Z1366⟩,(R u49 Z2509 49),Z3759⟩,⟨⟨Z595,Z5857,Z595,Z595⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z7486 u116 116),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,Z2872,Z4760⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4966 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z768 15),Z6730,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2039,(R Z7672 u104 104),Z2039,Z2039⟩,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R u65 Z237 65),(R Z5220 u20 20),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1154,(R Z6957 u88 88),Z1154,Z1154⟩,Z2301,Z3595⟩,⟨⟨(R u65 Z447 65),(R Z5578 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,(R Z7309 u88 88),Z1407,Z1407⟩,(R u49 Z2542 49),Z3828⟩,⟨⟨(R u15 Z622 15),(R Z6063 u98 98),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u128 Z1645 128),(R Z7507 u88 88),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u113 Z2958 113),Z4802⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5030,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R Z6805 u88 88),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R u106 Z2116 106),(R (R Z7766 u98 98) u116 116),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3380⟩,⟨⟨(R u15 Z308 15),(R Z5299 u20 20),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1202,Z6990,Z1202,Z1202⟩,Z2358,Z3644⟩,⟨⟨(R u106 Z492 106),Z5650,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1478,(R (R Z7380 u104 104) u116 116),Z1478,Z1478⟩,Z2652,Z3873⟩,⟨⟨Z688,(R (R Z6373 u88 88) u104 104),Z688,Z688⟩,⟨(R Z1786 u36 36),(R (R Z7525 u88 88) u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u63 Z3025 63),Z4834⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z5071 u20 20),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z969 u81 81),Z6886,(R Z969 u81 81),(R Z969 u81 81)⟩,Z2193,Z3456⟩,⟨⟨Z354,Z5460,Z354,Z354⟩,⟨Z1289,Z7070,Z1289,Z1289⟩,(R u106 Z2387 106),Z3703⟩,⟨⟨(R u79 Z556 79),Z5824,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u22 Z1509 22),(R Z7424 u98 98),(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R Z2774 u38 38),Z4733⟩,⟨⟨Z717,(R Z6535 u98 98),Z717,Z717⟩,⟨(R Z1892 u38 38),(R (R Z7551 u88 88) u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u63 Z3127 63),Z4889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4920,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),Z6683,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z7639,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,(R Z3228 u125 125)⟩,⟨⟨(R u1 Z199 1),Z5168,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u22 Z1085 22),(R Z6936 u98 98),(R u22 Z1085 22),(R u22 Z1085 22)⟩,(R u100 Z2276 100),Z3566⟩,⟨⟨Z406,(R Z5538 u90 90),Z406,Z406⟩,⟨(R Z1388 u95 95),(R Z7135 u98 98),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u49 Z2518 49),Z3763⟩,⟨⟨Z605,Z5864,Z605,Z605⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z7493 u88 88),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,(R Z2883 u64 64),Z4766⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4977 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z788 79),(R Z6779 u88 88),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z7685 u116 116),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R u22 Z261 22),(R Z5236 u20 20),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z6972 u98 98),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,Z2318,Z3616⟩,⟨⟨Z455,(R Z5583 u90 90),Z455,Z455⟩,⟨Z1425,(R (R Z7317 u88 88) u116 116),Z1425,Z1425⟩,(R u49 Z2547 49),Z3832⟩,⟨⟨(R u79 Z646 79),Z6095,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7511 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2969,Z4812⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5042,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z917,(R Z6829 u98 98),Z917,Z917⟩,⟨(R u106 Z2163 106),(R Z7825 u104 104),(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z3399⟩,⟨⟨(R u15 Z320 15),(R Z5305 u20 20),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1239,(R Z6999 u98 98),Z1239,Z1239⟩,(R (R Z2373 u38 38) u42 42),Z3663⟩,⟨⟨(R u106 Z503 106),Z5726,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1495 u95 95) u125 125),Z7397,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R (R Z2673 u20 20) u36 36),Z3878⟩,⟨⟨Z692,(R (R Z6389 u88 88) u116 116),Z692,Z692⟩,⟨(R u100 Z1798 100),(R (R Z7529 u88 88) u98 98),(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z3085,Z4851⟩⟩,⟨⟨⟨(R u100 Z174 100),Z5099,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u82 Z1010 82),(R Z6894 u104 104),(R u82 Z1010 82),(R u82 Z1010 82)⟩,Z2217,Z3465⟩,⟨⟨Z365,Z5485,Z365,Z365⟩,⟨Z1295,(R Z7082 u88 88),Z1295,Z1295⟩,(R u106 (R u102 Z2392 102) 106),Z3722⟩,⟨⟨Z567,Z5828,Z567,Z567⟩,⟨Z1513,(R Z7431 u116 116),Z1513,Z1513⟩,(R u102 Z2796 102),Z4738⟩,⟨⟨Z721,(R Z6555 u98 98),Z721,Z721⟩,⟨Z1897,(R Z7560 u88 88),Z1897,Z1897⟩,Z3182,Z4894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4931 u20 20),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),Z6716,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2002,(R Z7647 u98 98),Z2002,Z2002⟩,(R u63 Z3241 63)⟩,⟨⟨(R u1 Z211 1),Z5184,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u22 Z1092 22),(R Z6947 u88 88),(R u22 Z1092 22),(R u22 Z1092 22)⟩,(R u106 (R u100 Z2282 100) 106),Z3575⟩,⟨⟨(R u1 Z415 1),(R Z5560 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,(R Z7170 u116 116),Z1394,Z1394⟩,(R u113 Z2527 113),Z3774⟩,⟨⟨Z612,Z5870,Z612,Z612⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7497 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2914 49),(R Z4771 u20 20)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4988,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z792 79),(R Z6793 u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2083,(R Z7714 u104 104),Z2083,Z2083⟩,Z3318⟩,⟨⟨(R u102 Z282 102),(R Z5256 u20 20),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u22 Z1185 22),Z6977,(R u22 Z1185 22),(R u22 Z1185 22)⟩,(R (R Z2342 u111 111) u125 125),Z3620⟩,⟨⟨Z480,Z5604,Z480,Z480⟩,⟨Z1438,Z7338,Z1438,Z1438⟩,(R u113 (R u82 Z2576 82) 113),Z3854⟩,⟨⟨(R u79 Z657 79),Z6163,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7516 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2988 u42 42),(R Z4818 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5049,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z948,Z6837,Z948,Z948⟩,⟨(R u106 Z2175 106),(R Z7846 u116 116),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3420⟩,⟨⟨(R u79 Z335 79),(R Z5311 u20 20),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1273,(R Z7020 u104 104),Z1273,Z1273⟩,Z2378,Z3684⟩,⟨⟨(R u15 Z531 15),Z5738,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,(R (R Z7401 u88 88) u98 98),Z1500,Z1500⟩,(R u49 Z2707 49),Z3882⟩,⟨⟨Z702,(R Z6397 u88 88),Z702,Z702⟩,⟨(R u100 Z1853 100),(R Z7538 u88 88),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R Z3093 u64 64),Z4856⟩⟩,⟨⟨⟨Z179,(R Z5112 u90 90),Z179,Z179⟩,⟨(R u22 Z1026 22),Z6917,(R u22 Z1026 22),(R u22 Z1026 22)⟩,(R (R Z2241 u111 111) u123 123),Z3506⟩,⟨⟨Z372,Z5506,Z372,Z372⟩,⟨Z1304,(R Z7086 u88 88),Z1304,Z1304⟩,(R u63 (R u15 Z2417 15) 63),Z3733⟩,⟨⟨Z581,Z5833,Z581,Z581⟩,⟨(R u22 Z1517 22),(R Z7437 u104 104),(R u22 Z1517 22),(R u22 Z1517 22)⟩,(R u63 Z2815 63),Z4748⟩,⟨⟨(R u15 Z730 15),Z6571,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1905 102),(R (R Z7564 u88 88) u116 116),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R Z3199 u64 64),Z4898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4952 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z764 15),(R Z6721 u98 98),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2025 u104 104) u111 111),Z7665,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R u65 Z226 65),Z5190,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1130,(R (R Z6952 u88 88) u104 104),Z1130,Z1130⟩,(R u100 Z2286 100),Z3586⟩,⟨⟨(R u65 Z437 65),(R Z5572 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1400,Z7302,Z1400,Z1400⟩,(R u113 Z2534 113),Z3813⟩,⟨⟨Z616,Z5999,Z616,Z616⟩,⟨(R Z1629 u64 64),(R Z7501 u88 88),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u49 Z2929 49),(R Z4781 u20 20)⟩⟩,⟨⟨⟨Z88,Z5006,Z88,Z88⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z6799 u88 88) u104 104),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2109,(R Z7730 u116 116),Z2109,Z2109⟩,Z3351⟩,⟨⟨(R u102 Z291 102),(R Z5267 u20 20),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1192,(R Z6982 u98 98),Z1192,Z1192⟩,(R (R Z2347 u111 111) u125 125),Z3637⟩,⟨⟨(R Z484 u42 42),Z5640,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1446 u90 90),(R Z7346 u104 104),(R Z1446 u90 90),(R Z1446 u90 90)⟩,(R u49 Z2597 49),Z3863⟩,⟨⟨Z676,Z6335,Z676,Z676⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7520 u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u106 Z2994 106),(R Z4823 u90 90)⟩⟩,⟨⟨⟨Z141,Z5053,Z141,Z141⟩,⟨Z952,(R Z6868 u104 104),Z952,Z952⟩,(R u106 (R Z2186 u98 98) 106),Z3436⟩,⟨⟨(R u79 Z344 79),(R Z5429 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z7035 u116 116),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u102 Z2382 102),Z3691⟩,⟨⟨(R u79 Z545 79),Z5749,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u22 Z1505 22),(R (R Z7408 u88 88) u116 116),(R u22 Z1505 22),(R u22 Z1505 22)⟩,(R u113 Z2745 113),Z4116⟩,⟨⟨Z711,Z6451,Z711,Z711⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R Z7547 u88 88) u104 104),(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R u100 (R Z1868 u98 98) 100) u116 116)⟩,(R u128 Z3110 128),Z4878⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5124,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6923,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,Z2252,Z3539⟩,⟨⟨Z380,(R Z5518 u90 90),Z380,Z380⟩,⟨(R Z1314 u18 18),(R (R Z7092 u88 88) u116 116),(R Z1314 u18 18),(R Z1314 u18 18)⟩,(R Z2477 u64 64),Z3745⟩,⟨⟨Z589,Z5853,Z589,Z589⟩,⟨Z1529,(R Z7451 u98 98),Z1529,Z1529⟩,Z2860,Z4753⟩,⟨⟨(R u15 Z735 15),Z6611,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1923,Z7574,Z1923,Z1923⟩,(R u128 Z3214 128),Z4902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4917,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),Z6667,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R Z7633 u98 98),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,Z3221⟩,⟨⟨Z188,Z5147,Z188,Z188⟩,⟨(R u22 Z1079 22),(R Z6932 u88 88),(R u22 Z1079 22),(R u22 Z1079 22)⟩,(R u106 Z2271 106),Z3561⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5534 u90 90),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1369,Z7113,Z1369,Z1369⟩,(R u49 Z2511 49),Z3760⟩,⟨⟨Z601,Z5858,Z601,Z601⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z7489 u88 88),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,Z2875,Z4763⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4968 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z785 79),(R Z6734 u88 88),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2040,(R Z7679 u116 116),Z2040,Z2040⟩,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R u65 Z239 65),(R (R Z5224 u20 20) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,(R Z6958 u88 88),Z1167,Z1167⟩,Z2302,Z3613⟩,⟨⟨(R u65 Z449 65),(R Z5579 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1410,(R (R Z7310 u88 88) u98 98),Z1410,Z1410⟩,(R u49 Z2543 49),Z3829⟩,⟨⟨(R u15 Z633 15),Z6067,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u128 Z1648 128),(R Z7508 u88 88),(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R (R Z2961 u123 123) u125 125),Z4809⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5031,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),Z6818,(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨Z2121,(R (R Z7767 u98 98) u116 116),Z2121,Z2121⟩,Z3392⟩,⟨⟨(R u15 Z309 15),(R Z5300 u20 20),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1207 u20 20),Z6991,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2364,Z3645⟩,⟨⟨Z496,Z5660,Z496,Z496⟩,⟨Z1479,(R Z7381 u104 104),Z1479,Z1479⟩,(R (R Z2670 u20 20) u36 36),Z3874⟩,⟨⟨Z689,(R (R Z6375 u88 88) u104 104),Z689,Z689⟩,⟨(R Z1788 u36 36),(R (R Z7526 u88 88) u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u63 Z3037 63),Z4835⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z5088 u90 90),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u82 Z998 82),(R Z6887 u88 88),(R u82 Z998 82),(R u82 Z998 82)⟩,Z2211,Z3458⟩,⟨⟨Z357,Z5461,Z357,Z357⟩,⟨Z1291,Z7071,Z1291,Z1291⟩,(R u102 Z2388 102),Z3716⟩,⟨⟨(R u79 Z557 79),Z5825,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1510,Z7425,Z1510,Z1510⟩,(R u102 Z2782 102),(R Z4734 u20 20)⟩,⟨⟨Z718,(R Z6539 u98 98),Z718,Z718⟩,⟨(R Z1893 u38 38),(R Z7555 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z3128 63),Z4891⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4923 u20 20) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z6703 u116 116),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),(R Z7640 u116 116),(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u1 Z200 1),Z5169,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1086 22),(R Z6943 u116 116),(R u22 Z1086 22),(R u22 Z1086 22)⟩,(R u100 Z2277 100),Z3569⟩,⟨⟨(R u1 Z408 1),(R Z5539 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z7155 u104 104) u116 116),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,(R u49 Z2524 49),Z3764⟩,⟨⟨Z606,Z5866,Z606,Z606⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7494 u88 88) u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2885 u64 64),Z4767⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4978 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z789 79),Z6781,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z7687,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R Z269 u38 38),(R Z5244 u20 20),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z6973,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,Z2319,Z3617⟩,⟨⟨Z459,(R Z5584 u90 90),Z459,Z459⟩,⟨Z1426,(R Z7318 u88 88),Z1426,Z1426⟩,(R u49 Z2549 49),Z3842⟩,⟨⟨(R u79 Z647 79),Z6099,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7512 u88 88) u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2976,(R Z4813 u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5044,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z937,(R Z6832 u104 104),Z937,Z937⟩,⟨(R u106 Z2165 106),(R (R Z7830 u104 104) u116 116),(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3412⟩,⟨⟨(R u79 Z328 79),(R Z5307 u20 20),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1259,(R Z7000 u98 98),Z1259,Z1259⟩,(R (R Z2374 u38 38) u42 42),Z3666⟩,⟨⟨(R Z506 u90 90),Z5727,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z7398 u88 88),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2700,Z3879⟩,⟨⟨Z694,(R (R Z6391 u88 88) u116 116),Z694,Z694⟩,⟨(R u100 Z1799 100),(R (R Z7530 u88 88) u98 98),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z3086,Z4853⟩⟩,⟨⟨⟨Z175,(R Z5103 u90 90),Z175,Z175⟩,⟨(R (R Z1021 u88 88) u116 116),Z6896,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,Z2224,Z3467⟩,⟨⟨Z366,Z5497,Z366,Z366⟩,⟨Z1298,(R Z7083 u88 88),Z1298,Z1298⟩,(R u106 Z2393 106),Z3725⟩,⟨⟨Z576,Z5829,Z576,Z576⟩,⟨(R u22 Z1514 22),Z7432,(R u22 Z1514 22),(R u22 Z1514 22)⟩,(R Z2801 u86 86),Z4740⟩,⟨⟨Z722,(R (R Z6559 u98 98) u116 116),Z722,Z722⟩,⟨(R u102 Z1899 102),(R (R Z7561 u88 88) u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3194,Z4895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4933 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z761 15),(R Z6717 u88 88),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2003,(R Z7650 u98 98),Z2003,Z2003⟩,(R u63 Z3242 63)⟩,⟨⟨(R u1 Z213 1),Z5187,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1096 22),(R Z6948 u88 88),(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u106 (R u100 Z2283 100) 106),Z3577⟩,⟨⟨(R u1 Z423 1),(R Z5562 u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1395,Z7172,Z1395,Z1395⟩,(R u113 Z2528 113),Z3793⟩,⟨⟨Z613,Z5872,Z613,Z613⟩,⟨Z1606,(R (R Z7498 u88 88) u116 116),Z1606,Z1606⟩,(R u49 Z2917 49),(R Z4773 u20 20)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4989,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z793 79),(R Z6794 u88 88),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2104 u42 42),(R (R Z7715 u104 104) u116 116),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3320⟩,⟨⟨Z284,(R Z5264 u20 20),Z284,Z284⟩,⟨(R u22 Z1186 22),(R Z6979 u116 116),(R u22 Z1186 22),(R u22 Z1186 22)⟩,(R Z2343 u111 111),Z3632⟩,⟨⟨(R Z481 u42 42),Z5605,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1440,Z7341,Z1440,Z1440⟩,Z2594,Z3858⟩,⟨⟨(R u79 Z659 79),Z6167,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7517 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2989 u42 42),(R Z4820 u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5050,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z949,(R Z6865 u104 104),Z949,Z949⟩,⟨(R u106 Z2178 106),Z7848,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3432⟩,⟨⟨(R u79 Z340 79),(R Z5312 u20 20),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1274,(R Z7021 u104 104),Z1274,Z1274⟩,(R u106 (R u102 Z2379 102) 106),Z3686⟩,⟨⟨(R u79 Z539 79),Z5744,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1501,(R Z7402 u88 88),Z1501,Z1501⟩,(R u49 Z2719 49),Z3883⟩,⟨⟨Z705,(R Z6399 u88 88),Z705,Z705⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R (R Z7539 u88 88) u104 104),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116)⟩,(R Z3094 u64 64),Z4857⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z5113 u90 90),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1049,(R Z6918 u88 88),Z1049,Z1049⟩,Z2242,Z3517⟩,⟨⟨Z374,Z5507,Z374,Z374⟩,⟨Z1307,(R Z7087 u88 88),Z1307,Z1307⟩,(R u63 (R u15 Z2420 15) 63),Z3735⟩,⟨⟨Z585,Z5834,Z585,Z585⟩,⟨(R u22 Z1518 22),(R Z7441 u116 116),(R u22 Z1518 22),(R u22 Z1518 22)⟩,(R u63 Z2826 63),Z4749⟩,⟨⟨(R u15 Z731 15),Z6595,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1906 102),(R (R Z7565 u88 88) u116 116),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R Z3200 u64 64),Z4899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4955,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z765 15),(R Z6724 u104 104),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),(R Z7668 u104 104),(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R u65 Z227 65),Z5191,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1141,(R Z6954 u88 88),Z1141,Z1141⟩,(R u100 Z2288 100),Z3589⟩,⟨⟨(R u65 Z440 65),(R Z5573 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,Z7305,Z1401,Z1401⟩,(R u113 Z2537 113),Z3820⟩,⟨⟨Z617,(R Z6019 u116 116),Z617,Z617⟩,⟨(R Z1630 u64 64),(R (R Z7502 u88 88) u98 98),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u49 Z2932 49),(R Z4782 u20 20)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5008,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z6802 u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2110 106),Z7732,(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3352⟩,⟨⟨(R Z294 u86 86),(R Z5288 u20 20),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u22 Z1196 22),(R Z6985 u104 104),(R u22 Z1196 22),(R u22 Z1196 22)⟩,Z2348,Z3639⟩,⟨⟨(R Z485 u42 42),Z5644,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1447,(R Z7350 u116 116),Z1447,Z1447⟩,(R u49 Z2598 49),Z3864⟩,⟨⟨Z677,(R Z6353 u88 88),Z677,Z677⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z7521 u88 88),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R Z3013 u90 90),(R Z4824 u90 90)⟩⟩,⟨⟨⟨Z146,Z5054,Z146,Z146⟩,⟨Z960,(R Z6881 u116 116),Z960,Z960⟩,(R u106 (R Z2187 u98 98) 106),Z3437⟩,⟨⟨(R u79 Z346 79),(R Z5430 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z7036,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u102 Z2383 102),Z3692⟩,⟨⟨(R u79 Z550 79),Z5750,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1506,(R Z7409 u88 88),Z1506,Z1506⟩,Z2753,(R Z4416 u90 90)⟩,⟨⟨Z714,Z6485,Z714,Z714⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R Z7548 u88 88) u104 104),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,(R u128 Z3116 128),Z4880⟩⟩,⟨⟨⟨Z184,Z5127,Z184,Z184⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z6925 u104 104),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,Z2261,Z3543⟩,⟨⟨Z390,(R Z5519 u90 90),Z390,Z390⟩,⟨Z1341,(R Z7093 u88 88),Z1341,Z1341⟩,(R Z2478 u64 64),Z3746⟩,⟨⟨Z590,Z5854,Z590,Z590⟩,⟨Z1530,(R Z7452 u98 98),Z1530,Z1530⟩,Z2862,(R Z4754 u90 90)⟩,⟨⟨(R u15 Z737 15),Z6615,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1958 102),Z7576,(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u128 Z3216 128),Z4903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4918,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z747 79),Z6671,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R Z7636 u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,Z3222⟩,⟨⟨Z194,Z5166,Z194,Z194⟩,⟨(R u22 Z1080 22),Z6934,(R u22 Z1080 22),(R u22 Z1080 22)⟩,(R u106 Z2272 106),Z3563⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z5536 u90 90),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1370,Z7116,Z1370,Z1370⟩,(R u49 Z2514 49),Z3761⟩,⟨⟨Z602,Z5859,Z602,Z602⟩,⟨(R Z1550 u86 86),(R Z7490 u88 88),(R Z1550 u86 86),(R Z1550 u86 86)⟩,Z2878,Z4764⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4975 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z786 79),(R Z6765 u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2050,Z7680,Z2050,Z2050⟩,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z247,(R (R Z5232 u20 20) u90 90),Z247,Z247⟩,⟨(R (R Z1176 u88 88) u95 95),Z6959,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,Z2316,Z3614⟩,⟨⟨(R u65 Z450 65),(R Z5581 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1413,(R (R Z7313 u88 88) u104 104),Z1413,Z1413⟩,(R u49 Z2544 49),Z3830⟩,⟨⟨(R u15 Z634 15),Z6083,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1653 u88 88) u95 95),(R (R Z7509 u88 88) u116 116),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,Z2965,Z4810⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5032,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z6822 u104 104),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2122,(R Z7768 u98 98),Z2122,Z2122⟩,Z3395⟩,⟨⟨(R u15 Z315 15),(R Z5301 u20 20),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1235,(R (R Z6994 u98 98) u104 104),Z1235,Z1235⟩,(R (R Z2369 u38 38) u42 42),Z3647⟩,⟨⟨(R u106 Z498 106),Z5662,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1481,Z7390,Z1481,Z1481⟩,(R (R Z2671 u20 20) u36 36),Z3875⟩,⟨⟨Z690,(R Z6383 u88 88),Z690,Z690⟩,⟨(R u100 Z1796 100),(R (R Z7527 u88 88) u98 98),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z3071,Z4836⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z5091,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u82 Z999 82),Z6889,(R u82 Z999 82),(R u82 Z999 82)⟩,Z2212,Z3460⟩,⟨⟨Z360,Z5462,Z360,Z360⟩,⟨Z1292,(R Z7079 u116 116),Z1292,Z1292⟩,(R u102 Z2389 102),Z3719⟩,⟨⟨Z562,Z5826,Z562,Z562⟩,⟨(R u22 Z1511 22),Z7428,(R u22 Z1511 22),(R u22 Z1511 22)⟩,(R u102 Z2791 102),Z4736⟩,⟨⟨Z719,(R Z6547 u98 98),Z719,Z719⟩,⟨(R Z1894 u38 38),(R (R Z7558 u88 88) u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3140 63),Z4892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4924 u20 20),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,(R Z6707 u116 116),Z758,Z758⟩,⟨Z1977,Z7641,Z1977,Z1977⟩,(R u63 Z3238 63)⟩,⟨⟨(R u1 Z201 1),Z5178,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1090 22),Z6944,(R u22 Z1090 22),(R u22 Z1090 22)⟩,(R u106 (R u100 Z2279 100) 106),Z3572⟩,⟨⟨(R u1 Z411 1),(R Z5540 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z7156 u104 104),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,(R u113 Z2525 113),Z3765⟩,⟨⟨Z610,Z5867,Z610,Z610⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7495 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R (R (R Z2908 u88 88) u104 104) u116 116) u119 119),(R Z4769 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4980,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z790 79),Z6782,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2055 u36 36),(R (R Z7694 u98 98) u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u128 Z3316 128)⟩,⟨⟨Z275,(R Z5245 u20 20),Z275,Z275⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z6975 u104 104),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,Z2326,Z3618⟩,⟨⟨Z471,(R Z5585 u90 90),Z471,Z471⟩,⟨Z1428,(R Z7319 u88 88),Z1428,Z1428⟩,(R u113 Z2572 113),Z3847⟩,⟨⟨(R u79 Z648 79),(R Z6113 u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7513 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2978,(R Z4814 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5047,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z940 u20 20),Z6835,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z2166 106),(R (R Z7831 u104 104) u116 116),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3417⟩,⟨⟨(R u79 Z331 79),(R Z5308 u20 20),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1260,(R Z7018 u104 104),Z1260,Z1260⟩,(R u106 Z2375 106),Z3680⟩,⟨⟨(R u15 Z518 15),Z5728,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z7399 u88 88),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u49 Z2701 49),Z3880⟩,⟨⟨Z695,(R Z6393 u88 88),Z695,Z695⟩,⟨(R u100 Z1800 100),(R (R Z7532 u88 88) u104 104),(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z3087,Z4854⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z5104 u90 90),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1023,(R Z6898 u116 116),Z1023,Z1023⟩,(R (R Z2238 u111 111) u123 123),Z3498⟩,⟨⟨Z369,Z5503,Z369,Z369⟩,⟨Z1300,(R Z7084 u88 88),Z1300,Z1300⟩,(R u102 Z2394 102),Z3726⟩,⟨⟨Z579,Z5830,Z579,Z579⟩,⟨(R u22 Z1515 22),Z7433,(R u22 Z1515 22),(R u22 Z1515 22)⟩,(R u63 Z2811 63),Z4743⟩,⟨⟨Z723,(R Z6563 u98 98),Z723,Z723⟩,⟨(R u102 Z1900 102),(R Z7562 u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3195,Z4896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4934 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z762 15),Z6719,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2016,Z7655,Z2016,Z2016⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z221 65),Z5188,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 (R Z1101 u18 18) 22),(R (R Z6949 u88 88) u98 98),(R u22 (R Z1101 u18 18) 22),(R u22 (R Z1101 u18 18) 22)⟩,(R u106 Z2284 106),Z3578⟩,⟨⟨(R u1 Z426 1),(R Z5563 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1397,(R Z7293 u88 88),Z1397,Z1397⟩,(R u113 Z2530 113),Z3794⟩,⟨⟨Z614,(R Z5975 u88 88),Z614,Z614⟩,⟨Z1617,(R Z7499 u88 88),Z1617,Z1617⟩,(R u49 Z2920 49),(R Z4776 u20 20)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4998,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z810,(R Z6795 u88 88),Z810,Z810⟩,⟨(R Z2107 u42 42),(R Z7716 u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3324⟩,⟨⟨(R u102 Z286 102),(R Z5265 u20 20),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1190,Z6980,Z1190,Z1190⟩,(R (R Z2344 u111 111) u125 125),Z3633⟩,⟨⟨(R Z482 u42 42),Z5606,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1442 u90 90),Z7342,(R Z1442 u90 90),(R Z1442 u90 90)⟩,(R u49 Z2595 49),Z3860⟩,⟨⟨(R u79 Z660 79),Z6249,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z7518 u88 88),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R Z2990 u42 42),(R Z4821 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5051,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z950,(R (R Z6866 u104 104) u116 116),Z950,Z950⟩,⟨(R u106 (R Z2183 u98 98) 106),(R Z7849 u116 116),(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,Z3433⟩,⟨⟨(R u79 Z341 79),(R Z5420 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1277,(R Z7028 u116 116),Z1277,Z1277⟩,(R u106 Z2380 106),Z3689⟩,⟨⟨(R u79 Z543 79),Z5747,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u22 Z1502 22),(R Z7406 u88 88),(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R u113 Z2732 113),Z3885⟩,⟨⟨Z708,Z6447,Z708,Z708⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R Z7543 u88 88) u116 116),(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R u100 (R Z1866 u98 98) 100) u104 104)⟩,(R Z3096 u64 64),Z4858⟩⟩,⟨⟨⟨Z181,(R Z5114 u90 90),Z181,Z181⟩,⟨Z1063,Z6920,Z1063,Z1063⟩,Z2248,Z3531⟩,⟨⟨Z377,(R Z5510 u90 90),Z377,Z377⟩,⟨(R Z1309 u18 18),(R (R Z7088 u88 88) u104 104),(R Z1309 u18 18),(R Z1309 u18 18)⟩,(R u63 (R u15 Z2421 15) 63),Z3739⟩,⟨⟨Z586,Z5835,Z586,Z586⟩,⟨Z1519,Z7442,Z1519,Z1519⟩,Z2829,Z4750⟩,⟨⟨(R u15 Z732 15),Z6599,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1911,(R Z7566 u88 88),Z1911,Z1911⟩,(R Z3201 u64 64),Z4900⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4963,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z766 15),(R Z6728 u116 116),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R Z7670 u104 104) u116 116),(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u65 Z232 65),(R Z5211 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,(R Z6955 u88 88),Z1148,Z1148⟩,Z2295,Z3591⟩,⟨⟨(R u65 Z441 65),(R Z5574 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,(R Z7307 u88 88),Z1404,Z1404⟩,(R u113 (R Z2540 u81 81) 113),Z3823⟩,⟨⟨Z618,Z6027,Z618,Z618⟩,⟨(R Z1631 u64 64),(R Z7504 u88 88),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u113 Z2946 113),(R Z4783 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5009,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u82 Z906 82),(R (R Z6803 u88 88) u116 116),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u106 Z2113 106),(R (R Z7752 u98 98) u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3357⟩,⟨⟨Z300,(R Z5289 u20 20),Z300,Z300⟩,⟨(R u22 Z1197 22),Z6988,(R u22 Z1197 22),(R u22 Z1197 22)⟩,Z2351,Z3641⟩,⟨⟨Z486,Z5647,Z486,Z486⟩,⟨Z1470,Z7351,Z1470,Z1470⟩,(R u49 Z2610 49),Z3866⟩,⟨⟨Z680,(R (R Z6363 u88 88) u98 98),Z680,Z680⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z7523 u88 88) u98 98),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u63 Z3019 63),(R Z4825 u90 90)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5056,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z966 u81 81),Z6883,(R Z966 u81 81),(R Z966 u81 81)⟩,(R u106 (R Z2188 u98 98) 106),Z3451⟩,⟨⟨Z349,Z5441,Z349,Z349⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z7054 u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,Z2384,Z3694⟩,⟨⟨(R u79 Z551 79),Z5751,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1507,(R Z7410 u88 88),Z1507,Z1507⟩,Z2755,Z4636⟩,⟨⟨Z715,Z6487,Z715,Z715⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R (R (R Z7549 u88 88) u104 104) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116)⟩,(R (R Z3121 u116 116) u123 123),Z4881⟩⟩,⟨⟨⟨(R u100 Z185 100),Z5137,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z6929 u116 116),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,(R (R Z2263 u36 36) u42 42),Z3551⟩,⟨⟨(R Z400 u88 88),(R Z5521 u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1343,(R Z7094 u88 88),Z1343,Z1343⟩,(R Z2479 u64 64),Z3756⟩,⟨⟨Z591,Z5855,Z591,Z591⟩,⟨Z1536,(R (R Z7471 u104 104) u116 116),Z1536,Z1536⟩,Z2865,Z4755⟩,⟨⟨(R u15 Z741 15),(R Z6619 u116 116),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1959 102),(R Z7581 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u128 Z3218 128),(R Z4907 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21766 ok21766)
