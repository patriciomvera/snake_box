import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s37240 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8658034801) (lf 114354578489392) (lf 90117)) (node (lf 1237135) (lf 963877534318641198) (lf 1237135) (lf 1237135)) (node (lf 565315) (lf 131951865233436) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1098959682334261260) (lf 1925283) (lf 1925283))) (node (node (lf 13624369291) (lf 3391797) (lf 1098993770148020280) (lf 13624369291)) (node (lf 7046897713) (lf 1080983770423492698) (lf 7046897713) (lf 7046897713)) (node (lf 114912858300559) (lf 8264961095818015064110) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930661) (lf 8560036929110215540756) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10134659219) (lf 3539297) (lf 10134659219) (lf 10134659219)) (node (lf 130853629116558) (lf 100065222246416) (lf 130853629116558) (lf 130853629116558)) (node (lf 134704470319253) (lf 8855446063959214129210) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846332147) (lf 8707610890496253411364) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330428900450345598996) (lf 878296495538143256) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 135802102669491) (lf 8855256894083166552088) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605909) (lf 1044916484390510612) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445854497302812360888) (lf 1098976176753754150) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1335443) (lf 3227907) (lf 1044943972181000240) (lf 1335443)) (node (lf 1319057) (lf 13087719478) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 9298275991627431346204) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 765688905688498188) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321394720901) (lf 3227973) (lf 1044949469739221052) (lf 86321394720901)) (node (lf 8633859947400709554314) (lf 6715299469142098378768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513271053890756686) (lf 9150593962542034059310) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1135039063399415980) (lf 1062930883168043028) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 46732801187861) (lf 3506545) (lf 46732801187861) (lf 46732801187861)) (node (lf 92487031319405306755432466) (lf 131951059927056) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248573974) (lf 138552693194836) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104933028021) (lf 1044925280483147812) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14698127515) (lf 1080971123154092056) (lf 14698127515) (lf 14698127515)) (node (lf 3825639449) (lf 7896134288639582126104) (lf 3825639449) (lf 3825639449)) (node (lf 123709890928797) (lf 115455096930352) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 8707908129171172032550) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221601413) (lf 3326229) (lf 1062970465587003440) (lf 13221601413)) (node (lf 125906229502117) (lf 981891933633462330) (lf 125906229502117) (lf 125906229502117)) (node (lf 15637995717) (lf 7822239236948668891180) (lf 15637995717) (lf 15637995717)) (node (lf 16040911015) (lf 134149814222860) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956875) (lf 3490127) (lf 1098992671441682500) (lf 9731956875)) (node (lf 59926672416805) (lf 8855139796094808195088) (lf 59926672416805) (lf 59926672416805)) (node (lf 102158438020456222141603906) (lf 8855392017465150701620) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8855513644349823500462) (lf 134150351192084) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136316053) (lf 3359103) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579221) (lf 9298239956233342550032) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761433) (lf 7896161339924160348238) (lf 1761433) (lf 1761433)) (node (lf 8121147447) (lf 1062939679261163556) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280084) (lf 954870333855924252) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665754) (lf 6420241642551826022428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 990899676537126980) (lf 1827031) (lf 1827031)) (node (lf 139104664527069) (lf 134151827587114) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 204807) (lf 3326245) (lf 1098999267303587890) (lf 204807)) (node (lf 8486322024707295297670) (lf 963883583041880142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 8265069181109560524844) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925227) (lf 8560280119092047478796) (lf 1925227) (lf 1925227))) (node (node (lf 5436219409) (lf 3424599) (lf 1099005865984065610) (lf 5436219409)) (node (lf 1062944631225090188) (lf 6715398548333900709904) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 8855401025763917086774) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 8117513229723985657876) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5838921751) (lf 837759150552727568) (lf 5838921751) (lf 5838921751)) (node (lf 101716973625493) (lf 8855211858086892765208) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510733439179) (lf 8855446081551400173658) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259417144) (lf 8707908128071660404772) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 270359) (lf 878301994438541356) (lf 270359) (lf 270359)) (node (lf 33538661785629) (lf 8264952078723155656732) (lf 33538661785629) (lf 33538661785629)) (node (lf 942181) (lf 1044949469739343952) (lf 942181) (lf 942181)) (node (lf 909407) (lf 1044932977064558640) (lf 909407) (lf 909407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249050865) (lf 129749620326448) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 1135014320159031342) (lf 2214830097) (lf 2214830097)) (node (lf 1614019) (lf 8043735265026314502172) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 738667308729532428) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944059559947) (lf 3506487) (lf 1099008063799394360) (lf 15944059559947)) (node (lf 1400875) (lf 1080987068958376032) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 113261375242286) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788191944845590572) (lf 765693304540315668) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12013723795) (lf 3211625) (lf 12013723795) (lf 12013723795)) (node (lf 62125695688749) (lf 9297978747454954586128) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443416773) (lf 116562057658446) (lf 16443416773) (lf 16443416773)) (node (lf 16577880243) (lf 7674611236765148987428) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715631349909) (lf 837759151089598488) (lf 101715631349909) (lf 101715631349909)) (node (lf 135801968320663) (lf 8264979098121896673304) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555767837) (lf 891802892548751396) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615675) (lf 1062940778772791334) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 106501) (lf 3326211) (lf 1044946171204288560) (lf 106501)) (node (lf 319523) (lf 981884785264377910) (lf 319523) (lf 319523)) (node (lf 12027736546106338197510) (lf 7822203208151649861676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369543845) (lf 8707628891700623392780) (lf 15369543845) (lf 15369543845))) (node (node (lf 6346382602072256233604) (lf 3162439) (lf 134154512121916) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 8264825971336519286800) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206735) (lf 8855256909476329340980) (lf 15101206735) (lf 15101206735)) (node (lf 7584211023) (lf 1098976175545794580) (lf 7584211023) (lf 7584211023))) (node (node (lf 83418980840614172431630340) (lf 3408249) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 133603213615283) (lf 8855391997673941401616) (lf 133603213615283) (lf 133603213615283)) (node (lf 16577650887) (lf 136353804124246) (lf 16577650887) (lf 16577650887)) (node (lf 139104664461525) (lf 7674647265562168016932) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14698111115) (lf 774708756574732316) (lf 14698111115) (lf 14698111115)) (node (lf 12416639157) (lf 9150539907251877609496) (lf 12416639157) (lf 12416639157)) (node (lf 1008927827197329564) (lf 882803389875388466) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 68726792364093) (lf 93462515286058) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 882795696851353733) (lf 3522841) (lf 134156257165360) (lf 882795696851353733)) (node (lf 1026915284114751620) (lf 1116999922454822970) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638077637) (lf 102266124582956) (lf 15638077637) (lf 15638077637)) (node (lf 9076870068535266164902) (lf 8560117989505461846028) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11745222795) (lf 3342673) (lf 8707908145663846449220) (lf 11745222795)) (node (lf 33538124849165) (lf 6641602564839673528336) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438020456222074355730) (lf 9298140896832749518900) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129722695761) (lf 8117459186528457113620) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117110136283269) (lf 3506559) (lf 117110136283269) (lf 117110136283269)) (node (lf 33538930286629) (lf 6715317487938654404632) (lf 33538930286629) (lf 33538930286629)) (node (lf 2040021) (lf 9150548944137946316878) (lf 2040021) (lf 2040021)) (node (lf 16712130775) (lf 1098986072224333860) (lf 16712130775) (lf 16712130775))) (node (node (lf 121506572230805) (lf 1008913529384468508) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001260109995) (lf 8855211860285916020764) (lf 138001260109995) (lf 138001260109995)) (node (lf 12986944728738600452128) (lf 909835982755938374) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1153060609606910172) (lf 1098992669696852010) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1006739467) (lf 3244331) (lf 936849882932019256) (lf 1006739467)) (node (lf 3825606695) (lf 1117005970372755534) (lf 3825606695) (lf 3825606695)) (node (lf 8634058124478159274122) (lf 9150539918246993887276) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 1099005861823315980) (lf 7315742763) (lf 7315742763))) (node (node (lf 87970662170764) (lf 3391835) (lf 8560280156475442823248) (lf 87970662170764)) (node (lf 61026049810447) (lf 8264925050528321617936) (lf 61026049810447) (lf 61026049810447)) (node (lf 51132995510293) (lf 9298167919530025418806) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445818464107210014928) (lf 1098999265290321940) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14429659287) (lf 927848735286345744) (lf 14429659287) (lf 14429659287)) (node (lf 828761849185206420) (lf 7895990173451506008088) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 121510733373595) (lf 9298240000213807661152) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130793) (lf 765703200144965670) (lf 16712130793) (lf 16712130793))) (node (node (lf 516123) (lf 13087637548) (lf 516123) (lf 516123)) (node (lf 11658617006051033448476) (lf 7822239228152575868956) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 106994141370981130044981282) (lf 990907373118521426) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 882806686598234160) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1335429) (lf 17249018081) (lf 936856480001851440) (lf 1335429)) (node (lf 6509830161) (lf 13087703092) (lf 6509830161) (lf 6509830161)) (node (lf 1613893) (lf 9298113862040845713436) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 8560027917512914272268) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887580933094851559428) (lf 3506491) (lf 990900775847247932) (lf 9887580933094851559428)) (node (lf 102816082665643) (lf 1117024662070427760) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125297806) (lf 136351119769646) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127639725) (lf 801722100888240148) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161436819) (lf 3309933) (lf 14161436819) (lf 14161436819)) (node (lf 3288702993) (lf 8264979093723850162192) (lf 3288702993) (lf 3288702993)) (node (lf 121510330671253) (lf 131955220676686) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056519836713138) (lf 828752495148138532) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 828750302635278484) (lf 927848735823216664) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1107986675685179542) (lf 113259898847256) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12839492372788973043740) (lf 134151425220644) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599003) (lf 8707755006783841157158) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1409392645) (lf 3244301) (lf 990906273405468720) (lf 1409392645)) (node (lf 1368227) (lf 1080971125167358006) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 9150368781461153497132) (lf 13893165191) (lf 13893165191)) (node (lf 7449927751) (lf 882782497342357516) (lf 7449927751) (lf 7449927751))) (node (node (lf 774704907278172292) (lf 3342663) (lf 1062977062656868412) (lf 774704907278172292)) (node (lf 33538124898341) (lf 6346382602065745772560) (lf 33538124898341) (lf 33538124898341)) (node (lf 16175079633) (lf 119858847760436) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 882786895388966932) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516071190675) (lf 3539321) (lf 99516071190675) (lf 99516071190675)) (node (lf 133602945163411) (lf 9150548910053085855760) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101255893) (lf 136354072559706) (lf 15101255893) (lf 15101255893)) (node (lf 9298276040563618513108) (lf 8117396144929766834212) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15944730714125) (lf 878300893853155356) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622839) (lf 8855419023669752184856) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232471708) (lf 891813887665029176) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852675792889672121417788) (lf 945849385739485226) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 7748515314347014651954) (lf 11208351879)) (node (lf 3691372583) (lf 14228676692) (lf 3691372583) (lf 3691372583)) (node (lf 1663051) (lf 116559775957036) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 1044912086343712780) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892968591) (lf 3277139) (lf 8117513257211776352326) (lf 13892968591)) (node (lf 95119232770189) (lf 7600833256674315042832) (lf 95119232770189) (lf 95119232770189)) (node (lf 133605361377491) (lf 9150422830154240180278) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991999184976) (lf 8117477200926966628372) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7822230218758660702340) (lf 878285499884830736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11363446580124630417428) (lf 8855139800492854706200) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 2039961) (lf 9150666037728258162766) (lf 2039961) (lf 2039961)) (node (lf 16577781975) (lf 8117504231320823922724) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506840682637) (lf 1116999920441557020) (lf 121506840682637) (lf 121506840682637)) (node (lf 137451504222362) (lf 7822203199355556839452) (lf 137451504222362) (lf 137451504222362)) (node (lf 15101305041) (lf 1044943972181205062) (lf 15101305041) (lf 15101305041)) (node (lf 1056887) (lf 8707908131370195288106) (lf 1056887) (lf 1056887)))) (node (node (node (lf 5033517067) (lf 3457327) (lf 8560172056890246201400) (lf 5033517067)) (node (lf 860199) (lf 1080980471888609364) (lf 860199) (lf 860199)) (node (lf 61028331806791) (lf 9150593961442522431532) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726091) (lf 738671706776043540) (lf 15906726091) (lf 15906726091))) (node (node (lf 114359947894924) (lf 3277149) (lf 1099008065410007120) (lf 114359947894924)) (node (lf 91277957943849737030778894) (lf 6862999522521609830416) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832804051) (lf 117660227125306) (lf 14832804051) (lf 14832804051)) (node (lf 1153054011731804368) (lf 6272640672762163413028) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14429642887) (lf 1008913528579162128) (lf 14429642887) (lf 14429642887)) (node (lf 1098979476296204436) (lf 6715425574329711493144) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8191345281055680184474) (lf 134149814607884) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283577) (lf 882796790993518630) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 516111) (lf 1080958479508570156) (lf 516111) (lf 516111)) (node (lf 516143) (lf 8264979100320919928860) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 1044956066809110620) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 945857082320945200) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1597575) (lf 2105569) (lf 1062957271447273520) (lf 1597575)) (node (lf 15100813469) (lf 1008913530995081268) (lf 15100813469) (lf 15100813469)) (node (lf 11953940565910645915652) (lf 9150593952646429409308) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443580645) (lf 747674507178983436) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887652997286160605188) (lf 3350935) (lf 1044946171204288572) (lf 9887652997286160605188)) (node (lf 129205167038635) (lf 5756068777307456864272) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192783) (lf 8265105211006091182126) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590573) (lf 936830091722620948) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29138736029715) (lf 3408241) (lf 29138736029715) (lf 29138736029715)) (node (lf 11216124826914795126800) (lf 116557896908816) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761367) (lf 119860995244116) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 909817289648767012) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6107389979) (lf 981891931351760920) (lf 6107389979) (lf 6107389979)) (node (lf 66524279136309) (lf 123155503644696) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053766869) (lf 107756703440944) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846250203) (lf 8560235097389424853030) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4630683653) (lf 3490065) (lf 990907372917112880) (lf 4630683653)) (node (lf 3557138469) (lf 13087752250) (lf 3557138469) (lf 3557138469)) (node (lf 118211393151111) (lf 8264952087519248678956) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577798375) (lf 945832893065068556) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301739535) (lf 3293515) (lf 1098987173883461700) (lf 5301739535)) (node (lf 59927477723179) (lf 85771570872336) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728595) (lf 138550545711156) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 945837291111677972) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321931657349) (lf 3391869) (lf 86321931657349) (lf 86321931657349)) (node (lf 8929043885775664726162) (lf 8855446040869469945872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843415) (lf 138553498501216) (lf 1843415) (lf 1843415)) (node (lf 9298262528114529304756) (lf 909817289648865316) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 51129237020685) (lf 878304192388087836) (lf 51129237020685) (lf 51129237020685)) (node (lf 1116994424628740248) (lf 9298167903037351002136) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 778327) (lf 108858027065404) (lf 778327) (lf 778327)) (node (lf 139105067180253) (lf 1098976177022189610) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13356032135) (lf 3178789) (lf 8117504239017405317170) (lf 13356032135)) (node (lf 819750800901554310) (lf 15033983072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328519691862294538) (lf 131952938975276) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175145189) (lf 8707800028486463782924) (lf 16175145189) (lf 16175145189))) (node (node (lf 2214731789) (lf 3490133) (lf 8117504252211544850506) (lf 2214731789)) (node (lf 95119165653132) (lf 8855211853688846254096) (lf 95119165653132) (lf 95119165653132)) (node (lf 8043744303020015894674) (lf 123157516910646) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111225898279995991730552880) (lf 8117504222524730900500) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3691192343) (lf 878296495001272336) (lf 3691192343) (lf 3691192343)) (node (lf 134702591025331) (lf 6641602569237720039448) (lf 134702591025331) (lf 134702591025331)) (node (lf 67626206978131) (lf 9298167936022699835476) (lf 67626206978131) (lf 67626206978131)) (node (lf 2039929) (lf 1098993768805842980) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489084564) (lf 878297596391964716) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723570860085) (lf 6715425576528734748700) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890896033) (lf 1044946171204460618) (lf 123709890896033) (lf 123709890896033)) (node (lf 1007727) (lf 882803388063301680) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13624254603) (lf 3162419) (lf 8117504242315940200504) (lf 13624254603)) (node (lf 466981) (lf 1117010368419266646) (lf 466981) (lf 466981)) (node (lf 100949364644900102929465358) (lf 7822230230848925761582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250187) (lf 8707601874500905631764) (lf 16846250187) (lf 16846250187))) (node (node (lf 5570207763) (lf 3440993) (lf 8707908158857985982556) (lf 5570207763)) (node (lf 131403384938639) (lf 8264952072126085890064) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785989) (lf 136351925076026) (lf 121510330785989) (lf 121510330785989)) (node (lf 8255332435) (lf 7231871364596804927524) (lf 8255332435) (lf 8255332435))) (node (node (lf 1677910037) (lf 1134996725959720976) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 6863008534118911098904) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 891794096455729172) (lf 1810525) (lf 1810525)) (node (lf 17249018089) (lf 990883183661023270) (lf 17249018089) (lf 17249018089))) (node (node (lf 1319055) (lf 878301994572759086) (lf 1319055) (lf 1319055)) (node (lf 17181376672) (lf 116558702215196) (lf 17181376672) (lf 17181376672)) (node (lf 1892547) (lf 666609713886167052) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 134152767078448) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 155653) (lf 8658034785) (lf 115454224334896) (lf 155653)) (node (lf 999887088542466190) (lf 1008913530592428078) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 581699) (lf 136349911810076) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 6125057699778824273932) (lf 1990851) (lf 1990851))) (node (node (lf 13624500363) (lf 3359031) (lf 8560280143281303289912) (lf 13624500363)) (node (lf 860209) (lf 1117012567442522202) (lf 860209) (lf 860209)) (node (lf 131405666967695) (lf 8855256906177794457646) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930605) (lf 8707610881700160389140) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403094675) (lf 3162467) (lf 10403094675) (lf 10403094675)) (node (lf 1071952929991475342) (lf 8264961079325340647440) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832804037) (lf 9150593969139103825978) (lf 14832804037) (lf 14832804037)) (node (lf 16443662547) (lf 1098969579549671460) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715094462613) (lf 878297595049787416) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107859607) (lf 9150404799263056248856) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398294557) (lf 1062930883168428052) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056315) (lf 8560118003799113007142) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597587) (lf 3285391) (lf 1062958370958917680) (lf 1597587)) (node (lf 15100813457) (lf 927848737836482614) (lf 15100813457) (lf 15100813457)) (node (lf 56630687948871) (lf 6641611587432091074604) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676901) (lf 765688906493804556) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743109) (lf 3260741) (lf 1062963868517138492) (lf 95117487743109)) (node (lf 8633913990596238000266) (lf 83572547584016) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1513262256791076880) (lf 9298167915131978907694) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1135037413930598572) (lf 134150351093780) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 83417800140907063963435012) (lf 3539313) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816619602099) (lf 136349106503696) (lf 102816619602099) (lf 102816619602099)) (node (lf 14430134471) (lf 119861129461846) (lf 14430134471) (lf 14430134471)) (node (lf 136905641205973) (lf 1062939679261065252) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12550627475) (lf 1116999920173121560) (lf 12550627475) (lf 12550627475)) (node (lf 8120639541) (lf 8265069170114444247064) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218653) (lf 120952655151152) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732019293) (lf 1099005863568146470) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 11074183301) (lf 3375385) (lf 134155183292464) (lf 11074183301)) (node (lf 125906229436549) (lf 1008908582051905594) (lf 125906229436549) (lf 125906229436549)) (node (lf 1712327) (lf 8264961094718503436332) (lf 1712327) (lf 1712327)) (node (lf 16577781959) (lf 1098976175008923660) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956871) (lf 3178833) (lf 8117513256112264724548) (lf 9731956871)) (node (lf 33538393350157) (lf 9150287701274697891856) (lf 33538393350157) (lf 33538393350157)) (node (lf 102157552558725185994768402) (lf 9298113875234985246772) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974385) (lf 8117450179329202356244) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626117) (lf 3383707) (lf 99516339626117) (lf 99516339626117)) (node (lf 33538661834789) (lf 9298275985030361579536) (lf 33538661834789) (lf 33538661834789)) (node (lf 16711868569) (lf 8265096221399022469198) (lf 16711868569) (lf 16711868569)) (node (lf 7986667575) (lf 134151424933924) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280076) (lf 963877533110681628) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 94905178124558541550600218) (lf 6641602571436743295004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 1044942872669577284) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131228) (lf 1098986072626987050) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 204817) (lf 3375401) (lf 8707908135768241799218) (lf 204817)) (node (lf 3288653861) (lf 981897981551394894) (lf 3288653861) (lf 3288653861)) (node (lf 981897982089117834) (lf 8855364991469339918380) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449976939) (lf 8707854071681992327180) (lf 7449976939) (lf 7449976939))) (node (node (lf 82209907429036952849072140) (lf 3490135) (lf 1099008065007353930) (lf 82209907429036952849072140)) (node (lf 129753983254668) (lf 6862972500923845558288) (lf 129753983254668) (lf 129753983254668)) (node (lf 51132995625029) (lf 8265123229802647207990) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419347177) (lf 8707809040083765051412) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268893331) (lf 10939924496) (lf 10268893331) (lf 10268893331)) (node (lf 134702591025317) (lf 9150359763266782461976) (lf 134702591025317) (lf 134702591025317)) (node (lf 138003542139091) (lf 9150593986731289870426) (lf 138003542139091) (lf 138003542139091)) (node (lf 1693423836756508728) (lf 1099005863433928740) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 778273) (lf 837764099630121004) (lf 778273) (lf 778273)) (node (lf 68723570810925) (lf 8855247889082935050268) (lf 68723570810925) (lf 68723570810925)) (node (lf 876647) (lf 1062963868517261392) (lf 876647) (lf 876647)) (node (lf 909375) (lf 1062947375842476080) (lf 909375) (lf 909375))))) (node (node (node (node (lf 1106053) (lf 17249050849) (lf 16375054384) (lf 1106053)) (node (lf 6509830173) (lf 878301994975412276) (lf 6509830173) (lf 6509830173)) (node (lf 1630403) (lf 8265096193911231774748) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 7231862344203410636812) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944059559941) (lf 3522871) (lf 990899676335603772) (lf 15944059559941)) (node (lf 32438747504683) (lf 1117015865977405536) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532684431) (lf 116559910174766) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788193594314358828) (lf 8117333085738890510356) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14161207443) (lf 3178861) (lf 14161207443) (lf 14161207443)) (node (lf 3288719377) (lf 102264245534736) (lf 3288719377) (lf 3288719377)) (node (lf 14295802005) (lf 117661569302606) (lf 14295802005) (lf 14295802005)) (node (lf 16846315731) (lf 8117333094534983532580) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805780629) (lf 878304192119652376) (lf 10805780629) (lf 10805780629)) (node (lf 828762948696850582) (lf 8855274908481676066840) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725987057693) (lf 936838888822538276) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255135803) (lf 134151559151654) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 172037) (lf 3211529) (lf 1062960569982206000) (lf 172037)) (node (lf 352291) (lf 981891933365026870) (lf 352291) (lf 352291)) (node (lf 12027736550504384708614) (lf 7895990184446622285868) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074085041038983332) (lf 801717702841729036) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 702640716170477700) (lf 3211591) (lf 1044956066809086012) (lf 702640716170477700)) (node (lf 33538393350187) (lf 8855121781696298680336) (lf 33538393350187) (lf 33538393350187)) (node (lf 16174948559) (lf 102266661453876) (lf 16174948559) (lf 16174948559)) (node (lf 7584210991) (lf 828743699323617300) (lf 7584210991) (lf 7584210991))) (node (node (lf 83418980840616371454885892) (lf 3424633) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 133602810945683) (lf 9298113855443775946768) (lf 133602810945683) (lf 133602810945683)) (node (lf 135804116164807) (lf 138552827412566) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 1098976176619536420) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14698373275) (lf 878296495806578716) (lf 14698373275) (lf 14698373275)) (node (lf 101717107974297) (lf 8855401009271242670104) (lf 101717107974297) (lf 101717107974297)) (node (lf 9298167940976811344028) (lf 936846585403932722) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 14020102025499227553884) (lf 882798990016774186) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 319495) (lf 3391773) (lf 1098979476093993010) (lf 319495)) (node (lf 1026919682161262724) (lf 1135009371618508858) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1908933) (lf 7822257251347178405932) (lf 1908933) (lf 1908933)) (node (lf 1908841) (lf 8707691942095406694412) (lf 1908841) (lf 1908841))) (node (node (lf 13892706443) (lf 3162451) (lf 1099005865581412420) (lf 13892706443)) (node (lf 59927477723173) (lf 6715389541134645952528) (lf 59927477723173) (lf 59927477723173)) (node (lf 120410953392339) (lf 9298167918430513791028) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129722695729) (lf 8707754996888236507156) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6641530511650192507012) (lf 3539327) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33538930286613) (lf 85772107743256) (lf 33538930286613) (lf 33538930286613)) (node (lf 1745049) (lf 8265123242996786741326) (lf 1745049) (lf 1745049)) (node (lf 16712130743) (lf 1098987171735978020) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572230797) (lf 1080953531236483100) (lf 121506572230797) (lf 121506572230797)) (node (lf 102816283967642) (lf 6641611578635998052380) (lf 102816283967642) (lf 102816283967642)) (node (lf 12987084341976450695200) (lf 936857580520210502) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1139548161054703836) (lf 1098993769208496170) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1812045835) (lf 3326251) (lf 1044936275599523896) (lf 1812045835)) (node (lf 401447) (lf 1135020368882270286) (lf 401447) (lf 401447)) (node (lf 1695823) (lf 9298113870836938735660) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 1099008060846604300) (lf 7181262891) (lf 7181262891))) (node (node (lf 936836693155233932) (lf 3440987) (lf 8707854109065387671632) (lf 936836693155233932)) (node (lf 91277957943850287122169894) (lf 8855220860888101011472) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1531274456545771588) (lf 9150666024534118629430) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1153054011731837160) (lf 8707908119275567382548) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12282159251) (lf 954870333050617872) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296319140) (lf 8264925054926368129048) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 138003407855819) (lf 9298276029010826690656) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775456441) (lf 801731996492890150) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 778267) (lf 963864889196724268) (lf 778267) (lf 778267)) (node (lf 11658900734476825231388) (lf 8264961085922410414108) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1892581) (lf 1044950569250971730) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 891813885987192880) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1597573) (lf 2105593) (lf 945863679390810160) (lf 1597573)) (node (lf 10805813401) (lf 927848737702264884) (lf 10805813401) (lf 10805813401)) (node (lf 1459212463387459588) (lf 8265123215508996046876) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315693605) (lf 8707601870102859120652) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887652990688889487364) (lf 3522875) (lf 134153706717244) (lf 9887652990688889487364)) (node (lf 96218878664843) (lf 1135039058432458864) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125265038) (lf 138550143057966) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091621) (lf 828743699055116308) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703085) (lf 8855274904083629555728) (lf 7583703085) (lf 7583703085)) (node (lf 134705007206549) (lf 136353267253326) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028083) (lf 90163980402724) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269787) (lf 963859940656201752) (lf 1269787) (lf 1269787)) (node (lf 1107986125593821334) (lf 116558433779736) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709890978005) (lf 1044926379995160614) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980598971) (lf 8560226090190170095654) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483134469) (lf 3326221) (lf 1044949469739221040) (lf 2483134469)) (node (lf 1400995) (lf 1116999922186387510) (lf 1400995) (lf 1400995)) (node (lf 15503909063) (lf 98967589650476) (lf 15503909063) (lf 15503909063)) (node (lf 7986798663) (lf 891789696731316236) (lf 7986798663) (lf 7986798663))) (node (node (lf 774704907479523460) (lf 3162443) (lf 134155988697148) (lf 774704907479523460)) (node (lf 24741897609229) (lf 6420169578360718196752) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206673) (lf 123157382692916) (lf 15101206673) (lf 15101206673)) (node (lf 16175194319) (lf 891794094777925652) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (node (lf 133603213598867) (lf 9298122862643030704144) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761493) (lf 138553095848026) (lf 1761493) (lf 1761493)) (node (lf 9298276040563618513076) (lf 8560118002699601379364) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 33537051025429) (lf 819744752848519196) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416622745) (lf 9298140881439586730008) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 936849883938816056) (lf 1826911) (lf 1826911)) (node (lf 14020102025498287898684) (lf 990885382684278826) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 13355835527) (lf 3440927) (lf 1098986073163857970) (lf 13355835527)) (node (lf 100617059360903) (lf 14362894422) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519692063694914) (lf 117659287601196) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175145191) (lf 1062926485121630220) (lf 16175145191) (lf 16175145191))) (node (node (lf 7600842263877932630150) (lf 3293523) (lf 1098993771087544390) (lf 7600842263877932630150)) (node (lf 130303739125925) (lf 7822194185559232315408) (lf 130303739125925) (lf 130303739125925)) (node (lf 120410953375891) (lf 113261912113206) (lf 120410953375891) (lf 120410953375891)) (node (lf 111225898279995991999184944) (lf 8707773011286746021908) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 7822230220957683957892) (lf 734172510832263184) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11363464596172608667668) (lf 9150287705672744402968) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1117015867253227672) (lf 8265123246295321624660) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16577781943) (lf 8560226089090658467876) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572181645) (lf 1134996726765027356) (lf 121506572181645) (lf 121506572181645)) (node (lf 1126002723126591642) (lf 8264925057125391384604) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 17248821469) (lf 1062958370959122502) (lf 17248821469) (lf 17248821469)) (node (lf 1056879) (lf 1099005863836581930) (lf 1056879) (lf 1056879)))) (node (node (node (lf 9597722763) (lf 3506479) (lf 1098986073566511160) (lf 9597722763)) (node (lf 3825606693) (lf 981902379597906006) (lf 3825606693) (lf 3825606693)) (node (lf 44535523106831) (lf 9150666019036560490540) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726059) (lf 7231862348601457147924) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 3318163) (lf 1098999269451071570) (lf 1204243)) (node (lf 96218744414351) (lf 98965710602256) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916741) (lf 119859250413626) (lf 14295916741) (lf 14295916741)) (node (lf 1153054011597586640) (lf 747687701318516772) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14429905047) (lf 1080953530431176720) (lf 14429905047) (lf 14429905047)) (node (lf 1499191) (lf 98966247473176) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 81370236190740) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114409) (lf 891803990382477350) (lf 16712114409) (lf 16712114409))) (node (node (lf 86441664369572614215221262) (lf 1116987276527599660) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 17248493729) (lf 9150422815860589019164) (lf 17248493729) (lf 17248493729)) (node (lf 1876131) (lf 134155183292479) (lf 1876131) (lf 1876131)) (node (lf 2023663) (lf 990893079265738800) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1204363) (lf 3162371) (lf 134153572483120) (lf 1204363)) (node (lf 10805780625) (lf 1135006073083625524) (lf 10805780625) (lf 10805780625)) (node (lf 15369674949) (lf 9298167905236374257692) (lf 15369674949) (lf 15369674949)) (node (lf 15638241477) (lf 747674507984289804) (lf 15638241477) (lf 15638241477))) (node (node (lf 86321394720907) (lf 3547567) (lf 134153975185468) (lf 86321394720907)) (node (lf 102816082649227) (lf 6346364587667236257808) (lf 102816082649227) (lf 102816082649227)) (node (lf 53331750412305) (lf 8855401021365870575662) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135039063399416036) (lf 945837291111579668) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 29139004497941) (lf 3441009) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 117657408552976) (lf 1466419) (lf 1466419)) (node (lf 65426781003847) (lf 123159530176596) (lf 65426781003847) (lf 65426781003847)) (node (lf 134706483601589) (lf 936838887815643172) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10537361555) (lf 1008895936929988632) (lf 10537361555) (lf 10537361555)) (node (lf 3825655833) (lf 131951596797976) (lf 3825655833) (lf 3825655833)) (node (lf 121510733455517) (lf 107758515421232) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846250171) (lf 1098993768940060710) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630814725) (lf 3522833) (lf 1044950569250865200) (lf 4630814725)) (node (lf 6778363941) (lf 927848738104918074) (lf 6778363941) (lf 6778363941)) (node (lf 8486466157489704943750) (lf 8855247897879028072492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 990868890009862156) (lf 15638257863) (lf 15638257863))) (node (node (lf 5301723147) (lf 3342667) (lf 1098989372906750020) (lf 5301723147)) (node (lf 59926403964941) (lf 7822122127965194256400) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 8265069185507607035956) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911055) (lf 990873288056471572) (lf 16040911055) (lf 16040911055))) (node (node (lf 99516339658901) (lf 3416479) (lf 99516339658901) (lf 99516339658901)) (node (lf 8929061900174174208146) (lf 9150593946049359642640) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16711950551) (lf 136355548954736) (lf 16711950551) (lf 16711950551)) (node (lf 9298276040562678857908) (lf 936838887815741476) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51131384569877) (lf 10940022812) (lf 51131384569877) (lf 51131384569877)) (node (lf 1531963) (lf 9150666008041444212760) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 114355585286204) (lf 778319) (lf 778319)) (node (lf 141304224719085) (lf 990885382684377130) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 891803995751956615) (lf 3227941) (lf 8707800049377184710706) (lf 891803995751956615)) (node (lf 1035927981531652258) (lf 16107724912) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129207314800843) (lf 136350985551916) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712016101) (lf 1098992667683586060) (lf 16712016101) (lf 16712016101))) (node (node (lf 3288473613) (lf 3539285) (lf 1098992671844335690) (lf 3288473613)) (node (lf 129753983303844) (lf 9150359758868735950864) (lf 129753983303844) (lf 129753983303844)) (node (lf 8929188018558074372242) (lf 131953610063926) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225898279994892218925104) (lf 8560226080294565445652) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5838675991) (lf 878297594512916496) (lf 5838675991) (lf 5838675991)) (node (lf 99517816152213) (lf 94568200896536) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133398278171) (lf 9298276022413756923988) (lf 51133398278171) (lf 51133398278171)) (node (lf 1693423836756623464) (lf 8560280132286187012132) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 990879889489084556) (lf 810742501865848876) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 33539064438813) (lf 98966515908636) (lf 33539064438813) (lf 33539064438813)) (node (lf 9445746397716005126304) (lf 1062960569982378058) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1007711) (lf 936846584397054000) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11476787339) (lf 3227955) (lf 8560226100085774745656) (lf 11476787339)) (node (lf 7046897701) (lf 1135024766928781398) (lf 7046897701) (lf 7046897701)) (node (lf 100949364644899552838074382) (lf 8264952088618760306734) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250155) (lf 1098968478964285460) (lf 16846250155) (lf 16846250155))) (node (node (lf 3422740499) (lf 3473761) (lf 1099005867192025180) (lf 3422740499)) (node (lf 96218677297294) (lf 8855247882485865283600) (lf 96218677297294) (lf 96218677297294)) (node (lf 134705007206611) (lf 138550948364346) (lf 134705007206611) (lf 134705007206611)) (node (lf 8255332403) (lf 7674593222366639472676) (lf 8255332403) (lf 8255332403))) (node (node (lf 31337759301653) (lf 734172511369134104) (lf 31337759301653) (lf 31337759301653)) (node (lf 93696104730989123407757334) (lf 100065759117336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817045) (lf 936830092729516052) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956185273) (lf 1044926379994775590) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1826977) (lf 878304193596047406) (lf 1826977) (lf 1826977)) (node (lf 2097312) (lf 117658213859356) (lf 2097312) (lf 2097312)) (node (lf 1892515) (lf 7674512144379207122956) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 107756703416368) (lf 8658067577) (lf 8658067577)))))) (node (node (node (node (node (lf 90119) (lf 8657969249) (lf 120952453562416) (lf 90119)) (node (lf 1318945) (lf 1080971124630487086) (lf 1318945) (lf 1318945)) (node (lf 614467) (lf 138548935098396) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 6272631652368769122316) (lf 1990819) (lf 1990819))) (node (node (lf 7453250302387237781643) (lf 3424567) (lf 1098999267706241080) (lf 7453250302387237781643)) (node (lf 860217) (lf 1135026965952036954) (lf 860217) (lf 860217)) (node (lf 131405532717255) (lf 102266258800686) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429734148749317144620) (lf 1098969578475929620) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12013707411) (lf 3309923) (lf 12013707411) (lf 12013707411)) (node (lf 3288719405) (lf 8855256889685120040976) (lf 3288719405) (lf 3288719405)) (node (lf 16443482325) (lf 9298167921729048674362) (lf 16443482325) (lf 16443482325)) (node (lf 16443662515) (lf 765702099828031524) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893333) (lf 878300893584719896) (lf 10268893333) (lf 10268893333)) (node (lf 135802102669479) (lf 9297978751853001097240) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 134150351478804) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615731) (lf 990883183661121574) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 134153706717232) (lf 7158066364012550996100)) (node (lf 1843361) (lf 954870335600754742) (lf 1843361) (lf 1843361)) (node (lf 12027736550504854511682) (lf 6715398563727063498796) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443547845) (lf 7674611223571009454092) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293082253) (lf 3293509) (lf 134154377887804) (lf 95118293082253)) (node (lf 8633913991695749628042) (lf 7822104113566684741648) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271052884099088) (lf 9150666020136072118318) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1135039063399366828) (lf 8117369114535909539860) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 83418980732527781374738436) (lf 3252619) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 133602945179827) (lf 138548129792016) (lf 133602945179827) (lf 133602945179827)) (node (lf 16577650899) (lf 123159664394326) (lf 16577650899) (lf 16577650899)) (node (lf 136905641205941) (lf 134151424835620) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14698111123) (lf 1134996726496591896) (lf 14698111123) (lf 14698111123)) (node (lf 66524279119897) (lf 8855364980474223640600) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053717661) (lf 127550328660016) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727732019261) (lf 1099008062591434790) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 13221666949) (lf 3424537) (lf 1062977062656868400) (lf 13221666949)) (node (lf 810742502000967812) (lf 1008913531397734458) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1908935) (lf 8855256905078282829868) (lf 1908935) (lf 1908935)) (node (lf 16577781927) (lf 828739301277106188) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745239183) (lf 3211601) (lf 1098993770953326660) (lf 11745239183)) (node (lf 59927477755949) (lf 9297861653864642740240) (lf 59927477755949) (lf 59927477755949)) (node (lf 102158438002440724053245970) (lf 8265105214304626065460) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946281) (lf 1098986071150592020) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525670533) (lf 3408255) (lf 117108525670533) (lf 117108525670533)) (node (lf 33538661834773) (lf 6346382606463792283672) (lf 33538661834773) (lf 33538661834773)) (node (lf 1843413) (lf 8043744299713359953998) (lf 1843413) (lf 1843413)) (node (lf 16712130803) (lf 8560172045895129923620) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663781805736230924) (lf 981891931620196380) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178124557991190806554) (lf 94568469331996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843297) (lf 1062957271447494724) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975724) (lf 1098989371161919530) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1188963496839135236) (lf 3522857) (lf 1099005864373452850) (lf 1188963496839135236)) (node (lf 319525) (lf 1008919579315667022) (lf 319525) (lf 319525)) (node (lf 1053955576127045770) (lf 8265096202707324796972) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255283307) (lf 1098999264753451020) (lf 8255283307) (lf 8255283307))) (node (node (lf 114908697059469) (lf 3539287) (lf 8117513262709334491216) (lf 114908697059469)) (node (lf 1433647) (lf 95667175669776) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 8855446061760190873654) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507057856721) (lf 1098993767732101140) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893319) (lf 9664225296) (lf 10268893319) (lf 10268893319)) (node (lf 134702591025301) (lf 6715398552731947221016) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733439131) (lf 9298167939321234718810) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130805) (lf 1099008062457217060) (lf 16712130805) (lf 16712130805))) (node (node (lf 221207) (lf 878304193461829676) (lf 221207) (lf 221207)) (node (lf 68723570810909) (lf 9297969746852769595420) (lf 68723570810909) (lf 68723570810909)) (node (lf 942183) (lf 134154377887807) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 134152364376112) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1138821) (lf 2105597) (lf 891820483057057840) (lf 1138821)) (node (lf 2214797329) (lf 837768497676632116) (lf 2214797329) (lf 2214797329)) (node (lf 1663171) (lf 8855392004271011168284) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 7674584201973245181964) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957921293) (lf 3359035) (lf 1044942872669356092) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 1135030262339436640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 123156980039726) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091627) (lf 8707628896098669903892) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013756563) (lf 3195245) (lf 12013756563) (lf 12013756563)) (node (lf 7583703087) (lf 7822257235954015617040) (lf 7583703087) (lf 7583703087)) (node (lf 16443416725) (lf 119860592590926) (lf 16443416725) (lf 16443416725)) (node (lf 16846315699) (lf 8707628904894762926116) (lf 16846315699) (lf 16846315699))) (node (node (lf 12416393365) (lf 10939990040) (lf 12416393365) (lf 12416393365)) (node (lf 1107986675685277862) (lf 9150422813661565763608) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725718556701) (lf 990882084351082532) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599027) (lf 8560172046994641551398) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 303109) (lf 3326217) (lf 134153975185456) (lf 303109)) (node (lf 417827) (lf 1008913531129298998) (lf 417827) (lf 417827)) (node (lf 14430101703) (lf 8264925065921484406828) (lf 14430101703) (lf 14430101703)) (node (lf 1892455) (lf 828739301008605196) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 3227975) (lf 1062970465587003452) (lf 774698310208405636)) (node (lf 26941055131661) (lf 9150269686876188377104) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448465) (lf 7822257255745224917044) (lf 14027448465) (lf 14027448465)) (node (lf 7449731119) (lf 7674674278363839266836) (lf 7449731119) (lf 7449731119))) (node (node (lf 83418980840616371656237060) (lf 3449251) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 102816619585683) (lf 8265105194513416765456) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 123159932829786) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664330421) (lf 828752495416639524) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8043618171440365453450) (lf 878297595318222876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136901614297269) (lf 9150548914451132366872) (lf 136901614297269) (lf 136901614297269)) (node (lf 1135030266232520860) (lf 990889780932476978) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 14020102025499227553852) (lf 891806189405732906) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 581639) (lf 3490077) (lf 1044932977064640562) (lf 581639)) (node (lf 8412526040113556504708) (lf 1135014320964337722) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1908945) (lf 8855274919476792344620) (lf 1908945) (lf 1908945)) (node (lf 8121098345) (lf 882782497342455820) (lf 8121098345) (lf 8121098345))) (node (node (lf 11745222791) (lf 3195219) (lf 1099008064604700740) (lf 11745222791)) (node (lf 59926403915789) (lf 6862963493724590800912) (lf 59926403915789) (lf 59926403915789)) (node (lf 133605361361107) (lf 102266795671606) (lf 133605361361107) (lf 133605361361107)) (node (lf 62129722499121) (lf 1098987170662236180) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7822122132367603810436) (lf 107214061027363) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339638464533) (lf 8043483061248158040088) (lf 31339638464533) (lf 31339638464533)) (node (lf 2040033) (lf 8855446074954330406990) (lf 2040033) (lf 2040033)) (node (lf 16577880279) (lf 7674755351953225105444) (lf 16577880279) (lf 16577880279))) (node (node (lf 88521223348365) (lf 1080971123422527516) (lf 88521223348365) (lf 88521223348365)) (node (lf 137451504287914) (lf 6715398554930970476572) (lf 137451504287914) (lf 137451504287914)) (node (lf 106390194929471084095471648) (lf 945864779774967878) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1153060609204256988) (lf 8707854088174666743850) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 2885787659) (lf 3359023) (lf 1062950674377441336) (lf 2885787659)) (node (lf 7046832167) (lf 963886881576763476) (lf 7046832167) (lf 7046832167)) (node (lf 44535523139655) (lf 9150548925446248644652) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040960235) (lf 6125057704176870785044) (lf 16040960235) (lf 16040960235))) (node (node (lf 936836693155233932) (lf 3490139) (lf 1098999269316853840) (lf 936836693155233932)) (node (lf 91277957943850287122169870) (lf 9150368766067990708240) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1531274456545771540) (lf 9298276005921082507318) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1085498367919587536) (lf 1099005862360186900) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14429642899) (lf 963877532305375248) (lf 14429642899) (lf 14429642899)) (node (lf 1098979476296319124) (lf 8855220865286147522584) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 120410684874907) (lf 9298276037806919712880) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130745) (lf 828753594659766310) (lf 16712130745) (lf 16712130745))) (node (node (lf 188431) (lf 981891932693938220) (lf 188431) (lf 188431)) (node (lf 516155) (lf 9150404801462079504412) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 1062964968028889170) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 909828284765110320) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1138823) (lf 17248952545) (lf 990899676335603760) (lf 1138823)) (node (lf 10805813393) (lf 963877534721294388) (lf 10805813393) (lf 10805813393)) (node (lf 1459221259480481796) (lf 9298140883638609985564) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6778560549) (lf 1098968478427414540) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887652997286160605194) (lf 3178813) (lf 936859778536783932) (lf 9887652997286160605194)) (node (lf 129204361732267) (lf 1135039060579942512) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092016033906830) (lf 8265069182209072152622) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 81367887380500) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 62125695672337) (lf 9150422809263519252496) (lf 62125695672337) (lf 62125695672337)) (node (lf 134704470204565) (lf 138552290541646) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641320661) (lf 882795691481890852) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3959660571) (lf 963877532842246168) (lf 3959660571) (lf 3959660571)) (node (lf 1515577) (lf 117657945423896) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 134151827873834) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846315739) (lf 8707800042780114944038) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4630618117) (lf 3375377) (lf 1062963868517138480) (lf 4630618117)) (node (lf 1466531) (lf 1135007172595253302) (lf 1466531) (lf 1466531)) (node (lf 14430036103) (lf 7600869300864496861228) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 909804095509233676) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 3195211) (lf 134156257165372) (lf 1171471)) (node (lf 59926403964965) (lf 6641530507245635469328) (lf 59926403964965) (lf 59926403964965)) (node (lf 16174948497) (lf 131953475846196) (lf 16174948497) (lf 16174948497)) (node (lf 16175194287) (lf 909808493555843092) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525670547) (lf 3219847) (lf 117108525670547) (lf 117108525670547)) (node (lf 6863008549520194945170) (lf 8265123208911926280208) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16711868629) (lf 131956428636256) (lf 16711868629) (lf 16711868629)) (node (lf 9298276040563618382004) (lf 1098979475154468900) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 51131384602653) (lf 878301993364799516) (lf 51131384602653) (lf 51131384602653)) (node (lf 16711622837) (lf 8855446045267516456984) (lf 16711622837) (lf 16711622837)) (node (lf 794719) (lf 990893079467360312) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 1062942977795948586) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11208417415) (lf 3490079) (lf 1098987172675502130) (lf 11208417415)) (node (lf 127005875364007) (lf 14631329882) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175256455500754599946) (lf 119858310889516) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712016103) (lf 134149814321164) (lf 16712016103) (lf 16712016103))) (node (node (lf 1187857) (lf 3375445) (lf 1098999268645765190) (lf 1187857)) (node (lf 130303739125901) (lf 7895981161854204739600) (lf 130303739125901) (lf 130303739125901)) (node (lf 133605361344659) (lf 116560447045686) (lf 133605361344659) (lf 133605361344659)) (node (lf 111225344864161882050265136) (lf 1098989369685524500) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7822230220957885309060) (lf 878287698908119056) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973740197) (lf 9297861658262689251352) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794139) (lf 9298140914424935563348) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 8707800041680603316260) (lf 16577650871) (lf 16577650871))) (node (node (lf 720662262378037388) (lf 1135014318951071772) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 33539064504365) (lf 8855220867485170778140) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101304993) (lf 134153706922054) (lf 15101304993) (lf 15101304993)) (node (lf 1056863) (lf 1099008062859870250) (lf 1056863) (lf 1056863)))) (node (node (node (lf 10403029131) (lf 3522863) (lf 7674755362948341383224) (lf 10403029131)) (node (lf 401445) (lf 1008923977362178134) (lf 401445) (lf 401445)) (node (lf 61028197556295) (lf 9298239971626505338924) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943819) (lf 8117306064141126238228) (lf 16040943819) (lf 16040943819))) (node (node (lf 1812111379) (lf 3375457) (lf 1099005866520936530) (lf 1812111379)) (node (lf 131403384971431) (lf 7822230214356251344912) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443416787) (lf 123157785346106) (lf 16443416787) (lf 16443416787)) (node (lf 1990771) (lf 6789149506826970382372) (lf 1990771) (lf 1990771))) (node (node (lf 7896026202252887867526) (lf 1080971122617221136) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93694038668630720082395158) (lf 8264952076524132401176) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029609626) (lf 81368088805396) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641238713) (lf 936839987327270950) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1319067) (lf 1135001675037114412) (lf 1319067) (lf 1319067)) (node (lf 1507488) (lf 9297996768450533867548) (lf 1507488) (lf 1507488)) (node (lf 1925351) (lf 134155988697183) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 1044936275599491120) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 909835981346619440) (lf 1335435)) (node (lf 1319065) (lf 1135014320561684532) (lf 1319065) (lf 1319065)) (node (lf 14295801989) (lf 9150666010240467468316) (lf 14295801989) (lf 14295801989)) (node (lf 15638241445) (lf 8560036924712169029644) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743115) (lf 3178821) (lf 945870276460675132) (lf 95117487743115)) (node (lf 6862972516324592599178) (lf 6420151563962208682000) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843434513) (lf 8265123225404600696878) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007368016167084) (lf 990873288056373268) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46731190542357) (lf 3457393) (lf 46731190542357) (lf 46731190542357)) (node (lf 32439284441139) (lf 119856431841296) (lf 32439284441139) (lf 32439284441139)) (node (lf 47834326425623) (lf 131955623329876) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028069) (lf 945846087204601892) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537361547) (lf 1008913529116033048) (lf 10537361547) (lf 10537361547)) (node (lf 8120639543) (lf 136349643374616) (lf 8120639543) (lf 8120639543)) (node (lf 139103053766813) (lf 108858027065392) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846119099) (lf 8560280133385698639910) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 10000375941) (lf 3178773) (lf 134154512121904) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 954870335869190202) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14027382981) (lf 9297969755648862617644) (lf 14027382981) (lf 14027382981)) (node (lf 15638257831) (lf 1044912086343614476) (lf 15638257831) (lf 15638257831))) (node (node (lf 5301723143) (lf 3359055) (lf 8117504248913009967172) (lf 5301723143)) (node (lf 33538393350181) (lf 7895909104260166680592) (lf 33538393350181) (lf 33538393350181)) (node (lf 63228026216531) (lf 8043735278220454035508) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040911023) (lf 1044916484390223892) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525703317) (lf 3441021) (lf 117108525703317) (lf 117108525703317)) (node (lf 8929061901273685835922) (lf 9298167898639304491024) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101255833) (lf 138554572243056) (lf 15101255833) (lf 15101255833)) (node (lf 2023543) (lf 945846087204700196) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569869) (lf 13087506460) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064487979) (lf 9298239960631389061144) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 891820484734795844) (lf 1843423) (lf 1843423)) (node (lf 141304224719069) (lf 1044928579018129450) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1677860871) (lf 3260709) (lf 1098992670233722930) (lf 1677860871)) (node (lf 1035923583015338118) (lf 16644595832) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416439435) (lf 138550008840236) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712081641) (lf 8117513225325939146764) (lf 16712081641) (lf 16712081641))) (node (node (lf 5435957261) (lf 3359063) (lf 1098993771355979850) (lf 5435957261)) (node (lf 1062944631225090188) (lf 9297933711458680799248) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8929206032956583854226) (lf 136351656640566) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507192107241) (lf 8707800032884510294036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838659603) (lf 878300893047848976) (lf 5838659603) (lf 5838659603)) (node (lf 134702322573477) (lf 7822194189957278826520) (lf 134702322573477) (lf 134702322573477)) (node (lf 104576584825608357357961242) (lf 8265123247394833252438) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1693423836756623416) (lf 8707854084876131860516) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 990878240020267148) (lf 878300894926897196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723570860077) (lf 7822230220953321111580) (lf 68723570860077) (lf 68723570860077)) (node (lf 843877) (lf 945870277333106768) (lf 843877) (lf 843877)) (node (lf 974959) (lf 945853783786012720) (lf 974959) (lf 974959)))) (node (node (node (lf 13624270987) (lf 3309875) (lf 8707800052675719594040) (lf 13624270987)) (node (lf 860197) (lf 1008926174237950042) (lf 860197) (lf 860197)) (node (lf 114912858300615) (lf 8855247898978539700270) (lf 114912858300615) (lf 114912858300615)) (node (lf 15772246187) (lf 747678905225494548) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422773267) (lf 3490145) (lf 1099008066215313500) (lf 3422773267)) (node (lf 130853629149350) (lf 9297969740255699828752) (lf 130853629149350) (lf 130853629149350)) (node (lf 121510330785941) (lf 8265069188806141919290) (lf 121510330785941) (lf 121510330785941)) (node (lf 7718199347) (lf 8117315080136474017828) (lf 7718199347) (lf 7718199347))) (node (node (lf 2214797333) (lf 878287699444989976) (lf 2214797333) (lf 2214797333)) (node (lf 101717107957927) (lf 7896026202248525037592) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 990873288056496148) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018041) (lf 134151559053350) (lf 17249018041) (lf 17249018041))) (node (node (lf 1269911) (lf 11678277678) (lf 1269911) (lf 1269911)) (node (lf 17181376672) (lf 119857237147676) (lf 17181376672) (lf 17181376672)) (node (lf 1990891) (lf 8559955859918876213260) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 108856349261872) (lf 8658067569) (lf 8658067569)))))) (node (node (node (node (node (lf 155659) (lf 17249050873) (lf 127550328635440) (lf 155659)) (node (lf 2214830105) (lf 1116999921649516590) (lf 2214830105) (lf 2214830105)) (node (lf 680003) (lf 7896134290838605381660) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 738667307924226060) (lf 1597603) (lf 1597603))) (node (node (lf 1155085) (lf 3473719) (lf 1099005864776106040) (lf 1155085)) (node (lf 10920940896786848202788) (lf 1080987066810892384) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 113813078204559) (lf 8264979110216524578862) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314407980) (lf 765693303735009300) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14161191059) (lf 3342691) (lf 14161191059) (lf 14161191059)) (node (lf 26941189365777) (lf 9150404794865009737744) (lf 26941189365777) (lf 26941189365777)) (node (lf 14832803989) (lf 9298276008120105762874) (lf 14832803989) (lf 14832803989)) (node (lf 16577880275) (lf 765702100633337892) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416393367) (lf 878301993096364056) (lf 12416393367) (lf 12416393367)) (node (lf 135801968418983) (lf 102264782405656) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057749) (lf 882795693293994020) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615707) (lf 1044926379994873894) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1089541) (lf 3318163) (lf 990902974870536240) (lf 1089541)) (node (lf 303139) (lf 963877534855512118) (lf 303139) (lf 303139)) (node (lf 12027664488512300269574) (lf 95669054717996) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443547813) (lf 8560054939110678544396) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049477) (lf 3342661) (lf 990907372917112892) (lf 95118293049477)) (node (lf 1417261) (lf 7895891089861657165840) (lf 1417261) (lf 1417261)) (node (lf 1513271053890756624) (lf 9298239972726016966702) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1957999) (lf 8707664924895688933396) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371656237074) (lf 3375481) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 102816485367955) (lf 8265069165716397735952) (lf 102816485367955) (lf 102816485367955)) (node (lf 14430134423) (lf 131955757547606) (lf 14430134423) (lf 14430134423)) (node (lf 136905641074869) (lf 801730897652367396) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12550627467) (lf 1135014318682636312) (lf 12550627467) (lf 12550627467)) (node (lf 8120639513) (lf 8265096191712208519192) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520916) (lf 16375341104) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889492541) (lf 828755793683021866) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13221798021) (lf 3490073) (lf 134155988697136) (lf 13221798021)) (node (lf 1026919682631049378) (lf 1080971125435793466) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1712325) (lf 9150404810258172526636) (lf 1712325) (lf 1712325)) (node (lf 15503777959) (lf 7674674273965792755724) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892722831) (lf 3244369) (lf 1098999268511547460) (lf 13892722831)) (node (lf 59926672416781) (lf 6420241635954756255760) (lf 59926672416781) (lf 59926672416781)) (node (lf 102158438020455122562727954) (lf 8265123228703135580212) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926084186217) (lf 7748524305053594992660) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 117110136348821) (lf 3441023) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140480991253) (lf 6641530511643681980440) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711950549) (lf 8265105228598277226574) (lf 16711950549) (lf 16711950549)) (node (lf 16712130791) (lf 8707745998485074772004) (lf 16712130791) (lf 16712130791))) (node (node (lf 86322065875085) (lf 1008895937198424092) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 7822194192156302082076) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695248) (lf 134153572704324) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1153060609606975708) (lf 8117504234619358806058) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1138699) (lf 3162411) (lf 1099008063396741170) (lf 1138699)) (node (lf 7046750245) (lf 1080977173353726030) (lf 7046750245) (lf 7046750245)) (node (lf 1053962173196812426) (lf 8855392013067104190508) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742795) (lf 8707908114877520871436) (lf 7315742795) (lf 7315742795))) (node (node (lf 114909770817677) (lf 3359067) (lf 1098993771758633040) (lf 114909770817677)) (node (lf 26941189349415) (lf 7822203192758487072784) (lf 26941189349415) (lf 26941189349415)) (node (lf 46734814781461) (lf 9150593966940080570422) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419347153) (lf 8560280123490093989908) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12282175639) (lf 13087408144) (lf 12282175639) (lf 12282175639)) (node (lf 134702322458773) (lf 95667712540696) (lf 134702322458773) (lf 134702322458773)) (node (lf 138003542139083) (lf 9150666047623862812768) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554745) (lf 765703199339659302) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 221199) (lf 11544059948) (lf 221199) (lf 221199)) (node (lf 68723570745373) (lf 100066027552796) (lf 68723570745373) (lf 68723570745373)) (node (lf 942187) (lf 134154378010704) (lf 942187) (lf 942187)) (node (lf 2105595) (lf 101159096746032) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1204357) (lf 17249018097) (lf 909834881834975280) (lf 1204357)) (node (lf 6509830169) (lf 878304193998700596) (lf 6509830169) (lf 6509830169)) (node (lf 1728707) (lf 9150539909450900865052) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 8117306059743079727116) (lf 7047258149) (lf 7047258149))) (node (node (lf 80999653353768227677749252) (lf 3440955) (lf 134153572483132) (lf 80999653353768227677749252)) (node (lf 90068884532266470469812234) (lf 1135030264486920288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8191291231262545068174) (lf 131953073193006) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873069) (lf 1098971777499217940) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161240211) (lf 3244397) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688721) (lf 7896044212248988041232) (lf 62125695688721) (lf 62125695688721)) (node (lf 134705007206597) (lf 123159127523406) (lf 134705007206597) (lf 134705007206597)) (node (lf 16309182643) (lf 801730896981262372) (lf 16309182643) (lf 16309182643))) (node (node (lf 12416458905) (lf 13087473688) (lf 12416458905) (lf 12416458905)) (node (lf 1107986675685277846) (lf 9297996766251510611992) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12839366271999406669852) (lf 1044925280483532836) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599019) (lf 1098986072358551590) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 565253) (lf 3178765) (lf 945870276460675120) (lf 565253)) (node (lf 1351843) (lf 1080963977066709046) (lf 1351843) (lf 1351843)) (node (lf 15503843527) (lf 8855220876281263800364) (lf 15503843527) (lf 15503843527)) (node (lf 7047274567) (lf 76969840869388) (lf 7047274567) (lf 7047274567))) (node (node (lf 774704907479523466) (lf 3260743) (lf 134155183292476) (lf 774704907479523466)) (node (lf 59926672416811) (lf 9297843639466133225488) (lf 59926672416811) (lf 59926672416811)) (node (lf 132506252353743) (lf 116560312827956) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194347) (lf 1098979474080727060) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321931657363) (lf 3506553) (lf 86321931657363) (lf 86321931657363)) (node (lf 133603213631667) (lf 8855401004873196158992) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 131956025983066) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134705544077493) (lf 7674674287159932289060) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1286173) (lf 810737553593761820) (lf 1286173) (lf 1286173)) (node (lf 12416639129) (lf 8265123213309972791320) (lf 12416639129) (lf 12416639129)) (node (lf 1135028616763703452) (lf 882806688410271800) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 14020102025499227422780) (lf 936842186350526506) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 4765048839) (lf 3522845) (lf 134152364458034) (lf 4765048839)) (node (lf 1368103) (lf 13826023502) (lf 1368103) (lf 1368103)) (node (lf 127557309087940) (lf 113261241024556) (lf 127557309087940) (lf 127557309087940)) (node (lf 13282196226605860044900) (lf 936825693676208140) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13892706439) (lf 3227987) (lf 1098992671575900230) (lf 13892706439)) (node (lf 59927477723149) (lf 94567664025616) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410819158163) (lf 8264979114614571089974) (lf 120410819158163) (lf 120410819158163)) (node (lf 62129454063665) (lf 7748542319452104507412) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7822230220957885309074) (lf 1597475) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33538661720085) (lf 8264843990133075312664) (lf 33538661720085) (lf 33538661720085)) (node (lf 1843353) (lf 9150593980134220103758) (lf 1843353) (lf 1843353)) (node (lf 16577880247) (lf 7748569349845961801764) (lf 16577880247) (lf 16577880247))) (node (node (lf 121506840682645) (lf 1116982328255512604) (lf 121506840682645) (lf 121506840682645)) (node (lf 137451504287898) (lf 95667980976156) (lf 137451504287898) (lf 137451504287898)) (node (lf 12987084341976450596896) (lf 990900776048754758) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1056891) (lf 1098999266766716970) (lf 1056891) (lf 1056891)))) (node (node (node (lf 5033271307) (lf 3440943) (lf 134152767111224) (lf 5033271307)) (node (lf 466983) (lf 1008922877850550356) (lf 466983) (lf 466983)) (node (lf 61028331806795) (lf 8855446056262632734764) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846266603) (lf 738671705970737172) (lf 16846266603) (lf 16846266603))) (node (node (lf 114359947894926) (lf 3244381) (lf 1099005866386718800) (lf 114359947894926)) (node (lf 91277957943850287122137102) (lf 9297942718657935556624) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1531274456545656852) (lf 113262180548666) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 1153054011731837136) (lf 1099008061383475220) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12282159239) (lf 1008895936393117712) (lf 12282159239) (lf 12282159239)) (node (lf 1098977826827436180) (lf 9150368770466037219352) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956933029675210) (lf 76972189679628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018101) (lf 91263492030502) (lf 17249018101) (lf 17249018101))) (node (node (lf 778263) (lf 1008900885470511148) (lf 778263) (lf 778263)) (node (lf 516151) (lf 102265050841116) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 134154512121919) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 936849882931986480) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1204359) (lf 2105585) (lf 1044942872669356080) (lf 1204359)) (node (lf 1319069) (lf 1008905283517022260) (lf 1319069) (lf 1319069)) (node (lf 11953940565910645915652) (lf 8855446047466539712540) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906709733) (lf 6272640659568023879692) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887652997285959254020) (lf 3326269) (lf 990902974870536252) (lf 9887652997285959254020)) (node (lf 102815948431499) (lf 1135043458626453624) (lf 102815948431499) (lf 102815948431499)) (node (lf 1712209) (lf 8855392014166615818286) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 882786895388868628) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 15944596496403) (lf 3375473) (lf 15944596496403) (lf 15944596496403)) (node (lf 7583703057) (lf 113259361976336) (lf 7583703057) (lf 7583703057)) (node (lf 9003002017000365523092) (lf 117661971955796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 891802890870849572) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6107144219) (lf 981874339165716504) (lf 6107144219) (lf 6107144219)) (node (lf 3825655861) (lf 119856968712216) (lf 3825655861) (lf 3825655861)) (node (lf 123709890977949) (lf 101159298072624) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846315707) (lf 1098992669428416550) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483200005) (lf 3457297) (lf 134154377887792) (lf 2483200005)) (node (lf 1351717) (lf 1135014320695902262) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 7822230229749414133804) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 936825693676109836) (lf 16040927463) (lf 16040927463))) (node (node (lf 3154255887) (lf 3244363) (lf 7453376426261984362564) (lf 3154255887)) (node (lf 33538124898317) (lf 6715317483540607893520) (lf 33538124898317) (lf 33538124898317)) (node (lf 1080987069898670224) (lf 136351522422836) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040943823) (lf 936830091722719252) (lf 16040943823) (lf 16040943823))) (node (node (lf 117110136283283) (lf 3375485) (lf 117110136283283) (lf 117110136283283)) (node (lf 8929061901273753084066) (lf 8855419019271705673744) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14430150809) (lf 136354475212896) (lf 14430150809) (lf 14430150809)) (node (lf 9150688575524852891828) (lf 891802890870947876) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 33537050976269) (lf 837759151358033948) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711622809) (lf 9150593950447406153752) (lf 16711622809) (lf 16711622809)) (node (lf 778331) (lf 107758515421244) (lf 778331) (lf 778331)) (node (lf 139105067245789) (lf 134151827488810) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13355901063) (lf 3522847) (lf 1098989371698790450) (lf 13355901063)) (node (lf 127005338427527) (lf 15033720928) (lf 127005338427527) (lf 127005338427527)) (node (lf 12175328513094792527882) (lf 123156845821996) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905372803301) (lf 8117504218126684389388) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1140973581) (lf 3424597) (lf 1099008064738918470) (lf 1140973581)) (node (lf 130303739076749) (lf 8264916043329066860560) (lf 130303739076749) (lf 130303739076749)) (node (lf 8929206034056162730178) (lf 117659958689846) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225898279995991998988336) (lf 7748569341049868779540) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1237015) (lf 774708755769425936) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 6420241640352802766872) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133398278219) (lf 8855446078252865290324) (lf 51133398278219) (lf 51133398278219)) (node (lf 9150697582724241866934) (lf 1098992669294198820) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8117288054694580748428) (lf 783720904101576748) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 33539064504349) (lf 9297942725255005323292) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345474257) (lf 936859779543466058) (lf 141302345474257) (lf 141302345474257)) (node (lf 1007735) (lf 97860561813552) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11476770955) (lf 3326257) (lf 7748569360841078079544) (lf 11476770955)) (node (lf 7046832165) (lf 1080981571400237142) (lf 7046832165) (lf 7046832165)) (node (lf 43435743043599) (lf 98967723868206) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943787) (lf 8560027921910960783380) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 3408225) (lf 1099008065544224850) (lf 3422724115)) (node (lf 131403384971407) (lf 7896017190651223769104) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295916693) (lf 131953878499386) (lf 14295916693) (lf 14295916693)) (node (lf 7986896947) (lf 747687702123823140) (lf 7986896947) (lf 7986896947))) (node (node (lf 1253401) (lf 1116999919636250640) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 8855247886883911794712) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956382669815962) (lf 882786897200971796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712114361) (lf 945847186716229670) (lf 16712114361) (lf 16712114361))) (node (node (lf 1319063) (lf 878300895061114926) (lf 1319063) (lf 1319063)) (node (lf 2097336) (lf 113260167282716) (lf 2097336) (lf 2097336)) (node (lf 1990887) (lf 134156257165407) (lf 1990887) (lf 1990887)) (node (lf 1153058960071049438) (lf 1062950674377408560) (lf 1153058960071049438) (lf 1153058960071049438))))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 990900775847247920) (lf 1597579)) (node (lf 15100813465) (lf 878304194132918326) (lf 15100813465) (lf 15100813465)) (node (lf 1026937276495052932) (lf 9298239962830412316700) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 8707610877302113878028) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049483) (lf 3195205) (lf 990906273405468732) (lf 95118293049483)) (node (lf 8633913991695816810658) (lf 6641512492847125954576) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62128917192721) (lf 8855446057362144362542) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080994218402152620) (lf 1044916484390125588) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 92487031301390908245950482) (lf 123154966773776) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248672278) (lf 136353669906516) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028053) (lf 990882084149395492) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12550643867) (lf 1080953530968047640) (lf 12550643867) (lf 12550643867)) (node (lf 66524279136281) (lf 138548666662936) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218709) (lf 114355585286192) (lf 139103322218709) (lf 139103322218709)) (node (lf 9298289549712696230074) (lf 1098999266498281510) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 11074117765) (lf 3277077) (lf 1044956066809086000) (lf 11074117765)) (node (lf 99517413499013) (lf 963877535123947578) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630405) (lf 100067101294636) (lf 1630405) (lf 1630405)) (node (lf 16040911047) (lf 1062926485121531916) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301985295) (lf 3457359) (lf 8560226106682844512324) (lf 5301985295)) (node (lf 26941055082509) (lf 8264843985735028801552) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033618214931) (lf 8265096207105371308084) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040714415) (lf 1062930883168141332) (lf 16040714415) (lf 16040714415))) (node (node (lf 99516071190661) (lf 3539325) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 9150666003643397701648) (lf 1482805) (lf 1482805)) (node (lf 2040023) (lf 138555109113976) (lf 2040023) (lf 2040023)) (node (lf 8121147479) (lf 1044925280483246116) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127537679366701088780) (lf 927848736091652124) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 67624059232299) (lf 9298275989428408090648) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827035) (lf 936856481008582724) (lf 1827035) (lf 1827035)) (node (lf 141304224653533) (lf 1062942977796046890) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 139271) (lf 3309861) (lf 1098993769745367090) (lf 139271)) (node (lf 1035927981061849222) (lf 16913031292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509461643) (lf 7822347323339725979692) (lf 129206509461643) (lf 129206509461643)) (node (lf 1117024664621465828) (lf 1098993767195230220) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 44533509398541) (lf 3408215) (lf 1098999268914200650) (lf 44533509398541)) (node (lf 129753983303820) (lf 6641611572038928285712) (lf 129753983303820) (lf 129753983303820)) (node (lf 8929206034056095482002) (lf 138550679928886) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507192107217) (lf 1098992668220456980) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5838659591) (lf 878301992559493136) (lf 5838659591) (lf 5838659591)) (node (lf 134702322573461) (lf 8264916047727113371672) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357895706) (lf 9150566962934502342742) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1693419988264484920) (lf 1098999266364063780) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 990879889489035404) (lf 819749701120606252) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 68723570860061) (lf 7896017197248293535772) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 990906273606893648) (lf 876645) (lf 876645)) (node (lf 974943) (lf 990889780730806320) (lf 974943) (lf 974943)))) (node (node (node (lf 11476885643) (lf 3326259) (lf 1098992670636376120) (lf 11476885643)) (node (lf 466993) (lf 1008926176385433690) (lf 466993) (lf 466993)) (node (lf 131405666967755) (lf 100067235512366) (lf 131405666967755) (lf 131405666967755)) (node (lf 1941613) (lf 747678906030800916) (lf 1941613) (lf 1941613))) (node (node (lf 5570453523) (lf 3514795) (lf 1099008067020619880) (lf 5570453523)) (node (lf 130853629149326) (lf 6863008529720864587792) (lf 130853629149326) (lf 130853629149326)) (node (lf 134704470319301) (lf 9298140900131284402234) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 8560036937906308562980) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825410069) (lf 774708756306296856) (lf 3825410069) (lf 3825410069)) (node (lf 101717107957911) (lf 8264961083723387158552) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 990873288258060308) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712016057) (lf 801731997163995174) (lf 16712016057) (lf 16712016057))) (node (node (lf 1269903) (lf 13087653934) (lf 1269903) (lf 1269903)) (node (lf 1597507) (lf 123155772080156) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 8707529812508821061644) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 111055640952880) (lf 8658067553) (lf 8658067553)))))))
set_option maxRecDepth 524288 in
private def p37240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x237c2e581e10a3d49a6401858924ae499e10589010382213e44d884ea4cb06643c584bb0ab9498e10d8190a4c31e4c1e645cf8b6a173a92fc6b10d5e182292ec1670715496e10585890b6a200c2e5875b24b323e4495c92d1255495e2da820b0b12172a92ac0a503b9494e31e865ea3e718a48f952519dd2431c27390f2a49f100401c812923ea105a26dc70f09b549360ce809f03a9492e40486970f893e3e7428f9b09ce3e3a924d01b1d46139c81e44db8222136a923c9a300c625da922cc030b1234da921c809230248c43045241807e0b5c059523f976e018c59d523d8bf2006412f523b8a82135a435c89910d548e6023841ea46f041c26e5235834e0f42919c5bf0b82135a918c6450c821fda917c29107990c7e116831ea45b084c0c8522b858a0b3c7035229881e041c26d52278f260f3a8c0c80923010fe640683f8a44b103c26d5223a04a40b42369036a17342e485d846d21814886118863d04b544f610e83f890db44f4436521f816e0bba90ec79307a1486e0cf81daa43319f404182a2a42f1fec3d75215842e0fd2909d2131c52388c1578e529c53440c1558e28a427388471782b91c7d448e1619122a4230bf4907c6bd0d721822209c40108254836115806d051d47fe15d91fea417183420b52098086052a903cd2f1a7a15f469a4e1d850609ac70e4f719ee209c480b5205806a1062901c7010e0a0f32900c22b00e20a3a20cc611083147fe3088669080208ac0368035051e219c20c48a591e622928fec629008e092a8fdc6270e6547e601f8244849b00fc12651f78a0a1cd28fac8a71083226442051f3808e02ca8f8c5f50bee1e7a898c647226147be09081c0a2ff20648bf51ed901a1f228f5c81923d308941fd51e78d560fc418780b705d9479649c893b1231478e40683faa3c31aac34186d6a3bf16d4402849f0b99477611083fa8f9b029404f87cd00a200928e7c22f06ce473a8edc4010c2210528ecc06d22dd475e8d388070fed4756111919e8ed71dac3bd87f6851b01c41464879926621e28e9cc570d0634e28e8c22f06c2473e021824aa39b3d2430990cc9df309d41358ef8a3973c541328f70a39343c48e3c6112181471608884de86f30fbc1bc482b805e1054032882b113d470e30e80b2a38300bc20a51bf8816014c068843aa37b0df48984331804a44d4198838ea37718748dcc2d1236f00fc05951b580f2118a8d9c1a1033a118a8d8c49f09322c5a8d7c94310d946b673782651cf946ae2da85cd037e46a647b884b9276212a45ed13d1179469e3c7878d0c1146965e291a38afe31528d0c221233f031407742499e3609947ba40b3845e0922057c0af001a02ca12ec23104b9467603c8464a26308c4898519b90260ec41fe51998cf21194230801d0f2a18228cbc2651ea9465630c87750cbd464e205822101de014c063843a81e308840785191832e157a8c7c6ab061a1b628c6c6ab04a20bba248c5c301a212428c5c07908cd46263ca84cd0ae523f647f88fca30f0884077518587de094435582ef03da0dea8c1c78b03320f028c0c6af0fed45fe11283fca2fb1c3c0888338a2f703148bcc22101d1077e37f86090e8e1cda0eec1dd03ea077a415c935105545de35a86eea2eb1e4c3fb5173830245c646e8943108545be01480dd012545b640e889c8067089c01982cd047945ae3338684a2d319a415d8684a2cf10548b2c68922c32284487c925121d219e8b08866a2c71d540b9838e916722cc8b0c9331139457e37186dd0fed4576386879d0675456e10581f30b9621444a188f490bb217441fc915107d456642388ff125d455e286814ea2ab1acc37751538d6a0c028a8c3ef02b21d041bd914f8ec245364418943124d45263c8857282ab1874123414f82aa003c0a7477980ee02a23b4c7690ef21fda379c40d22911a2e31e838300aa097a343c68b0bbe1a1a376c6ed0fd61bca8a5c6670d11452633e808308c9451e76083631d5545163cd83cca287040c0808202a28308bc1b0824489231afc24851098b861afc24a4f0b85723c2a3e6c1c7039a027c101810122111f2e3e587e70f99442611880ab004a071c0e69108a24308d41af9120a27f170c248513d9286245a454c9331165207640e88a88a2b102428a513b9266219a89cc8ab116923460b482029047208c46849098c5e10a240fc81f121122ae40f88aa917322cc499890a8a2b189428a841e904f209c45c487b90f621a64928868a26f08bc126483791f61a9648f883682db05b40b880248d431a942f686a0a26b05bc0b5802482cb16fc06380c3004a133c2b985710cf211920b1c16502c60092899c791034215ca898c05904bd44be10b83fa83e307c40f3878907861ec4896c88d128624da895c357020a0ce239dc29305fd1cd639d85ef0e6944a68938e21059a3ed2893c2c1057e0aa471451259c0e3c8c15d8f04a2470b1c1568fbea24304143828338a23f06740d08466a23b1fb43f5840b081a125288dc1f903fe076a88cc2310bee0cbc13051179ff20d24792511594aa12ec52951138fce44460cf83cea137103c206909b215242bc2ab8a54a21f443c36686c9200d443e80486cf2161418e8878fe30d9e418a887c6cd0d923f82886c7ed22170144884c0550405441e020841ea20b00f40a95103859e0b1415c8e20a2030ae416282cb1e09) (ReplayFast.packedGroup 6 0x477c96a88fb03ce1a9407153018d2a182297fc0a3013a009297ec5770aea132c2d852fb8e86058429052f98f12162c3ff92f791ee24543d752d18d524b4297ace0d1c4a0aa471b52f3807a02aa978c0c301dd4bbe14882fea5db1ec4427c84f127d4bae06380eea5d306642af52e782ce0e42972d2b308ad4b8e31e825ca5c308642d185daa5bf188c12352dd834215d2075c1ff01d54b6e354827d0db14b5610592d4a5934b2436b52c78f1224ec355828b122e46bc44692c705d907c63c487b103e224dc8d782ec8fa706ac3ce85748db710b424746d58db61f4c36a52d98416115a96bc0c505fd4b568ef92d3a352070a968c0b908f14b3e0ca81c2a59b01e405852cb8f2215d2964d2c10b9d4b1e0f383c2a58b065c3c384bb0ab94b0e35486d8a58323f449052bf8d6a0bfa95ec6bf05fd4aee35682eea573208c45152b78f0e157295ac6a90da14ace3d892b1922a23da957c2711e414ab624b845690d721ac42b529d80864a0630e824aa4cb056c0c05243920623d291dc82911e948ae21d844ea43f085c1fe520b8c2e197a491c1f3120d20ee07186d71076248a8f0c6b30925476630b9252a3971acc37451c18f0e23b28d5c58b2551466648e86d6a3231ad417e518d912624028c2c1110e1e0cea8c0c00b002e054a8b3c23124851f3601e87cc82cb03040b2515b881e48ea8a8c5b522b53be620091669c5308c494e41e18e7e07824a5c20b235520ae200882a92930c348c2494784624a024a2c2c31c51250e77c91ca8b97200c2e5493b8ffa478249cc30d231924d61cf9150926716dc932492d805e482a3c7c78f23012496165922a923f0fc490f441988021062484c40123810a36335828c91ff0aec8ec48f3902e1bba476c5b72321226e20189088b9b10348cc42ed87e20bb2147c22b051d115e2da85cc884b100c212442b880610aa1bdc3ef06f50bbe1f882ee86ef101422b437587de0dda178c3ef06e90bae1f882f0847b0fc41754227844e08f2190c22d064110562008414898b101c26244278806109a214c4030851130620384c08993101c26444c3880e130a2afc5b70abd11e62dd847890a7226c42948939136224a445c89b111521d644d887490cb226c43248499136212241dc89b107507ce47f81f291b323fc46c484d91fe2132460c8ff1181226647f88ec907323fc41c484791fe211a004c8990011225e44c889690ef226443b486191322182419c899106520b644c882c90ff226443f482591e62092469c8f311a5247648f891c917f247c45f4871923e21c246bc92d11ad238649688e0922b24ec49c48e9927623a2440c93b1101240e4a189029053250c41448e79286239a46ec94311b922364a1888c9107250c44148f1922a23c2477c92511dd231e49288c6916f249445b4831924a20c2462c935118917a649985e8903724cc40d48cb9266232a3f2c94b0fc925064a287e4920f25243f24905928e1f92481c9410fc917a648185e890af241c2f44855920a17a20f9c85503e5214e42b81f290a3214c0f9482990a207ca004c82900112096412800890432084004481b90360022955c20b0b6a173447b893b12721e243d74511808a144420f43c587da0f121e0c3ed07810f0e1f683c28abb16dc2ae451f8b72147a290c5b90a4111ee2dd847a88ab101422a4459880a1162229c40508a5131e20384c6a55316d42e545c78b6a171a2e4c5b50b9149fe204927ea29316fc8a451078812441a91cc409247148de2079236a27b0ecc89e51bd8c8e46f2126c22f049947e611791f8a3bf08448ef52018cd648028d9c40d236546d620691b4a38b1c3c8e2518b881a462a019c6130065457611a915ca3070fb48c14155845e05528cec40d233946262df9188a2671674899514180864502125c22f049509161178244848f08bc12344958b86125214ec23305390a8611982a0853f08cc14f527d881a441a2b7c5bf0add107e204841e88d310342344463881a118a230c40d08c144ae11a912a891f170c247448d8b861232249c5c30925135e20784d684bf08c412f425b8462096a130c23104c10a8e11982a2866b08d419a4339846a0ce226fc40f09bd136620784d884b308c412c452f8b8214ba19ec23506790cde11a8336867708d419d42a584660a9221dc40b08751196206846488cf103423344dd881e13722bbc5bf0aed15ce2df85728ae316fc2b845758b7e15d288fc40d223d176e2de85daa483102c93e523d8c464902919c40f2465486611992188c0f181c91e51cf8c4e473a8fec22f23f94a9e10b91e2a2fb08d48be468b84621a2a28ac0450a294a9630c8732a547111c07852a181de014412e529f830223e4422c92d10894a7612c825f0c820bfa94dc039082d4a660959297a3ea105a94ac6190cbe4a4e2fb873291c723fc4714885925a2212948c6b50dd54a3e14883caa51b086c077528b833e0752944c25904b6002c2f5824a9c3f06dc70f52878a0e053a942c21d07f54a0e0ea81a10b4d4a06028927904b949fe310841e85f31fdc17c8202a4fb0164323843aa4f708d43c9878d067949e606680c9004949de8d49256882f100420b5275802617c405952738bf2006412e527182ce0e3a937ce9d200a06dc71d44db881e136a936c22f0c7a470c005825ea4d706540e041e1900616e493284bb11ce23a44a1893b11ea)) (q (ReplayFast.packedGroup 6 0x80c12f8193002e468419e849706de04544a5542785a20b54a0f53f3977e4bb45c64b63a84606bc11080c522f601dca0a941d07520ecc9f88d1526aa4d2ca0886a1035e509c32693f316c60c4c80454118c7a5042a13c1af00ee507c058824323714fde03b82a327ee17b43269425a372494ca0f5423a83a0ea41d9822127e234549aa80c522f650549a583fb173e0884a118b4aa7670eec1ee93b30545508e03b80c50142029435093730342067c0e582a327ee17b48dc925328464fe45ad5423a83e19345b08b8b17620f742be90aca83f411413a8f60a83b08841fa540184f23c82958d2b10f654fc61da93c390260ff268ad4011a2a45ec144808727e2029498a8c032786083c67c9397832a0f7c9cb52ed87be4bb29facf2304fa41129f8d41d27ea4fc49aa94011a2a083c2e28221018a45eca0a934b07ea0ea49e28077283e3074189942181621a84005803f1e46097c13e863d2089507e3ff8077010e0f9c956800b007e097c3508f410c7a09f485852ad84420fec06293730326070c42588f7255a4682a0ed40118b54fd69aa94011a2a05dc11080c522f601dca0a934b014248541fd83a926e606840cf91a1092e4fd42be8d30a7e34d54a008d1527e234ea9cbd39726255006110940107e9506ea0d8f3304ea3fd2a0dc28304fa3c42a0cc8f911f624ac48e94190ec150061109333018a50541d483951a2a1ffc107824f2342125c2e788f9110a502c66d820f0ffe173c47c892b280150663ee86d0a80319343b153738c0e1fb43f3910d0406097c9b994009a2b506468a488b8b9e502c4458900a83308843fc83fa9a2b08840629415049e3454a0bc3a907e9505618094138fd60fea68ac0c504420fec3f58301282a44c49f2881326664d2c69f94131a2a126469e541584420fec409934b2829504e10785cf11f22214a095415892e083c2e788f9110a34fca09d40b19bd504612f800b0161503e03b80b099d324d4674540d8b0a160c6ac52d38416065c2bf92d32551502e1cf81590e820dea8e9d1d31a69502627d8576a6e708cc14d9373079d501e3268934a5871934961540582e614ba5aac57d16a9500e39f875ca80317d415153ff83360752085c10f0216080a9fecb9f0b162d2a9fdc14703a94fe63418b9aa7ef2eec5df8b63171a1a0c18983dd20114fd662d8d3b19f22e7469f86830f120f7410792e4a7e72d4c5df83e716c54fc63418c5aa67b31c411087a107ce4ccc6b3868326794fbe005801501614fb60cf8202a7d7165c2ed5367819e1acc9b353e9833e0f429f3c4991a254f9635f80d109254f8e7898e2f05663ea29d4c16127514f8603b93df8ce60a82974c78b25d14f6e9ed8b22a7bb067c91353db9a6e127c69d53d98e0a1cda9ebc5a30432486a9eac311011a381a9cbd39703854cfe24f88050b124cfa9e9c0b90412126c98e8837906e038a41dc805042220ea9e8c0cd04a60c0291dc5b502b648ec2e753cf8c3e1cca9d5c6bf27554f362218494a7971e1c3d853c9861e1b5a9e3d39703814f1669b93c38b16300a8aec33b22ba1c3c2b953c18fde45741c748bf917e23ea9dcc16127714efe0828334a77b161c8cc53bba5ee4aa29dcc5b907da1d0c18e8379276f222c3f253b589be145a9d9c673201107c614581f0a5cb1ffc97253b18602094c1dc53afa4f20c029d6c40f081a15c29d5c0d106014ea63a18378a74f124490c92bca74b005c0a553a382423ba29d0c1610e86248a9cfc1a504054e762ba939b83fe44fa9ccc84f03854e5e4268890a5db06543c492ed03854e564228850a72706340a751998d060c5424f87ff23be4acc47d87d923314e3e01e8778a55700f4054455f8b164aaa1e1c3c3271e157a9c8c3ed111a20a41e0815706360e3a9c7c89911214e360ff8574a57b034495e538b81264e2641988a6903f207c44f5387826a154a987c219261d4e1640c85daa707010493f53818f360a641e8537fa5624aa29bec1ff01dd4dee34b86eea6f310c424753778b7e068410153758342165c0ed5373821200929b8c1ab079d4dbe2f685fd0e6d4db63138246a6d74d543505369816a20a29abc29726ad4d9e2188492a6cb0ebc8bf53638172038a9b0c6270e6d20ee35480b910754d7e81a82cb1e354b8640592e0a6bb202434b9176a633010c1255315a6320a441fd81f503f24c529adc1f907f54d6646e88f50b9d4d5e1968024a6ab205c8ee5353852248729a8c11503014c460ca9310a69f1aac49c886d0dad4d360cd819d00494c461ef9310a69708848f153498342076a9a3c19f24394d160cd813503b14d0e3f487ef0f914d064198912a67f4c5c8ef533d8d42402299dc74d0fed11e63568478a6731e5c1e793378e121fda99ac2172667205c1fd53318d5a0bb2997d2a70d414cb610b921aa657010c89b53298fd60c02993c67b05494c963cd83d0a64702dc355883aa6430a4497781ff24394c7e104931d25f30f7c97c531d8b161ffc22b531b901a4a1298cc2910fce1fac1e881ff25dd4c5e47d891d11ea46bc18b86ab231e09c448f5315a5de1fc41e85313832a4c463c483c2a61f20542ed530d8ce60a7a712c2bf1c4923462e088d0a617205c3785309827204bc01252b3900a4acc8ef530785f60c0435c82a2a60b21844534835a35e20d2981c58b03cd4b563ce857683cf082c24f8315011a) (q (ReplayFast.packedGroup 6 0x147428d847708ea248aa7bc015015153d607c94f3a52e0492a78c5050f8902f624c8b9a817702ec05e881aa9df24ac3b04bb38c4e09325a6cb4d29de2ebc2c58bb2a9df15fc2c28bb8a66302fc99851c5a38a145aa3ec04328f953b6a738456a9d71d0466b54e9900a127c8ef94e7a5821b62a72c83110414c6631193188fdb1fb40fd83faa9c7041490452338e0648caa70c10709b1471620791c4982319c423047b38ffe1eca604cc110afa3022a6fc79d03560f42a46c6670c225232a6ed2592551536e10e83b707f953662558492a9af16d42c385cb16ab49643ae4b4d969a2d545a75175901245d2a3fc10b28fd03ae0fa80eaa9ab18f4a57548780de521a469c5e7098d21f6469887ca9a71fcc37454d18f2215baa67c6730d3d53362fb825ea99719c423254c98542531e2fa825ca98b19f423354c385063c92a60c0db209152fe06e8098a97b01bc04954bb831e061c10154b98b4e06842d854b78b4e16c4a5ac1a10aed52ce037866706ed52c6317804d0851483633482bb241952be1be825ea95b1e4c3e254ab86fa0ce2a54c72b0f8950163aa9404a94f00ec11354a5852e069c1e5549b81fe0d0c190949b044d4f661af93d8a947006c05854a18ac248daa4fc903124e1d82a4ec01b0159526e43c8858a93303fc37e84c6a89f513c4834cff8eee1cda5fac7770e6921fe67f8d050afe2fd242bc32110fe215a44ac32110f22252a4bc507272552562f685fd0e61524e40d883ca9230054056548f801e006c055548d882e4584342548b8aee16b2a44c6690d120f7c90054878aae1162472c85311ca2d8aa18c3bd286144e689c8376a90b1c0c91254838bfa0a92a40c2e305b219cc152547f89ea4892a3ec62706ce44daa3dc5f50d4551e600580b2a8ef221442854758bea1a6aa39c5d1096d51c607f881aa8df187c39885fd0d3551b60ad940322b345640c0546b861e4f24436891ea8d319c48ce54678c3e1f0439854658ac2135aa31c5fd0e65023e417808ea8c3002c00b8150a8bf0cdc19a85f728bb005c130545b80ee0a92a2cc2db0159515e0368092a8ab19f404182a4a8a719ac1bb5451a44a003c20f544f8b7602fc0f9544d8ce2462aa25c0150155512616d80b0a88f18bc21254458ac2462aa21c0710cd61162a20c06f012d50e63129438a87f22244238180a87b140c93f543b8e061cc2a1cc50f220d50de088870f067950d6338869aa867186c88354318002000c147887b064150be3828336a85b188c16b824c9df3184477c542b877a19a4906485b9062216aa14c6190e6d44160e99104a84f1f0439a542580ee0a72a11c62f0857013421554218a4648a2a0ac10702a150463819236a80f189c12553c98d564f229fcc3ed0f12240a9fbc23304620bf299bc70d266d1ec63c487b08e77009493c873aa7e71c5c394920ea777206c41e812888f302fc23c53b38fd21fcc37553978e7e056c29052f78afa1e1c3ff820b263a0f9497b5385843a0fd29b9c73f02b6200c10781811086211442388dd11f224bc29085cf0ec2108424b864b089d4d8e0d5879d0ae54cf63ff93baa62703040618024a56b06543c483c0a55b08949c24d6b8ea60e4a681c7ff0afa115a680c21109364d8a67ec74302c20dea674c301199f1fac8974c4d87ce0a2c9894beb87ce0f7c6264b5f844203145af941305fd2e262c581c296c7056c39f851e96bf08849f8917b269603141449415049e4d545b18b5f014a4c548f583fb07ea1fe41d983a91712359c6b48c171a022ed45f58ce4971334dc5c48bff19ea33645cc8beb87be4c4ca05888f910a223a5c4cce917712d7e5af8b6326aa4d2c8f591d296bf4d545b18b5f23d634d25afd34b22f62d8c5af80a5262a47ac11083fb0ff20fd41d980c5282a0ea416882d527e2093c8d08d1517122fac1ef8bb919d235aa5c4c4971712333c681940b0c9a12b44438cfd123a4ad25f5cbeb169e501c60c4d159e8209d48044b5f84422d7c1d983f496bf47ac956941d07522d8c11080c522f601dca0a93f116be31c418983fb267a4ecc60c8d151a052d7e8bd822127e201dc062941526aa2d7c95687fd283a0ea41fd87ed0c9a4dcc15193f316c6093c9a586a1272d4fce06282210d164fb4a0853978c9a4114189893518854dce2f6867328494ab611083f516be2d8c11093f1018a5054127934b075247ac1fd8d6b0ff233a63268ce896bf2d8c9a58b5f23d62ee25afc221282e08849f89355018a45ec03b941526962d7c95682a30ce64fda956cb63044203148bd8077282a47ac1fd8b4f1a2b02840cf937296bf2d8c11093f1018a45ec03b9415035e50448f58bb716be193418983e7200d2d8e110941d07664fc468a934b16c64ab49cb8b9f0d062d6a9cbd423041606bca0e83b304424fc468a917b0512021c9a5931527fa2e7c9cb8b86a55b508c105941d076608849f88d1526aa0a248bd808726962ef42c592ad262a4e5c5c552ada83a0ecc11093f126aa34549a58bbd27f22d825b1d423041606bca0e83a9076608849f88d1526aa03148bd8077282a0bd4043934b16c62eec5de88030b164bb45c592ef28222d841f392ad007e1a84a10941f04ee3d025b1d423041606bc11080c522f65054a0e83a907664fc468a9355010e4d2c40283fb0fda2d8c168931527fa4fcc326942724a61a2c31e91950bde) (ReplayFast.packedGroup 6 0x579e08d8ec0abcb44bc057557f862655fa563caeb158e2b641858c2e8abf1ffc2af55e3a48246fc17d55e180aa097aaedc28304d63e0aaecd5d92bb5577e03c80ac95d70c4c57555dd80b20972adfc0552b7d576e78682ad1c2556ee06495baabb30b1c1578e04ab9f1d04ae755d7841e57563a094d695d70c441828aeaaba72aac1838b6caba30e4c1dc55cf96aa173a76ec92b0eb93b6e76e8edaab9b0c741bc4edd8d9e1b347754edb9dba1b2c76d4353823e0d4aae5c7fb0eb957263a081591245571e401820f0b9d53de00594f6ab8b0c5c56b55c3862e2b4a563c30d062e2b1aae0d161083156fe1c1825ea3ab12cc8ea55bd862e2a6aaddc07705f556e694f85ceab6f173c08f929eab6b0c5c56d5173a2e61482ad9c54d18dd56c60828338ab5f450c0a555ad8b4a02baad5c20101d155f611083fca4871e2c921557982364dca82dc4b7063a416aa77c5a1096d31d600d80a897d70c5c3268ada97931fac141957d07ee1fc43f594ef0c32189c79f82c52af20fec897821d03ea2f245f58c750e521cac633814f1876048473b4beb97d60f941e7835918752f1e08f8bc6ab0b11fc3795579a9de55e430c86271e7e0b143f595ad0e521cac9a583fb225e0874057814f1c2239dc0db957f862e2ac2abcc6270c323cfc3d082c50fd60fec89781f5044202bc7088f3f0fe2036cabf826b07a2561477f54ef8fe21fac3e295792b5e56aa04cc7410ec1025647c874129dd000604c8001012956be16287f10fd60fec89781f5044202bc70a80db2afe09ac1e895851e0556aeabc8f3f2b56564c3f583fb225e088405755ada3ba2b72ad5d5ab18b1318e24d8c62ab571b342268f3aaaf31fc43f587c52af1560e92c85ceaaf31874abc82c5216555e630e87eb2b5655e4ac18fa384d63e8aad5c61d216556a60318ad8ab4709ac7c34add862e2b72abec2832b4655f4acf55a38c32189c7b055a18da21d84acac92b123555f614195a12b2a0aacabe8f0d2b0a569aabec2ab058617b430e8e671fa255f4aa755958fe21fac3e282832b425654ad095a32b4f09ac78055a591f6247436855a38fe21facac283fb03ea0f44abc55958fe21fac3e2861d2b2a09ac7d055958fd65652ad0d0b10c3a3d02acfc7eb07ed5676062821501dd566e03b80acab3307d40ff80e8ab2f08540ea5595aaf2560e2f785ed0fe25614ac183d106fa0d540868338ab27564c16282c31c25564e70482c71e8156162f685eb2b0956461aa83ceab1f0854074557d8fe21fac8fc83552af956360fa83faab1744bc5e455899206561e493875cab0b0bd412e80150541560e3f883cd079e0bd4ac0c07f054155e61fd912f2af20c5c110957f95622b341ef8adcaafb0fecabdc1f5079d55e65e48beb18e9526e2f785eb06fa52bc00b833c8f9b08c43e6416583fe059242bc40710ad51fe37e949aa46748cca3f473ba7ee1cea91dc20f24754ec606693b0a6470c3c99143318c060cc2a6bc7fb29ad52fe01494bea8d71aaca35483b893a20ea5c4c20b17114b1e1ee92c6a74716349d1455f87b2157aab9c30b2ae523be10588ee906f084441b54ff8c2a53fa94dc60d2535452e308914aa8570ae4a15540d8afe5032981c3e726054b162c192c4a51308bc94445cb8b6a172a49dc309127524e61f88938926b200c49a55758c2a55d2abbc81707f9536635994d8a56b0f7c95a542189ee50829f5c21927d54dd610c9374a63b082c98e520588024812496c40112590a36115828ca8230e743a08948a7c30b549f053678a02504289ec4ab26cd44ce406913c8b7f16fc899557580761052ab9c30512ad55c63068908aadf185427494feaadb1584233556ba286054aab4c6370c721fdaab3c70506b21cdaab0c59b2ac10de63a08378aacb0a44a6f556380ee01cc17f556189965572aafc01b001e039c0e880aaaabb06842b9555b8fe61fc4388925e80a7014c101540184fe0a14a005055842a030c1014ecda0aa0d1c7664995a66e0cea2e1c5c3018e080a4c9c2310816191c8d348ef8afe4aa2467c993132a18222c8c59111de233aaaccb53023e303aaabcca1016e2ceaaaac6b70c1120de18780b7093e20dc8ef55538e0a1cc2aa8c0810ad2119aa7fc03b29fd553e03b82a2aa9b200c105857f255223e44958762a73f16fc9cf54db9026536aaa5c20b038155264019402a6b3200c107935916c5551e2be8b9eaa8b0b54056554386b20ce2605c7050e6530266048c0aaa83189c1b18246aa7f500ca9ec8dd124d521e31392d386c6092a469c80325a5155e2ab88d3290d54ee313836319fd54e60828152aa6f189488355358bfa17bc351553380ee0a82a98c5070b5148ce27a923290af03fc37e8856903f207c20a552f8036052aa96c37d04b148e63149238809f11b4027552b8f4216aaa94c7411205549e33982a2aa4b140c2d45523820a0ceaa90c04524fd547e454889d0829547601a80972a3720cc4538414aa3319cc34e5517a5821b5aa8ac5572931544e382810506be0ceaa53c615294d54464958904aa1f1c1467f404f809e18d4214550d841e542e40192a92a1349643b0550782b6083c3ff929f2551541633388cf104622dc451845900021062a81c6670aae114aa3dc5eb28f554066598bdb0afe32c2a7fc417260a529aa7ec3af07f953ee041867d08d153e6382833a8a3b)))) (q (q (ReplayFast.packedGroup 6 0x2ac461789590a922b4a4acc7eb07ee2ac43b18c2502b2083c1ca83b51862047c0c08843110623741ca89d912b218143018ab10ec62b443bb853f15aa1d0c9d4968f0a3d30be3b189d912b21ac455887eb0fe60ec4b4487050cba1e024eccab10aa227642a48ab096c309d477d49d9ac222d8463396950ec658446178ab10fd655f41ca83b5076230ec62282512b66056408f820f0302210c422888311f20dec3e889d8ad2b1d8c563514da29a0262b49c7c10d453096612830b159504c60988190ab1724ac3af4c2ba9be16a24ecd2572b15275e2fb85fd0d81256656886af0d6225643b189d913ad2b5656a830b1855213e0e0884f242d2ac68f58ab0ad2305643a0964c93af1ac4357876315a225644eb925ead1f12e418d955aad1b16648c4568b8fe21fac3e3537186524dc2b3dd1b701e1459e3f887f50fe6497c8b38233046a59eab44c38f071a05bc12e5687879a5606ac083ce956357ac55856798ffe046cb3c5685840203bab41c15b2729098e73d82631d095a062c5962f11f24aa2b3dd67b072559763f5958d2cb9276618589d893af0c2c4eb565d8d5e1fc41e783d1046a0ca4150801f24bd2ac63f5912f0fd62ac41fb4c298b1a59725e0c4430a5d2b4e5698c2895631d8c5e08c2d158e1acc55883952c8a082cb2488f912560a0c3af567f8ff6082cb35567d845a215a8f7c19507ae47bab3dc1fd07a5535e10794d6acf3162caf45677807a052ab3ac66d0d3959ce0cf8323079d59c61188235071959be33b9532acdb49643af566b87ca59aaaf4c207255223e447b8845109657a40c0566b8b16598eb3192a8acd324dc3d7494191d2250231bc6370cbd58b62c693c7a56a0f7c0ca93c6ac2357acb0856238cda1a7aaaac6bb2aa958463b186c3158d573e19483ceab8b0e548bf55a982e656a4a0255c38026007c058555d899a5572adac11f2c9956a63878392aaff00f40a6529f8fe21fac3e2525b846a103c38786089e9725fc4c0860898e70c941c74add8e8605843f887f311c2221456e4beb841e5924b1788f8978f083c08e929f24ad2d7619783ce968b2f1c5ac8b5d02422d1256ec51f275212e418d87108ec71fac8ee86b50ec62b742a795b495bb1fac10e83fd075e0e5435a94db0d7e571456e854b2b852b76639880315ba2b64ad48c4495bb31cc401831717d62b2c04c8741125e496c47e957f1e964a9c2c38adcab530844ae74763a3d656a23afc7630fa21d7aad4d5a90a92588aad4c6b50d7a2b44ad4865f0fd656f63bf83f692b325644ab8608ab6f1cfc3b055a98d6a56f4ada95c32c4614fcad486bf0d6a57143f5831715aa056cb348805041e1fac3f9962d0f0258441ca95b6acd31ddc1fb56238d6a56f4ada820f0d7e571463988032c9223e449583a72b522fac3b1562195a21a7aae2d623062e5882aded5bd16c156d6ae28c6e98e756d463955c3ab86319ab33c1a109b95996188830515d9598e47c88f7125624543ae87d7242d2b4e1858ad2ac8b5914567566180f60a82b2fc57703fa14bab20c20f02b25902b2ec7af109e0702b2dc54919154dfe9bf87b0a56313c42bb4ad195a24d549585659832a5722b2bc44f0a66464ab2ac28304d609d477f55d98c52189c8665127a24e5762b29c4b10dd959462ce92dcac9f046cb26d1590eb9592e646849b191158de08d9636ac93200c2e75647a66a02bab22c49b189d590e00d801701a5590694f85c8ac7305cc1c952b195a21ad49589638ac6758cc567563f8aea58f62bb84f10b6158e6b1c8aceac7709d473b563995a21ad4b19563787ca0712b19c30b184d58a6188830515bd4ac6188830515c930b656b830b18591ece10387fb0b164dfc3d94b5795360c2c5ab4c3195920c2c6114bc195b60c2c6184ab195620c2c5e04bc990064ac2568cad10fd64a12568d63315a22d845e4962916be0c145b6562986222aaa5e4c7eb23ba2f22ae9c4b325592f26568963316ee2d845e495d30d7e47ac5d28aab16c22ed424d86a1254e58a45a855bd862656f2b1ac1610a3d4ac62c5931d07ca4ac2b19c7eb23ba0c4c56887eb250a56f2568d1eb15a12f8eb1a963317c558d608d811d198158ce08f8c0cac6339ec15f8e00978f58c45e38bc2ac63046c08e8c36ac5f24ac1418098ac5b1fac3f983b50f0158ae3f583a907ed2b46af58ac715a257acb128c58ac530f8404680af096e393a688c49b1a212b4635f8ad0a4cf499c22b5627893e5882b08c31715912b46af58bc90cfe1a9c189831715ae2b441419610ac4b0c44590562398c62b62b10c49915a1587e14182751ec558763269610ac374d2c35055118f0e5442b0cc3ef0e864edc67e561782ee046caac56158ffe161c9545613842a170ab08c4992b4b083cad2560f8646489ab06c2751e8958161419604ac1707f41c9560982b20de2967c20b07b64b3ab03c5750ade0694912560584ea3d4a445c8031115580e48a89289117083c4455601900a173aaffc15903013d2e40285c69d9b3b347a555fd9d1e0aa473d55a190025682afdc03b082d57e68a18174abef1d041cf8760ab4b2014ad285ceabeb031c256928cabe710b43605395a72a0602842c7a9210957c60d581a309b957be9538734abdb1fc43f587c8a29f453c67e55eb8fd64772a54c7f10fd652a25e4c275179157a60f281c0838b162c98e91a90389) (q (ReplayFast.packedGroup 6 0x3d6473d56558c4602caad0cea309d2406a489c83312261a1a633c7410c9a5682435cc6704fa09947ce46418c82096a146c66b10d60a32a8bc8052a2d4abeb2a92aeae3b13e491c571ba80a154ab8cc4f3083d5c5e7fa82711ed95c5630e8636ae27449415a9128a32f09f47914f95a32e3e52780cf011f4209947b04f0184fa3c02a29c07128a55c4616482b11c2d5c3e0b98552ae1b08841fc570b8c42588a633cf5b04e23bf262fcc6718ca126462f57099a3a346c24c8d08ae0f058c931548d805e5232780cf0104e23d82927c0f909ce493a982d4a7260a55d2799c37106fa0dba77fcf33050a09bc13c8efe9f07005c12f4f339f063bd41388f329f0709f41328f82ae0b18443068f60a193183c309861521915c0e320825cae0313dcb4256ff8d3252a2839d07309ce42027acc4e71eb15bf62978552adf700f427e9684a55f5bec9578ef2adf709f41328f7aa947003ca514f879f0e3cfc1388ef69f0f099413e8f86adef1cacb7b56f98fe21fac3e294a92def1c6492f56f58d6e462caac56f38b3e176a77dd6f304e209f477d56f39ea609947c956f1802e13727c8c04d00963e427b9c04d00963dcab55c70f2d555ba630891cca2034404b7456ef9f560ad478a56ed9e2e0ad47d65101a2023ed41588f22add73ea415d9008a2070adc8818fb4add33ea480482b51e255b9e40294e6adcb15fc68c56e3823a081cb70c39f2d21136608584d8adbf004400e80b0aa97065c2bf954a985f1fc43f98c2e86eb1d041ba56dd86f621c411e52c9900a4b22a8bd5170b915656aca86d2adb71c843c056d9867a0dbab59c29105b54f1635e93c50e325aca9e2c7f10fd61f14a548719241d463698e918d2621356e9e292451ab5133e0d284cea7cf115c9f38d3aadaf13342d855f38c7e57cab6ac5032471560e40195832a915b4e33a847f08c10f063fa8677054a5a5c03d820286f30de40f283c0ada3161c99e56cf846608bc16c56cd83ea0ff2b65c17910514e469c888f4ad93051c0ee51ab8ff646aab63c3a52cf12f5e5eb9310992b10b42974887817202dc64a487190e2221ab62c07705b5213e1f2884e9a0b0f9468256c383ee0fea976c67f25d95b0636786cd21fd5afe87885d121f95af61a78edead77249cae556b98cda1a6ab5bc7412b9559261089648ad6b1fc43f582d70f895ace33696b18d321822b57c9150f5558ae3f8962b0d2e52a492f4ad390062b4ab56d48f2ced5aae08884dcad5304ec9164c978646325c1e744398872016ab53c2db07f601dc0fa9664ad4b004400e80aaad4710c402d544b8016512ab50c1db0a0e0752b4fc13303a9597e3f887f32cbd0bae05f82eaad3b0c749e3569b87a20cea9bfc58b26fd5a6630f869aad2f01fcb2e50f98d9a43e2b4ad3c51a7d5a3e82e83431ead5a16083814c979b0fb45e642f182b20bc2af4c11b2bd15a0631f843aa143428c36590a0899f133c2bb56718e0a0ce2aacc0c7091d2ea65d49558899f15d426785b0acd7030c02d56658fe20f3cb2e5663874a59fab2ec6770549596610a80a501d158c640295e8ab5707dcad55617868a412a5d4d61702422ea2b15c719249558a60fb9684ac4b0b7cb08c3cf0549071610581c497b357545ec55fd8b0a34b2921c7f10fea1fac92155d78cea1192adac5ad0a2d56ce38291faab3f01d40398202ab0f4a9c0574a098fd64a1450453a98cee0a829bec44f0a8210ea921d23104c104c60b181310049448e0b08ad499470cec1c94c9983ea4df264bc1fd071d2826af58a08990f1cb43e34c81801a0a8263dc01b029931ce28284f12ab52b8610783a515c130b61cf912296af04742c687ff2bd128263b1830516ae282454e83110ec52f5e89687b094132d5c3b18a092cc92f4e08d82070ff65a42504d1eb14112f362da924311dd213e3c38585032e213a504c763060a2822573c57d19612b86401966295ab15fc0cb915094132d5c504934b0ec60c445724a098fd6477450483952b3d282656a8b570ec61fac5048ae115ce4cd46394ae7a25e2f52570cbcd0ec62b443538207158e1acc573965d15c22ba46518c951902321c3fd87890b7602e41f7965895c3200c103831115de5a045704ae7991a081c5734bcd979a1fac8978c730ec52f36103962b179a328c63d87fb023651b42998c98979b58ac103876315cf200cb14966b06222bba504cad516ae1d8c3f58a0915ce30b464b912f15662f5c5e68bd30422575264bd33517a130b664f8ca7192e575c6414ae795ce30b46519123190128265ab87630fd628248978c7386222aca504cad516ae1d8c56887eb0fe606bc103958715ce04749d4965d07520ff4b3881f718e60e3c92f831b13f658b450453a98e6a053c5ab876315a2091c9d495fd27c258c2573c31115cd561e64f8c97185b200c1078589185a047492b8bc7058623dc0f2884b037d55760ad873f2a130e94ada51598e7e056c8ac8760a2471fec89153a9829e1cd473d82c11ddd49a63418cb8a247081c08e9690a223448c9094edd89a25012616cbc703ca30b2622c329222130c62cd955c985f1c643884b578fd647745ab4c2d823a49a2612c7411db92d5e3b186b52c4a2b56189876295a7592439f9508956315e428b49d986f2220cac34763956215443b1935513b125661288cfc8ec72ac43b189590a9a30b24acc76316ae) (ReplayFast.packedGroup 6 0x78c0f787d50b722e54ae2c11d2b8a5932bdbc3a922fd5ed62dc8bfa9bdb122cbd24c9da266154a5d7c1ab0f3a0f3a2dfcded09ce3712295c5b90a5616d42458d248a57122c2dc854d1a51122e2da85b70b7e122c29c80c7166a15042db85b500c62eba245c5390916125c2df971f0a56123422d840d0ea216cc2208701193914ae3f7852b2f595c7e10085b3092e1fdc216852f0ad61232245c7f30b7e0804245852f08821c0c20785392e3d5ece1ca83fcae3f1adc35d8c9d888216d424b86db94ae5c7a2dfc4410fbe1f6c0f187d50b6a125c64e86db0a72150429f842d091e5364249840d08b6117452b8b991a6e16fc381971faf6218222dfca570fe61034a02971f0a5e33642bc856903ee05b41cf96910eba045408e892917fe24542df8d390f56474c05381d494fb07dc0ea49498be6181439846db892e1b6c4a484410b6e16d424b840d0a7210b453e84932aaa5ec63128619089d358630c8730993b1aec21b8492929311043ef85b70faa16d424b87030a72150429f842d175e358c9f294d9280a32746b08ce3073e1d7449391af11062522a8fc40d0c3e547abd7c1a500495eb60ff84870aed5eae3f5935aaf53123424787f32f4f080429757a58b7216d469257a38f2215dab16c11d2c594e36246848f0fe24e329cdc56f0ae21fc49cd52d583564b52bd0c7950f321822bcfc0c709255e462dd85b92f215e763f984850a5d5e6e2da8d1aaf330044010814c98f7003463d5793808201e4055578f8cde19c42b7551f8ce218226c4c27d1b11369e2da8da71b21115601a951f08a952861418d9aa88f14e421d4df78bea1a7a6fac8c51169375600b814c9b8f04140a84da78a72346a6c8c5b91a2e16e42da85451a4911562dd85b708a935c627e9236918713f4a50461b903a109a251c07300f244fa220c4a3088117762dd85b70cce114a220c4410c3637d2251c4411bea230c40e88c91baa177421f8dc6888316ec2da8441115a231cbc784a2888317746e385bb0b721102464c5bb0b72511a30dc5b50b76369a2eec61b1b0a00e42dd85b90b6a2324aba91db082a36446fb85dd0c1a37d42228dd5247a10946b888ad01ba231c25148c98b7616e42da889d113e207446284a1119237d4222979288ab01bc22a57958072139c20992b9a5725dce2db85b901f2130a220c4412f25369e25088c98d9e369a30dc8c91b8e01142dd85b52ee637dcbca841f0c3637d436484a1118620742dc843f28463752bcbc81d28455e56464850b1b8d5e4e6ea9791809a109abb9c8c91b8e365628595209193369c4648d910b7616d4aba8d95113e231418b84a29b2b16ec2da977291932324486cdf50506369a464c8c91ae2010c6d391c30b7616d415382d105ae36546fb86690d9a1844342890d094123260218da701be00d42dd85b5094623244628833113e476c6fb9655054e0b4ca2b8d94af1f03846d3578d8dfa0c7abc5c80d07ed5e2616993deaf0f199c22c5785808e18a489b5783900a115a23cc0bf08f10a36115828caf03515489f409984a20264143886512614c063479300a98b020ca62577f902a1acc2ed81f909255276007949ca217442c13057758d6a454cbba82fcaefb4cdc19b577b819a097a064c0150192097c8a947078e161c1c3fb57798e9a1fdc385852eaeef532c37980c905fd5dd606482a2aee755d4bb584a0aee318f412f576f840e0824551512d8ff61e24988912d0f5d5db6253976b918e2282380c7010dfe1fdabb4c7870b021eaabb3c135028a49e2bb2c3cf02261e743cb84d6a57702fc95d57638d5a094448f5171823a06048b8851e8e8b1d1c3a28608ad631a44b58557d90260ed490f465b902655f232ac6550cb55b6e40683b52db55d860218244aeaf2014bab575f88ba125232dc65b234d5d7621693e4aeb7193440080b7231e21b449c57599002127cbab88f911f624ac48e875b0fba1b62babc211093e173a26ac4d50aed5d5632187f6ae57206489744798d5a11e4b9582eeac07160425d90f28f5b580c3d6575382ce064242ec85d02455d46808903109d23a62ba7c6ab12055d3687a90caae9717f48955749ab42410aba3c4e920255d162f585f50d395d0e2c09250ae83405481c84e71d395cfe0fc81ff014a565cb4f814326255cf633c8460ae770ecc90f57398b4a1f2ab9bc7f10fce1baab9ac6530cb2469ab99d45b05b55cc604382deae5f443c800572d8fe21f9c37746578cae19448d3572b918221ca096c80f0de1049e0968003024d5ca61b191fcae4f185c2fa866f0ed6197aa76c805041653b2828c0f901ee4142b92d4b92b2e16c2b89c1b9037a3a52963c6210d353e4e2059712982f35846b48585182d09a613482811f25449e18492c683c315ec0f05125a24e449291ac29724695c1630a9704adf7074cb7d56f390165bcab74c67f2dd156ce1ae95b2a9c70d6ca715609873e5822ad4c7552b514dc63ce9370abb3188caec4c318f2a30c2622c797188959463c89650abbb191caee451d8b76147296dc31725b5522615c9488a69f0fc49a756e7adce5802b89c63f0c112436462890ca25359741705125a24a5c4c89482b31c7d2a066278c5709323162538ca77150212ec53857239e3653fc80857218c2e1a7ab8fc7f10fe614bc0fe85729de32fa41288bd09c07380c15b8ef0a1eb43d42738eec9eb3))) (q (ReplayFast.packedGroup 6 0x3d727e6c2b105963f32c2dc6b3091934060d093ac906b340441a9330b0b3489c3c9835f0f8d44260689108acd3444c897540387620fda8cdc3b10e960e3c0fb919aa30717ac2fb8651277507060ca820b100623bc47c88f511ee24ac446884b230607041a09402a58b1e1c96287fb11ce59a2c2bc19b02660762c2ac21703b1614e1d497d0b0a3084c9f6584f8b1a2ffa83fd07f1eae0d24852584dafd639ec1a28f2ab0971fdc2b59844b0931efc3dc87f6b08f187cc1c4bd787be2f5abb5d76b094909b679f826d1ded611638384dca4bb0ebc92e5843984e0c3462c52e58b16082c9725841810211a2c1fc66d0cde1fdac1ed34b26d56076c0e83faa8eb17aca3a58158d6a6052c1dc7e907f960e690786090ce60bfac1bcbe316a204845bb4c6f8cda19cc96b4c638ffe162c5eb4ad995b2318c63750c9a756575c86454638bda518ac1ac13306dd5c160fc87eb05fd432637982fc9e8f02ac171445f8196117a7a2d0c92e0a3d1c3058f448e3b1c4c38e8608b06707e417f510fa7561bca850d10f214160c63f383d0b05f1d243aa83b8a95b2034a56582d8c4e0d9c39c582b85420a7433d83ceb0530b441505827806a1052c12c4a508d61bcac11c3b3270960863f48392b03f133c2d656758602454c5689674b01719ccc05487d90fa0c82bffc5fd2ffd60760fc8300b037558c056581980721052c0bc0c701821192c0ac8090de15b16b6282e2b0270b44a99581185ca5772c07c2c32ac160363f487f30de1602ea93829f00f60c0222fc45f227d602601c84e92531601e3599680abc3031418052978f561b4e8f286d2a207059caf04127a52e049a4a2d213128a440a492c925057a564a492c9251e460b2471f58058ec61baab1cc7552c71600e7f283471d455ec6bd88f48b00312b4bcf42bba092390415d8fb6aea70874ba957ff852a4842a63c4672ff6531abfec6790ace119abfdd4c5257a118abfcc07d0902118abfbc5672e795fd62b481c90b515fce12f92212fe3014417f57ef88d652c2bf6c56109b95faebf58347069e413abf5cec106863aa2a3bc15928ee58220e1c19507be070abf4c5ed0bfa1ce2bf3c1d928720752bf2c56126cd4cee2fe84dc8b83170499d4b89a2a607e4999484da62206548c68891092e2134076808717115cc6144867f2e615f8e99b833cafc313840a79748afbf17bc34d57dd8a1e5f6e312841eafb308540ec57d787de056442940bd817a2e42340c6810f555f5640983b507ed448e4019122afa709bc1388760afa3205c1fb57cf89364c72ae7c7972b9d562e3c991ec927b485cac5893caf9b5d1490557cb90264772be4c81307f55f1e32092210de15f16409912eaf870f641bc57b590265ed27b6c2791ed91fd63f887f50fd655a48ca54e7861e1aac4029757093e539abe0c56309ad41ce8398eaeaf7f17d42fe833b2d115ef61d083a7196d263e4c7898d00495e3607f978caf7719c423355f9abf2080abdcc94906d55ec682983471d894e269c48000af5f184430690feaf5b185cbce869aaa37546c000579d8bea17b432f579b8bf217c432f571f8bf617cc32f57138c0217cc34d56bb8bfe17c434d564f902a1ad43fb53bba4be1baa025c229009605fc9dd55c581b6024aab0c031036e025a9cdc6690d114e66b898df9037638ba9c5cbf91a42162c68d505f8086470a115c22b00da206a6c8d38b1211358e75484e720bd357e310943486f30e6418e87410f120de4b5d4d49902e1baa1bcc883111a0de26a0c58b04164cf2603c5811265235647388d4974307dc1fe47cf8fa21f3c25d851f0aba204647488de8e47047c10781808e2b1c8c38a86088b271af43fb4537a4be1bc2220c5bb0b2611042db85370b7214e46a245938b26125c95685368b2714dc22087df0b76078c0f787d50b72164c2cb85390a9a153c6038d41174257146a444ff8e0613fc398472f83525eba36dc07d08c914de220852b8b7616d46874489a7321eba220c44109121dbcb8f88111b221fac3f387e90fbe078c0f787d50b7216d424b8d250a56357c24487eb092e16e42da971f1a4a14dc2918811091a116c2208a591b2217ac36d45378b6a5c7c24b87d503de078c3ef844109121fa43f387eb1b2220443b785b91a4a14ac2a085b28a57295c52c84f50a6e55849cd852b2c9e116c21b872f0c1116ce2d98552902320443ac8d91091211042db85b90b6a125cb8f8d5d085a14ccbd88d5f901a1cc2408c4891ac616dc2dc85b51aba20446af4d638a72122422085b70b6a1dbc6b14d91891220642da8d910b6e125c24487e90fd6110438185b90b6635726c8d71f0912125c3f387eb08821c0c6c8857303fe124c2dc85b5085a3492b8fc8190911593e5ff8b99196634dc1d2964e9b2316e42da8d911a4a174c244539b891a5eb489f4d918912110438187eb0fd2125c2d9c42d0a575e9c249448ba69616c2244cd910916110424485052f3512262db8d910b6a1224295848b0a66354a244c52b092e12249cd85232719122629585b303fe1224b8f87ef0a4a15ca2d9c52b092e16cc3f8842d092516ce6c8848b0b6a346c29585b3092e132c2b981fd2f3a1fdc2948492af6b0ec490f53ebaf42182422d85749bdb0e9c3ae4d918a7214ae6c8848b9bda122c2db85b9092e14ac9f58d228a57122cbda8ded0a9e37b4295848b0fbe) (q (ReplayFast.packedGroup 6 0x81c08d8ed51b0a108c5358a7b08ee5a0a211c11b040e0e940ca87890ff6618ca368a6c851b1024bd8840b1d9a0a9c30185f10bfe0ffc2fc840d081e269c4c88b93119e16340908d631eb2108c8968ee51daa1bf430a828c93ab26e44ea97c31369284e3018b5f0046260498a833b018a00642fc888904be57ac18049e1b0d661cc4ea4981ab8645ea49fd34b03f512262ca92f886f307ec5af85f10026092c1bc80a5266a27821bcc215018a006400f85ff0bf233a466792d7054659a4a5783f483f74b4c0fd8379091224fc4c0801906e617e412f85f10026092c89788132f364aba4f0d2a72d760b8a4c0c967127e12244e6831713c2536c98d898093c3018c4be4981939a180c2f889d12f361ccc3269046927f0dcc00c85f904be2e22244c37312ce00642fc8489266a097c8a9806303f225f41d995768913259c031848890a7204c1fb448992ce15e4c2f88532afa26044c889a113461aa48f5899d062e24fa1bcc96700c64b4c0fd8379091226d44c389818766485249fc64d29d112260fd848910a7608c4be4489875248521bcc9670af20c441bc848910a64852448c38504bd214e30185f10026224489b885313020ebc1d889a7130a1ccc1f1893e9303180c2f88a371416261c1f194db0e6624fe11c8f429123085cc2f860300464c541fd833b1122204cb95933513c20844c3c8981127e28c24f0ca2d075e26724c0c6c3042261e48ef88f7122a24fc51b8a1f14661e241ec9216927f0e5430185f10bfe17e4205840f280a0ebc4679583134522464c288891415214e4f083af13011226c2f8603004617c4009897d137e26d44d8821d075e55dc12589cd093a122498a833b111112264e689d50af217c42ff89ab0d3a0f8c11c868323323d542e889c886f30c4440692a712fa26d410e94fc8623018c4b341fba5a6259c0fd806306224c544b3985f06f202e45358a3b1322608ca6d889114265f0c5344379b0be214c188931512ce08242bc83791122269c4c3898b0f120f7c0ca848923d6614c1d483f7133a26843f4939123bd12264c58195134e0f7c3c48209035e180c01185f100260cec0a589850496466c4d187330ff6122406d8893b0063c92448c6030046608c19d8a21111308741d7816730760e3a1bcd85f10a64c54206840f06f2064c0cb81951482262c2bb87e72509214e2da85b90b7629944c8853d14c10de698a820930be214c48089311126608ca6d888902c229e454794db23d60f7c448837914265f3c50c489195165f3c534488992620fbc0f98889112224fc53cca4d141e29241ccc3992d6d24fe49f8a1d152e0e64ae6493f927e1e241ef92b5063a485c65b48939322269c8f597cf1339214e1f78373262a082430180190be217fc2fc840b081e224c429815702c2097c5478a791316233c988852f05121fcc17e4a79b046536c2a08a15147e5f0c53c4a8f934e150453d431193d206bc00f80130152259cc2f808d23d63d1c1888a8e9e8f02340d7801f002602a47a38a6b06230f9c1888e2e9e8f023418893d314bd181e4cc92d5131507ee969896723d63d1cbc5860703f66202303c3af226648ea0fdc967035e07ec8f5801f002602a4bc5860724ea00642fc92cf076a0ea4bcd825f255d4b3ec2f81fb30f249d404682090af200642fc923b07625e6cc41845711ee23ec425891d259e4b6cac694af255d4b6e5238a3b25b64f5291dc80d0c06008c00c801f0bf20ce412f958d26b64c1a303c967101a4a1430185f10bfe17e40318f4a83f75f4440683fb0d6a07e40fd986d22a61fdc1c286069e8f20340d785f1003e004cbc583fb03f248ec34b91530c0e0ea41258f46a47748ec969588d8816103c0ac815b14eb28b4a028a74a4774c6c98a91eb12ce15e4c2f82090046006400f80130816103c52d8a4f14b228e44c78805093216ec05c91df07da065491d890114a65f5cc45d4051441622648387410e7e621e4af940512d9621640185c6a5a74b4c4b354039026500ac3ec3952f154b4ec3e92d2b107620c54588051521620e400880315116206031899cb0ff5f0c4c3587da66a617c89791eb10265e6cc3e561d8d525872c3ec4b714b60c5c52e8a4f0c9a12748194f019e0221ac3d48f86a787085c9e1587b842e0fe2969c01f002602ac9695873b0e62a3a5e9ca1f131629245078bd3149961e624d849f14cd61de4da9405138561d63f383fa98c70f7c63158738afe2a12c36c01f0bfe1fc43c982a305fd4be6206840f29a14b4e969867f30be17c42ff8a4f137a4be43518a5f262a47ac51c8a590f120f7c24d92e4a5f3008c00c801f00264c6c031898ea5a726f497c8a5b062e4b4c93a89e9124a61c2969d85f149e26f497c8a5b093a4c549698a3914be61b48f58a58b0db17142c5986ca5f347ac40b917714b2125cc39931514724b4c97c8a5ea5a717c4009978b0f964b4c1715873a4ea27a4492831130e30234717586f8936463297cd2f926395636406958d244d61b61ef84b7213d61aec3585850b1629fac35c9c90afa2712537d86b0b1a162c537586b9382161c4e458699cca036c821586785220b7ac32c1470a2d618e0908c288b2f165c68047b187be1ec2c30c4090816113c2a8979ab0bf1afc205840d01a21252c2ec1fd03ee07627e6c4b50cba113a4aec06312b93d76205840d0d661252785cfcd1e16) (ReplayFast.packedGroup 6 0x50141d38b55028e145c2bc8a470e7e294a523c7ff041e291a5aac20f0ffe10242078a411386056c524c181022a145c2bc8a4796aa4aa2516ca2d072a0e7c90a89b4945b083c3ff8409081e291c28b8579255223e44958a2c948f04540a3818102b226d2516c7ff110a2884afb82712815284e19183a906d91f5e96a8a4c8d4b23e442283a70301045e08b8a5e8c630e5490a41b39006102c207875d2a9205ee3a08a12822f07ec31887d70a0a1714206840f145a15bc4f0840f081a15bc27087ff0b6a045c35287e9102e05ec4d1899912fa260c4d0878711de0f7c1f886ab11ea240c39f87411492261a0bdc817081e10342b787ff0b6a083c95488f5148e0f7c0d98a5d041e4aa447c892b0fd205ecaa4875d0e822924541c533144d2926205840f280a0ea464b8a3e9403102c20789f9280a28020bdc7e9072a0e7c0bd8a4913f6325c4fc4a498fd20fc48a880b5017e447451d8c971445291e4e889ad138a273452083f10f0e5d3a352c117081e10342b787ff0d4a083c95488f91256291c4e88a411bd9291e207840d0ade045c35287ff03664774523806312b5291e1f8820f255223e4495817922a202d405b80bf12ee25a41d3875f1eba19344ba46a58ffe1a92516c7ff0b8a1e0c3f38a2d275a27843198a470d4b26644be898311de082c0db88fb0d4a47744a8830b27a620dc05b80e31322333c4d04a478f061f9c52391dd248d291e3ff820f255223dc48a87ab0cfe23e449583a70ebe192c9398f0106c60fda520c40b081e1cfc3a09876945b1fc43c187ef0ffe16d4205840d081e064c0fe81ff0a5e1254516858b12fa27444d689c3137e083c1f8815b0e7e1e12516c1f50fce00642fc83fd06c60ea41309333232a21aa3d9c1fb13591e16356944e822f1024206840f0c661e0c3c387850ade2a0c4e289990f66045c8459097214e541426347d78c6214146808d7d022a1ffc205840d0fae27a451685c72552125c108820f12a24d54aac80bc945b34043ff88f7122a61540cf912d0d063d1c3d783dd266a291a4f6c19f30a91f5e0118019003e004c4c7811530aa1ffc10792a911ea045492a85b50326067c51c896707da28b4b65463189c2141431881470fae3aec6808d7c9317102c207946d2d2229cca028a2a8faf34043ff801f0bfe1f5c15383dd03f60a84c2a819f1482262c3c3857d041e3a2c95482b910f75abc47b47d78fae0774680833f003e17fc206840f149227b46ba857d1dc23b4475286fd10f63a2c0fd982894930774680840d081e35f47708ed114923a9416886fd10f63a2a3ebcd01067e0d64ad987d7149235f62be8a54949310245244d75881227b42be8a49a4763b0a3ebcd010be2007c2ff82a707ba07ec150921f30aa205c0cf869d148215f4785463189c2143431846339a824cf4107897c8c631ffc2e2840b081a103c3188eb51d6635d475c8ebb0b1661ac4be93ad0ade083c0c981fd03fe1fbc3c187f10a5e12544e1851d137d18c63ff85c50b6a0cfc204840b081a103c52489e11dc23b0c7688ec923fe0eec319897d138a083c3c392a911ea23dc48a87ab0c620b1474e463388163b242068ed108123b0c2078ee10ffe16d410583e7255223e447a88f71256245431887ab0fae1e1c541875d074e2662318cd7d067e1e94333861129fe39d41ae8ea5045a215c3188633120547fe20485c513c23b0c3ff801f0bfe485c4c589b91482083c0cb88ef03f623dc152884b122a3a2c0df91ff2259485e90b85c513c21024761801f0bfe07ec1528e8b077a3a94ad9923ba9fe39d2524c7ff0816103420792d5275a15bc0fa81fd0fde1f9c2978a4907be25f44e8923b138529263ff8a49131628fc91dc73f02b6083cbd9964ca42f0f9c1ee89b8a40312344c851998dfa21ea10fc21f0be2004c40c83fd0766092a896c7ab1e8f1e243c38a409dab0fc4501c1fb14053b3653f92d514893616532985f140528b605c80b7145905060a083b306d133a64de85a514bd333e24b884c97a7008c00c801f0026263a5c4ca4925aa2a0a50aca0b280a2852558c74b071921ee07f83bd064221ec90048b388da609c45994b2952f067c1e544c98b7216dc2644a95a5aa16ba547c49f262d29e6372869e94db5e5c44e4a698c22242251ec6ab0d5228b64ff985f149d28964c08a7e94331fbc3e24a13946e501453d49a787de0fc44fc4379881610341bc4981881a103cbd1493f854a0b7a426c40b081a616a0f8c3dd03e1108e108849f2a2d0de62569558851b102c20686b3095e12320fdc1fb06f224fc062985f0046004c205840f04422d7c4c093151426052c9aa91eb07f60fd43f58813072a4b5c1448423051a26fc4e8897d139a272424c89d5041e5014ac189c2851b08841fd87eb25ae0a245af86030be2204c39987f923d64d5498a884d051a579c4ce484d87ca0f5c526428da62a0a345268a492d8e262a146c20b16be180c2f8873304420314c2f8409081e06544268a6b152e269c54a8499051a046c5589266884726c450e8a0f14320f7c426428d8c0617c439993150816103c1468a4d147a262c3fd8121074a081ca368bd3280a28fa146c60300464c5419d828d084661fc4d34423832a081c08d8ea9063a289451b87890ff6618a146c19507da180c01193150676617c17285f10026102c206840f280a092c766828d074a))))) (q (q (q (ReplayFast.packedGroup 6 0x27fc529828b280a28841288f692e22380a352c01f00264d2c34b9333042e02ac16f46818af62942303c4bb2c691476c4183ed14ba022c205840f2696294452c8a5b147a29544b381e10b6a15ec3c591df0a3a294a2adc74114411476a0288f52a52288225fc40d081e15dca5c856e862b127c18a86d688e3102c206840f1d9e3b5c2368ec68117022c52e43f9841e56e2045c5330116294a112c21d2665022e2a5808a83830f5c2bf81c083031aaca76408b81162f4a06bc80311dd022e04580d7119e295206bc0d70302181c045851d10860fe425f88830e5a056c2dc8519119e008c00c801f0812103c0fd880d08e616f42cf822522fe145c3e383a90f26269c0d684712bf206649b4451d81ae022c0c0872d02b6181c204840f07f212fc239859f22fe145c1ca935088e7018c4b843f9a696022a06bc08b03021cb40ad86070e7e10242078803041e035c1bc83f9109629221fcc20f1006056c2dc8843108a237447c8b63272e172cae388ef0ab61ecc4df847310a1035e0c086070116083c401872d02b616e4205840d1202045434095c726b256e447c88f512ea0e5447088e7032e15fc4a581fb272e20341fc81f503f2141c3e398590f061fc447684950d4a2b5428e80d712d11a961f683f113f51a06352868112a91a96107880302b61a944774901841e200c396815b0b72102420785170af2172c47c890111c24e5c4ba8197127e253424b840b081a02d4239848f149d25d647c888511ea25543d98975105202e405b89bf30be26b24bac193033226e4913960f063658244da47b387e21eca4a6cad52fae0fb41f881fb13f6284c4fc493f874e083cac148cf8b324be20c0c1811421212e1ca970c8c0f06040458a110b4a1024207872d30c906060c08bd283e71134377418181164a9c045880d269612fc0c0811b12aa181c08d81f326b21a0624b849f093625d44e641f383f6046c4d680b707e2056c1d285b90d024be44e29549125e23f40f9855b0b951a0608d87a119d106069a584bf02b60e942dc8181108e24bc8f59549269612fc4258ed512e21a049ca8193032e2892425c80d0c0f47a44e444bf840e08344aa408b8116297a0bdc40b081e1cfc0bd408b8a96022a131c3af270906fe206840f12064fe43c38ecc8117281c1f88a050c0617c42ff85f9097e022c4d189dd0ff6572c49381bf133a14c446785b904c6240c9fc860684c71aac35689a1051a26420dfc9dd2b9624bc47e89270ff60fc4205840d0b6a59fc4be894d13321e1c2be89030b8e1a9c35684972401022e04589ab140a12fc50386030be21ccc27084090816103c1318a5d0ff6212c10789d1129a06fc28b8115131651b42be92a921aa431c47c892b0ebe29b449641bf842e4ccc10787fb05ca102c20785790a0e4aa4b5d88f912563094aa4893f037e2804a028a8f146124fe10b801f0bfe0294945893e93a31fec01184090026103c0a58a410a2e572c2bc94dc9097098c42585451391212e5028a0714ba1fec25f83f1129a2744355884b03c615143f18a7f2a22572a4e8c21726661514544484b940a29743fd808b097e180c2f887331096168452c484b8812103c28b81150a8a1f8cc46964c84c7180c2f8808b0e66281450382e524e6004c01181af0296046c2f8824b04c63a8a25fc40d081e0e5450789a322fe485454589d10ffe083c1f2858b02364aa447b884b2a9612fc5c44a0f872a0e948bf899d242a25f41f28d410f12181e3c38606940f07ec4ff4a05811628424f2c40b081e1cfc3a08a1493bb180c2f885ff0bf2102c207873f0e82233ca028986935727a42f88013011644dc4d586030e66007c2ff81fb05423f047a182a9201526ae00f85ff03f60a844d589dd07ba0f9c50789c3136126ae00f85ff03f60a841f283e307b226ac4f289c3a7d21f9c8974977b0764b9a4bac84d137d022e2a5808a929b166c6804825902e487a3f1c40b081e1cfc3a08a748f6316e42db8a728117022c2a28a588d0302e405b8d848c0f1034207860688e307ec4fd83a9143e045e128940a81172f4c52f84710b161ffc10592a911ee245442588f5111a045c00f85ff081a103c04581fb13fe295496a8a39054a070c3d88c4d010e19fc16f89e88abb07d4c1844bf87be49aa045c1af0b8a1024207855501160454ada44bd8816103c511940514c106fe205840f310d022e0cb858b0ffe082c95489010b6a07ec0458a07138625dc05b8a8f2fae2a44c298a328117162c3ff820b255207ec0cb878711f221144ba808b037e05641cf8180837f269c4fc80b722a2056c541408b8ffe162c0cb820b255223dc42581fb0f0e25d40df808b11ea239c8e0806f0aba245447c88e107fe102c2078373280a614c500815b272e12f425f80dd00ba036c06b915107e21f8c4a68a0529d2545c41286810c5e199c42a4a0194ee2a3c50049758ffe4aa447c8845144e270c4ba97d130a60e54aff895e944f1ffc95488fd0b6a102c20789c312b60fc43559888938708843ff92a911f22114205840f23ba1fa41fa839507520604a83815702b214bc51344718046006400f8013131e29741078a5f0ffe045c2e285b50812102c206840f145a210c42288dd11f2571c95484970af2145c0a38a4130d64b549d6856f271a26e40fe87ef137e4fe42978471272e270a516ca5f022e1024205840f145a) (ReplayFast.packedGroup 6 0x43542e890ce82af29743fd815703ca16ec0f0840d081e291476a87e325aa29fc3c387af126e06fc3568a02843f055c52c86030be2022c398846f04c6008c00c84090bf2103c0fd826122fe08a41d9821f031a0ce47c7984d109508a630185f101161cc414688110cce11bc0f080230812004c205840f0732174486090cf21ce471c7cb84e7045218d476f815106ae0cfc42b905c873311bc30185f101161cc40f080230812004c205840f218e435487992511f3e18440a88357045218d419f885720c1098e0d997b70816103ca02846f0c0617c404587310046102400993650dae05442e892508367055c52c417b8f0e0de20abc1b302f62974146846f02ae161cc4288f9125617141cc95cb13ca0ea41314399836605ec52e828d08de055c2c3988511f224ac40185c5072a098c142875a84c7102c207940503c22974045873d0e7e279451f832324e2154a0d9ca5d051a11bc0ab8587310a23e44958a210e820e74ae5417b94ba0a3423781570b0e621447c892b03c2180c011840d081e0cfc0bd83390732287c96a8a2b25ee59a44da417b8b8a102c207940504c623ba0abc46f051a078452e840d081e293496a8a850af6621447c892b0366055c1d18a1c82af2974146846f081e10340f08a4d25aa2a142bd988511f224ac0d9839511c205ec2e286030be2022c398840b073a28dca028a7b097643cc28f85ab0aa6055cb5441e58f6629640f28a5e86f30784206840f14724b5452a41e594ba0a342378587310a200c0f2985f0fae12ac1bc89ff14b64c5c4b341e58f6611bc14681e114ba10342078a6b147629943fd92d50b6a161cc428a6311f223d447b88fd0f0e238449588e7122a5da442184bd0e7e12ec28f81e5256d210e3fd83ef0e821d6c48395cb0d8a0e54be88a668f671ecc3ebc40b081a103c36b97a9149d1b5e237828d0c0617c40458731081e439c2cbc8cf222911be0458a50851b022c528828d11120a3444c86030be2022c39885970dae103c23790f28daf0784045840d081e278453787d688df125c44c828d1086180c2f8808b0e621b5c236859703c2297401184090026103420784e324a205344268a3b25aa11ba426c84d30c1165e30185f101161cc401184090026103c42884e30b2e4942428c0230026103c87984e90b2e3b9236bc40b081e2142146c8991086125c30185f101161cc4205840d081e0a3436b82190bb61fac2468a4f08da214686984e321a91b5e52c828d14be340442184970c0617c4045873114ba102c206840f0b0e4354879846d08de2134aac97a914e2127c4b3446f88de12ec531428d919e0a32237ca6b14ca12f453088510a822642146c8430882125c30185f101161cc452e840b081a103c52f85a714aa1fec3c3828d0976294ca0297a90a7a28845278bd307de1d041cf846f2b110a36220849714ba102c206840f21a637bc2368a4f051a5ea42a78a5b14a62f4c36b88e316c522660f0840d081e226424b86030be2022c39884090816103420790b9218a295425d8a4f2f52294a444c1e1011610342078a951471210e30185f101161cc4204840d21760784206840f1132180c2f8808b0e62103c20690dd1112295425d88429113180c2f8808b0e62103420790dd09c6169c44448518e822142467c1e1081a103c44cd2d51471222620690de9023103486d85d121bd18ce3c9924a8bff4a9c2d345978a9e05322adc8010c9a1d8228ec7ef0f8d12fe90a941d0155078652e88dd0ff61e2430185f10116147439883ed0816103c0f084bf0b2e294452a85b70b02156ca028a530e7e580c60388eb11ce22642e885d3125624dc36b89070eb61eac52d86a70c9619fc374455b8116294446e81e1097e29742cb8a5514421d044088a530a7a16dc3fd878907da2f4c1cf95cb124e240c51e933514b512fe25f89bc83c323743c484bf0a3a0eec52e808b0c06008c0f089c914de156c19d89b107b2275444486328ab712fc04589c103f6007c1dd85ff054a180c2f8851d0e62008c2048013081e156c7e58fc309ce3a3cc11814c8ab712fc46e89c90116270453787890c0617c428e87310776008c20480130816103cc11814d0aa618cca0283bd067a358c82941e194b2156c68086030be2022c28e873107762974011801f0bfe102c2078a5114aa1a040f081fb14a60a94a028fcf067a41841de909a8ab7237428e8a5d0116102c206840f14a229642d394b50fde23b4a02855b119d23b6206840f011614742d394b50fce008c47688ef02ce5cec1d793c091df022c2a948ed881a103c045851d0b4e52d43f38a5d11ba2884be18a112e76154a467c0230032007c009840b081e50142978a2102d2263c428c39f29ad20463038811180d1e162dd8784897f06bc30185f1011614743988a5d00461024009840f119e12fc2d788dd0f120f7c52a8a5110a25d0c962814d0a7a294a46ec51d14bd233e52f858d14a112fe8f581af0a3a022c205840f0b6212fc9d687ef0fce07f4297808b250a154a428c08b14b2297c528820b2da1147628e898103ea478a425c9f704a2282a422c73f128224ca421c53914a51ece2548a4e8a3b47ac28e46d79002102c2078a3d120e1a9639f87413116294a28eca550a3a4d5452c8a5d011614740fd8a5103c2007c1dd85ff054a1a9400980ad24ea27a4939801f077617fc152840b081e)) (q (ReplayFast.packedGroup 6 0x8c43f14635860a17cc30080e326aa11cc34e8634860b17cc30080e326aa11cc34e85f9045e08cc4f8830522011d2e11a823104660f341e587ef2c1518d62fc822f046618d2340c5f9045e08cc51789df0c6b0c2488040e38bf247ac34086350eb6038c4bc8a9305c3127c40293172ead038e31a875b045e08c4071897305c2536c031899e8da7094432689348c0f1b4c9e540e3a3d61a0431a80e312c50b86b8f92ae81c717e418686ab0ffe08bc11880b70422127c98b91df263a340c2bc82e1010e4c8c071867f10723c04490860685c317e405b830d045e08cc170867f269e018c3a5881113661f5c4bd4811842e4d223a5ca290fae265a31ad1eb0d0217e411785f30c0208c411995730e961a7488089f512ae27c43ff849f262e4c744d492150c6a4aba3f1c3b115611f5e11a823124b91d2e11a82330fae255c4bc87e307ce0f743a547d7902e08d4119806307fa1f8c3eb89a529b6050450d86a507c22a5c4e947e38bf255cc3d847d787ce0f8c1ee87d7135e25ec36b81408faf08d41198a970d4a5cec4c443fd8bf2181411a822f0be6180411885fb1e960874a6d814107fa1ccc4ed83af13be09447c08f8b06863c0a3d9c9b7011a25823a5c961152e254a340ca8d12de1a043a58a170dae0504031899a8e9708d411983d907ca290c54b89c68d0325bc3a589ef0eb617cc2fd80630d02266ca6d865e8f6308bc11887af9e2609947b7475b902e44bc044474b8bf225bc1858a8d0e962a1c153801d00224cd405485968e970a9c2f986010d861a0c34e90088daf55f436b46d98c9a1b620a0c235045e0ecc89981412f711d1e39687ca8daf08d411783b529b60da41b587272f310f5636b83d513c60f844db43d587aa0f5c4d446d793b628341ed89ae8d4b1a944ed8a0d07ba286a352c6a507b20f8c4f146a593ea0f545254681845e08c49574635ae3e0edc031897e8c0f192c36c46039fb60ef47d745f993fa08c411993f72f560bea15ad0eb1ea20ad47e34597845e08cc2cb85a30be338241568f068b470aa415f8e228b2f08bc11993e28a3f08bc11984732d4a0b6225ed609111e4ad2244c72d30f644ccbcc4473845e08cc9a593552e260b6a238c3cb03ea61d41e6408b8356022a237c3b707661cd2207c01301e24a3406192fe881b0ea490f440b841646aa204c7ef0fd25b341e743ff823a047c5ed43d3879e0f2c1ccc67b2a650de6adb953d272d0c463b2876f0fed0a360e9807925e50a2e36f86e70e01098e01c94f28453127c567421f8e8e19220fdc03929e907960fc81ff03b107861388f8e836700bc77c41978b0616342c48d6482f74e6493741579c9e427c0dc8eb6811708d4119879d07a50226b5296ce804715dc2b887910b61006630b869a802702242a8854d00262674be58472802702242a4855100262e4cbe5806312d5004e0fd80890aa206cc00c8013130a260cabe97cb12fa4cfc4a84013811215242a8808b00461024009840f03c20ed4abe814d20e6196c044877303f6083c2a881570032022c204840b089e05ec24b960111f2018c0cb888512da25644ad41e18112204c0d991dd12b906fe12f8efa836702240df8551036506fe2a480888367102c0d9833f0116022401184090026103c0a88a51089e1dcc3bf907283671134009833f0be207ec1259273255d05764079290803f4bbc0ff928e803302242a8801902ba296a00cc0230032007c0098311131d065e4c3806312bd05ee044874b0be217e400992732d123bfc1ae824a82bf16248f7415d811210242058fcc82af14fc04440d7811a0a2c71040b584ca3db2045c39510a602260ae815f137a05ec0ab93dd0636022406b8a5d032e06cc0448177016a022c30180230816103cb8d8338836705ec0ab87932ce628820cbc8030e8205644ec417b83c228e20afc08b011205dc06b820f14ba200c05a840b081e294408e8553280a5b84510415db0fa055a06bc0b514b1022605a81e114ba022c0118019003e0ffc2048013081a103c51c8a51129e29641bc898f25aa1a042a08a5303661cfc06b89670422172c47c88e111ae05ec28f89bd0b5202ac0ae815f2186397401a808d0112208441890a72ac213b206bc157254e035a0bdc1e11472067c0ab8a5d0e7e022c05a8a5906f21a044018a510c0617c420788e111ae24ac3038a212c1e1cdc50890a90eba0d2c27640d78032004c011801f131e035452e854114a61cfc0d9808b016a29641bc86811006103c20681e114724b54204840b137a16a406b90d1218623e4026882b125618343ad40b58a72055c0bd92e1036602d4527854f137a022c52880230032007c009898f029a047423840b582ae05ec1bc92e1137a065c0d98a5309121ec452e80230032007c009840b081a617caac848f13fe259c05a83f10412153c4c7815b11c905ee0bd81b38116165c528417b82ae202c0f0801f002628e43c984b302f626f42d193d7268e55143e4417b8ba2022c52883790b0606bc0118019003e004c207854f131e053408e8ee082af297c1bc81b302ae11bc52e87fb03ca16ec14686030be2022c398840b081e16043c39769102206fc114893708ea098a0abc15708de16041bc4157843e05ec30185f101161cc41468a5d02ae08a440881e5037e11d43fd85bb0816103c3d7893704c71a9448142299be617446f241bf8816) (q (ReplayFast.packedGroup 6 0x164a26cc7ed09b1286e3f69778932b1fb44ca4a178fda567a383c7ed0e0d1c063f68700942b1fb48854a138fda5c9a508c7ed2ad5283e3f69054941b1fb4ab44a0b8fda45d2503c7ed266d28163f693ec82171fb40854a038fda4ce217cc7ed05f11e3e3f6878e8f9b1fb43e6476b8fda1daa475c7ed11d528063f6915e93ff1fb48a147f78fda1fda101c7ed040527f63f681c72b5d024e0038003012527ee2859238836303d40d8812a93f31b248b4447984a211e24fbcd131646126c69b49f581ba20aa4f9c5ef0cbd27c616891f893df018c57a49eb808e50f24f4c5f70e6d279e4f0824a93cb006c15149e380164e924f0c00b04b9277e3b993d88aaf22a4465855693bb018c00049db8016097a045c3bd011527660dc980893ab0d5c1be83b8824f00e409348bd807204ac8fa84128d5303746c843158d52126440292d1117a0c524e9c44b261527460a39854939f2c942be8b1c939b27346968d390b02346a4e6c9cd0b0e15ec69949cd9a4215f468c49cb82b60fe24e4d547172d271e10783a52b0516164e28d391a5a16145ff49c5938230142be8bfc938315fc2c58d32935726ac65c49bf937e1624b7249bf97fa15ec5fc49bd8bfa17bc34f49bb8c421a7a34ec69d199526e600594909017031c25680ee8b7b16f4405879312f526de404937a88130ea42048c97071e1f9c5d049b5876a5c324a9c8090d2e254c37749b3902e1c1a4d8c61d23a1131607c84e7098926be30c8775181526b68be92d493572b9c659469d97c2161466340578c2e1a72029c05700a526a640292d8934f203464349a5810619f415049a3a89a119c33c87c893431fb4918499f910a0bc24cec0cf0049266e050959693334fbc0744997842607f40ea8991813602840b1498f814e027c0b6498babe2489a4c4c6190a021c0c3ba83650e6d261e2fd863d0c76016c012498582b20fe24c1c7910f8926062c68d3885d71ab4175497fa33a4b523c0c7f30fd61e024bec4fd245125ee31f97548027004cc1c49798026611a38ec0130e3925d600996b092e7004c8c1497180264eba4b7c013278925b600997fe8e2b004c38a496b80264faa4b4c0132f41259e00993ba8e5f004c3974537802614da4b1c0132ecd2586009934c92bf004cb9f46558026195232bc0130cad1d16009874492bb004cb9a495b80264c024acc0132e0d255e00996f692ab004cb7c4953802658aa4a8c01326ad04c60098130929f004caaa494d8026459a4a5c01318e5251e009955a9283004c9f9473b80261cea49fc013262524de00993089207004c907490180264bfa47bc013128d23be009925e91db004c90847cd80261f32475c01323ad077e00981de91cb004c8d348dd802644d20b1c01302c50596009816482db004c0b6402580260092304c0130c11233e46782a91c49233e78482ad1c1922ce308882a91331fc43784489841612221cfc803073d057e105815e911f1844459488986165d8a302c0772cc90cc6302833090af1c2cbe04851902e45da426c3af2ea5212e2de964e89ab12bcbbf41a5834a135222fc6b708bd210e2208d7a907311046cf47e3888236fa3ebc4411bc11ece2208dde8f6311046d5475b888236ca3a5c4411b151b5e2208de28d4b11046eb46818882377231ac4411bcd181e2208dca8c03004c17285f924f117ce1f795c88b2f0e6cb17451f8416499a244c7ff26fd0e7e1cf8bea88e75bd4bcf43fd87ca59e21eac2072c6d0efe2dc961886a70e941a9436b8e0648ca198c74f06610da610391aa8613066cb4f4307819e5a8a182d2bd2bc50ba605a8ef304de3c420a5c0c7227d022671082b11c0d008601092a701110506ae3839f184a23e2054c1f7072502268f5851f0112050405489ef0f6216d44d4820b046a08cc010926113c606542fc83f107aa0ef41df91330dae25fc4f9880302960e541d489df0e823094a3b82e91209052e0108235045e0dac2448368815305040448021045e0074008814b05620adc9a580a91c0d052eb6f8596828302240a582ab055205020a5c02102964d2c4ab414b8bf20354ab940898042052c9a5808913cd052e0a582a7046a08cc01092610bf200740088305015225843d983071c41052e119822f02960f6c78382a706125b7c2d143098466052c1ed8fa8860b4d2c010414b82960a9c11a8233004249842fc935513961aac184830507aa44cc36b970d075225ec4e78395136609440ac87412db90c162fc935513960c241198fa882970a9c00e80110152052c4dd42e78d5620148f3886d0629052e1ed8596828317e4117823104663c4c78382e71ded038e2208dba81171bf4a18947e804317e411a8021046208cc00880e326aa11cc182808b0c6a27d412887fd0be62a5c1e689a90f061f9c0a083fd13b605dc1f2811b029639fa2f9c30501c611cc31a89f50ffa17e4045825126aa08d411889e30f12050435289db063a3dfa0a0c5f904a21aac1f882310dae0504b8f89f312fe19343a0940b1b264eda045c5f9060a1aac2f9860101c64d54239869d046a08bc11882330d02022c54b874b145226cc51a89df0b0a0f9c18687fd0d063e247a082670c0d1a062f9860101c64d54239869d0d0217e418286ab01c611cc1f88235046258e43eb863513ea25fc4f189eb0ffa1e242dc875b13e61cfc482892b0c9a0e9cadb475b846a) (ReplayFast.packedGroup 6 0x19cc1aa95272b1a1a8a25ac26d054e321cbc583f507ee07e43f582ff199e09fc25a4ccf8c465462643c26d054e321c6674ce98bd6097a667cc9704da0a9c67482470c4e333a674cc9704da0d8c667ce55058e42d264bc2c505860a0c7334c878c465954123800b001a0d541da83a91412097cba2880d2b1a0feca939832912319144484c73804220244aa86ea98df152491c4c4daf161a8225ac4b5058a0b0c7254ab181da09b415391b723f217ac2f68ad1015e591c90a8355158e0ea4b34825f2a9e5fc2544c4e911792a1e515860881db09b41538ab101d912d672282c720d903b61538a8701da12d45448221269603a435080c1018653248884c258b5a16c44b492b097d714cc2918b5d804616a2558c61d089a59ea547c25d299209642f5800d075244da544ca8704da0a9c8db91f9283a17ac1d4825a950f0a9c13680ed22f60084073803f018a46dc2f585ed15a2558c96b80b1054617c402a8a0494f30ea4a0e40ed84da0a9c8f980ed118f577422740ed818a03b413682a723e60a9c2278647118e4b5c182853f1411231eace82a704da00fca0745f184be2584189c8dd04050b06308976b12110af60fc81d8855307440e5820284db09b415382a92c8e4d54136c2c104ea09b41358ef684db0b041368275058a569a136c2c1055209b415382bd018a31bc5f542c184ea0c4c1608283089a3cfa189c31304ea0b042268ab0858309b48d082c08b4711149f24313951e0b06160844d062609d455885f086270a9c5ae82a885830b0413a85a3058a3d5407083131641168e15382a9015e09d4153826d05520b047a082af1e0e0bcc03b827f1e5a17c43458217225e2814409979d05450b0654382a8857f148c92042a984ea0b041619593057e185c2d1867304da008415486b50dc6194c30487011c290aa613a959305520afe16082c304ea0afa3bdd76b2ae10b0613a95931816185c2d18673054e09b4160869f0c2e008435a91530dc65dd432981ff15110b0613a85a32b2619cc1538c0b0c2e29e46058c2504ea3cec13693e504ea3cdc02684031c1200a406d95930b4619cc30b80210c7a182413682f5062609fc796877b140e1c1c7938f3d0de608b407f8f39058201bc25288c7104130962228c0a8ef7185c3bd86e324a5302e13a85f0980f5fbc3794bfd8c3e5a4a468c21311a12a36349880905161ed45464bebac420c025e9c3330c1123ae3a288ea97432034c0e4b558f761c02573c495096d2b561fa978b03f259d254ac04101592a1e15382bc8553185c15394cf0b4509b654a9355152a09b41548a87054e08841fd877b15aa564c5aa82ab058a2b9c7864b5585522b54ac98a8704da2a5411083fb0ef60a9c7a082af1e0e2b9ebce953295ab2a54547d34b151d2a561548a9515aa564a54ac2a704da2bac32e8a0905522a5456a85a2952b4ccc0fa8673152a2e24c054a8b8082566a136c2a904da2a2c558c2c505063d82545c2a90be30a0c79f42c19e7211b479b426d858209b22d1c5f105560b0c70242c1854e60f2136cad504da0b0c15482bf8506384215ed5870d4109b656a82a9054e38241568f0727be19cc00a807f053e2bac13686df054e0aa41568f070ce60a7c9ef801516aa3e1a136c2a9054e4c2c545826c85532a1c55882bf05820aa415e82a70b462b9c7df966f2a6617d42f6867b0ed6197c9aa8ad48b472a1c55882bf054e168c9f0966f2a6617d42f6867b0ed623cc32f45a3950e2ac415f82c105520af41538fbf15aa08849aa934b07f65d143bd920a857f0afc16082bd054e168c72993df0ce6185c03f829f171254649a58aea9713185c0108653102e1b745444ae795ce2d760579335265d2d5612e8645141651ea573c4b52c352ac616082bd15622b549aa934b15ce4f8468a4ae785820aa415e82a70d423efa56ac2a72c8e2baa558c2bf057a09dc7284aa58a7e10ea076c22101d92a5631e802127be19cc30b801500fe0a7c30491190f2e0f3a549c9a104c12a4650b80ac951f0a9c3504a8d93421822545c0210fe22b444778b5d24852a265018608950f5074542d7d115d52a0e4b0820294ff04140124a7b8f52402a53bca7714f62a7c0908a9894f7047408f8ab494ef2a9457a811b157529d61a68f1a94e71cbc2b94a7192d215ba537c7e90fe61bba535c10902e9299eb7690228127024c2f38661098e15542344a65a6c65152531d457045620ba467d2f5010e233c78d82b31f5d2986503833894bf1ea43434a5d92d215d22abc0f9037200c42ab883d0255296e1a78ea294b33c441a58e6e94ab0d5417141a7834e294e0d18024941f283c9f74a5182d6044a527c251073a453a526c21b018a080a204d7eb1e850c8e1918408949708dc13a8a3294931854afd4a4780aa014410146b783fe46cc88f86b7092529161688bb289fb13f4a7046a9805e1aa2521c7770771290600d8150942328440e382028a27144c8824a3f9dd23b942718ec4947b1e4c3e34a3b80fe080a51cc64d074e1d7a51bc78907be350251ac217251528ce7928a3184fa411a4d9c46508c619e42b947ed8fda26ca029c7ed00a525ee3f6897a85171fb414543118fda0c42517c7ed2ef928b63f695ae94571fb4c1f4a298fda612a513c7ed308928963f6985094471fb4c244a218fda57e23b4c7ed0ed1287e3f694ba943b1fb4bf145938fda)))) (q (q (ReplayFast.packedGroup 6 0x286c4ad50f3804224fa835d06b05063f9a875c00d2901437eaed971692bf257cb2c50dd8de60b62527c7410ff6293a5dcd0a91bca4c9a5d3cb4f17722dd49d18ba6a1ab1f2c4c1c9830b5143464b48710a19f1ca44774bd385322f4c1e74e5d9cba0dba32bc0210cae1dd492550c3980634fc2af8cf8a17701fc15250b99d8642c67bc82651e3d429e2e290a6a15358f42d650a7a716161c2c48c049e9f0a0c43dc2751eb5115e3ff887b08ad3d36b9292548b8317043fb4973901e25ca79dc809124a1bba794c11511253c261ef84889deb3ca47a78f4d1e12466479d40b5816a3c441358ef48cd7086c64c866aa13b1c0c0894f3d84b63cf412c509b8d6a190205ac2750169425632b8768a11702042315083948e097283cc70306dd41de32c8608a0eb026c050802498a7316c62b8b5b26b2314a839c5630b4d41b6401966d24ad415638094289fa31e443fb4bc78266050c01247d182b6083c5e3811d0fa245ca796cf2d050a09e479f4f2da0d609f47964fcf806a546a7e6c5ef2d360e4a2b3c5670b4d3f2e4d0825a9f8358e4aee94049f7f1f9c3f886e89f171cbc2b84f81834251327b2c79d1ec93dfe1b7928b06793cc67bc90311f66409c027901e903f420c13e8f308c9f183440f864e937f094495d4583937e34b468d858317fd3db6a00941a9ed31c0439847518ea219226ddc7511b753d962ba857709e248927b0c0210e3a1f1260ac57b182904c6117926302625d827aec7e929a532062f585f5190202ca79bd76d304d278612382450bd627826fad5811e6d29362f585f70e611296bb591da88db11b42528df528a519ae52692a0809f19ac038846d2272013a77bc0ed1ded3d5678d9001059640d27a5c67b053d3d1e01080249e8319ec3fb4f3d8bd651e279cc247048a17b400684649e6f0a7c14e85ed001a02ca793d00704e23dba786d6a91c4d3c2e0768fa71fee0ae47f34f079c5a3fdc1678fe6928b251407696eb24253bde77b90189e033c4c13e90068263086c09892629dff03b471e82cf20893bf63808a0706dd02260768efd01120b2415b8f04811303b40444efd81da4f8a492c68d0d2623946f942cd81da24947898e2f059a402277bc0ed2ddd3ba640486930a6d3b96306860b20313b8649f958e857703b415d4ed7807239ba76ac74f071d3b460ac943f28153b3e30b86a29d9b1fb438085169d931d3c1c94cd399b2334c66f8ccd17ce61bc5804ec780fe0a8a761c27504d63bf275cd6d70b593ace50691949d5b09ac7c74ea58c3a46da745c8010ec135a640187fb1ad1399e30a96e91ec9391e30c87010e6504fe0c28e26826304fc098487d9dde43f487b90e320ce03dca8a86fd10f9155e75690771c8e41d42ab907889bf042c26f4e5da86e145a725c16d0405391640486ea9c4f285c0584175802a05d2427c11b109d389638392249bc31acc6f048998fce22625e4cc93192232345e48bce982f271460b4e23938a323270dc7010e6e17ac3ab4e17948e096270ad45d0671383627992389c0b039c07282029c074d6457c4df38e9e1fda6f7c2fd05fe01446ee4ded80a2097a6f3c0a10be137866f0844e9bcb16c42d684f125a9378e02480249bc314fcb404ce9848a091c0058ce89a83137c6a04ddf8d6a0b942fc880f0e8a1fda6eec9a104bd102e205859711f1375e2748a3e9b9719bc3cb86088b8317043a886089b7f17f41514dbb886619226d9c533060a113a6d5c03f2b35367e27a953a9b27042c9124d8b8c46533a3a7c7530e9e182258acac3162a2cec8c68b429b0b1cbc2ba4b7d8e822df26bec80705ca17e43b385930e3935ee33c87f69aeb17b4aa74d658ece1dc43fb4d418a2e154a5f1d80b05f92c16339860882eb006c0ba4aeb960a2aac4458b3895a32a7c57b937315f128265a18b3b07fa2b0a4b8cbe3306e2e4a3bcc76d0efa1fda162c07b01a50b0e10981d4855b0ab472742af8d461e3430442ada13e425475b8557213909b60c2818b040503b613682a701da47e412381550c460b12076c26d054e0abc3bc82ad23860034076911105420a7433d82c32fa24ccc1aa957a85872b1cbce82ab876a5072076c26d0ef20ab415391c3001a0abc0769789055609ac57542ab85560b0c1358e16855b0abc1628779055e09b41539655001a0ab23bcc2af01da09b415389710ef2444456a83b515a2282440b981c95ab0fd41fb81f926512b468e1800d06aa0ed4504979d0602607415181ff096925c6153826d01da0abc162877995aa0d541da8a0906020bf4c0e81ff096a602a157c26d054e48f401f91c3236e17b4076877930260aba3bccad10bda0084add830112e20bf415180c5064e59a43bc42adaf120ab268cc7c70fde345632488e49a0728ac51186a29a033264bec4c97ab32565a163c5fd06710ab66808d03055a0a0c7de42c5992e340c163828321610abe16282831f7a0abc85842c585560b141418fd09a070a0c7284d0185560b0c1418e26999f036c72743d380ee0f4c14e4c878102532a575cf69055a386a558c757145503b613682a701da187493681550752500c547d7d124a52a16010880912ba1f1225ac7e7079d03b655880ed04da0a9c25a8aeb150a321c8888d49151e00549d44c878c465954123800b0752096225acab104da0a9c25a97d10d6a4ccc6a481f90c46595417f8247001a) (q (ReplayFast.packedGroup 6 0x553aa76c07d08cd53ae2cd918aa2c3458420a496383f2258c0eb54e9af7a2dcc1d18b9ca9bb4fa4a6f973c853b141c2d841a9a9ba16b46f281a9053953766f28f4b2151535eb228c56a6f708441058a9896e34dec5b854d38e7e53aaa5dc02503fa07fc02d54a7a8960972394c7170e521822a48ca17015549e635a9278a90709fc81e547f85321822a3cc1330f9951de01f9280a8bb04d439d545780c62e42a29c0432ca9513e00b81aca87f2fe40468b18a87b4e3419c4f0781da3c1aa18c02113213bfe1428efea22f445c805439787460e5c62352c1989e571c96091e885d33c6c13c8fee816b0ba413f80b4a837283430454198e9e0e42a00cfd129890c0e35f80d106054fe69928608a7ef18f4bf953f380c62c7a9f6c7f712f61d5a0d6c015035a291a9f5c0ed20323fec1678e30a7c7189c8db53e1873a2dfa5accb5900c62b229eeca4725c54b2635592c8a7b31aacad253d7818a59829ead38d06754deebde83a326f54f4e94185b09a0f0f5c1f28d06a7a3253c24652e98a0a16c260ccc191586127c60e5283a5060772709ce13036e39e226fc5ad09be145a60ac1970b0e30528ccc1bb1bf9439693d87c69eb326541c94f499eb23d2285ed64b15c93d4685e93051ea1436667c92e91a6141669828f569f8f43947e390d923324162090c121023e2d2a204d84d08114f2e3268378a78b1eec3da8df294fb07f453e53c1892249029ddc6c920814ede3648ea0a75f0d3ca5353ad89d23c7a949c5eb25252dc65b88cb6a75340041a78f1aa53300e494c53a5979e0c3460053a3a6aa3cba928c39b19d936ee6dd88e49df7344477d4dd793fe054251fd2511bae28fa5b8c3a716e14e865878abd1666157c5964e9b9d2e138c74d5395aada17f4bf6539186760f1c16f538d821a0424101537f9af6119a9bdc397170519e61a783471fad19d633a86790ed65e724c1c9830b614cde99b90ca8e731c1439c4fd1901a3f429b4c9d70e0135ee33a8d7aa6cb4a5c590830d15c94bbe8ca880d0f6a2832688cd1125dd4ad695a9748a5b30a9c96c45cdabae173295ac561249131f695a8039006a37e2140c28118f94d6e8d88b9aa6af31dc1868cb4a36334d469e83fd18013d4ea3196989a2346c46888b2085030a041398f5294eb29d474c5351a492136c449507bafd25a62797c0ed308531f683d8f2e95bf2b7c185831718f92b7e57d830d15bd4d3e247848d27ca07e410083c0a5a703b4969534d996a0c5c57953498cf619dc6b25347af3a5c825b8c39d16e14cf65518b9b093e2e623b8ccb515e6127c65947678ee21d9a99cd2f513494cde77684e921f54ca60fc83f4a647427c72b81b71db1432686492e6a62f19f41529313975e5312984cbaf2b1a59a42d645cd8b9a1fda983c5c10aa54c061e392ffa9060cf2933c29524cd4be695e921922114bde5db839b19cd4bd69f286f2a5df2c7c687849d1a6908a662c822918ad4b6e96d9454a5cf53145d79454a5c31fcc3f88711129d4b6e5d794faa5b3269489252d3959e0c5c62c49f38bee27ca968c7650ede28acb4c52cf9a362c6424f8d1c852f08cc0889437052e0092653ca132e412d065a0830d062e2bba5a0cb410616329a963d2c7061a0c5c57652c7994a0c2c59f52c5929e124a961c90306014ad671880311d2d0b2671e8f210592401a958c80d26b54a5e1858317191d2fde6008bf709322ffa93cd3d10e7549d6600864d180549ce78993051ff549c68f889a0a4df347c3268d1ca4d702245e252698b625d226fbc5eb1bed499e12a8608a4bf193492f52638bfa5f7a92fd01729fe3c8292ecb210c9a2c8a92bc673258d4956aee8647060948ee5ed8cab19720f7c91d52479d3e3c841a38fe0a3670df450391b2a487232ca4c523b97b632cc9728cb88ecf1d9c5158714a467317462b8c33178a157c6244a6781da299a4fcc60b13f107ee27381fa802700840094979804225e28b8c20722e148c69348c32836300c40d849978042265a4b7c02112dd4456076980492db17b44b6510181da4402476c02111d90c660768318a18b010c86247978f2e44526b4c8011ad136ae1688daaa42f1c14aa14a3d901a28f24d7c359135d1e5624e92d0834b1e540d252138ac213e42f68467003617bc26e52118d261a34907c0210c1148062dc93a0a3ff1ff494b404b8056012a6c8c02f1b2102661ce80988f0b0fc43c251f5900250628f7c3e530c5068e0d19764a2e3056c8b851e990024b0a8f3c60d1f9d448e1f79122942719b45094951846a25424aac02112a9475e27a943a8ec703b43b151c781da58ca8e0cb4d074e5a528d9c6950042256c4778648a357324c5e783df1909122665c8cab196612245ed51a7869e3aba8c6c0a926652f4e0d18bd2a307051c9794d099a36342424d8b18a2eb50dc14c925aa2e73c5c78c8ef31e36013c7824c7985b607d4ae7945a95eb31e41858af4a13b1c1484e484f840e213a605cc0b1e01459e81882751ea13b56010893705850e2e76a82310715457e2bb857509f216c2690cd1b17262fe41fe8d20a18b0d6ca9185ef0495375e2728dd72189454614c82daa29f09d47975143802a097289ac25522a541ee13b907aa25b401414190aaa23b15dc27c8a5c97a700845e983d0a2331d04a86511586520f32888cb99170e2e7c8c68b4aa21752f49a0916aa20b) (ReplayFast.packedGroup 6 0x319e5748b390d56319aab2d2c72ab62ba41868b38aab7621440188f923ea24acbe98aea873f2afc54c839f156d4c5e12d82590c8a00547e897ba91db4f3498b88ed2989500625b880d0d221a6401084430aa6303c2979401279a3f44514946980365eeaa00c6990042253cb4586410e1e556a98bd4012799099e40683fb03f207d4953826705aa4af417d84b728d2113cb3a93c084cf20341fd81f903ea00841339317089e14ccab292412cee0beaab2d2bd092210bc14997fb2d1a25d298bc4b70d7e110cb2789939fa223b62cc851c84cf23b440683fb03f207d495386910d3200840a78993089e4c5c688826705a60bfc17d87f12aca4902133c44f054e0b6437991612cea4f04133567588662fac9df5317aeba1afc21788eb0aa5264e40686910d32008425b86bf0886593c7e8876d181e154a476d3150d3200841d49675262e12dc2278533132623b4b3bc2d3255d4c5e95e93ab05a644c4b2793170b323972b3ac3a9101a5f541fd81f903ea4a9c3488699004259d425b844f1326154cc0e82fb0a465a2c3798b5caceb20349d586bf2262593c2a98c0f1fa159ce8df8300accb0d5c5d754a7a8ea529a9e0d3c1089d593e95e94c52211592eba084e52e8d3b86acc8ee12b2d1a764e2869caa97402caa58f24ac8b3c5413e90169c9b51d425b93cd019e0972704d2731c9a036c9828e08a8bb0514a2e563da9723b542d856379e4a58d6982901a93271a644c992412af655968de9564a62f1a641198357029204dc28384f7133a5a2c28e84952bd6531422e802504ae4c5ab19d26328ea187ca8f96b9092958be3bb946eac57027c0538024aaf71ed43dd87192af558860ff93cca8bf0df4a2f5619868a19e478744df83fe07d429984de8ecf498ca3a876720f5583eb3b96ad0202040c70253698f764da439b4ca996ee5904654560b8c4608bca3a9435184a2972b01c7790aa5580691494e10bee2972476d25511d957fe2749146abf7018c5da4b6b80c62daaafcc18d1b8d57de82e83451dbd23b647685f7060957ae4ba88e50e213ea6a888fa8abcf05ec85f55e3a94a555a9e6d3cd096d4826a71920902020e4a7d4c2a71c5e401c7d48ffb00da18346c855db83fe07e40ea4ee1826a051477050ab9f0a09c485555cdac0a53d2ae5c60105fd572678f827d207d570e31191d0ab8329040a888dd020a0e4aaddd4df294a119a901d203279d1d9e3b393ceab7334f460083df19ed56d679f94ff2119569e0378d9099c3577412c864100a212525f6cc0507b22fba4e5c99d09292616ad389cb17da26145df858b16a5272eada89cb2b8e05048fa8ce0ab6b4dec2e78ad323ea2eaaad7c485089d3dfe1f283d719f52d0e2c58b4286130c247bf53a1ab4e272c03193a0ab4f35a43ff88051ad92676065899c8913551424455a59a46564aab9d1612a4655caa80d5011ea1567eb4593bf1fa210bc246959d8926032cbdd48c7a4a6231aacac3d719ed348e2bf8b971a464dcc6985593963e56260318b98ab0713dc1ab8710a38b47141b755818fd6192228ec7e90a391d460db8e76886f10dc3a8557b934225d27c3cf872a963c0a842d551210955de2d894b9058706341615573ad1e42920e4c1cf0392080a520c00d148133b634c8a23185e3e4a5f6cbed19da0f7c66854d38d561934a69556b99f2300c1ef8d3ea9a7534c650c8012b2a3a2a48dc917235e246c44280631941319e5818c67167555a606e91e6aacb14a429184330e2225d2aadc7bf0f721a4434c85d1088612dc2a985a92aca303c388955aaacb1a6426885252ab725d44a78648aab3283490553bf80421a64895c8e50f8d1c369df912b0e1a4fa268ac0210d323452aabc8dd072534563e387f11a29555677381b71cc136ee3f88dbaa4e349c412e554b868609f48324cc9802e52ba65ec707245115f6661857d197915ee2bd858719915526658857b196542be10990ae8e17537cb5583cd07961c2caf855478c9a463aa08c1a10ae1304e60d8581182547d632691f49bab002c6ea4ca196d63284a088b7ea0b34164860521ba59e2fa2857c1dd2436548a66accd5215d27be4f78b929e073d8c1388f02aa8b32e45ed83df19554f66b559565230948b630f869112824f1285fd275179e2ae460094e717fd41e638b87b512f625d27afcb9f1eaf018c5924019942600625f8cc1b07b22fc266acf5f06864182607c7ef0fe61702606cc8b1a36347493793d897d3322c58c8cd51a3e5d6c68e4bd1981e30345f48bd12eb62aea673d6ab20f21372650cce71942555c49c42679eae3e5c9828267217d45868b090a4a2e31d0c8b85161ad7a3d5a49bc93724593d6e0e68a908d0b458434249e584f20a147ad43c98cf60f244f28a1caa8725a42bb553d8d5a2f32a94c5250fed4dc6a6f93710de606ac5d783271ec9546e58f808d17fd472e25591caa8ff429cc278d38a7f3036c7f243419d820d048274a03940651fc9fc5519a86e1e74b55404b81ee012a22dc45b0b51393606d8e4c999f038466755159012255437755119c5e0374800443984fe10e2a83d5c10d0d28ee03d8a3aa7f3280c9fc4c75801e31d2a82c10513294fb629493eca9fb1494514508991de1bba842c48104053dbe8429088887309bc7b7417182e210e2a7acf1b04fa40caa79c89d0825432604190c88873033c21c4f419e82))) (q (ReplayFast.packedGroup 6 0x6d498a8171016e498ca3a92af07620ea41be825d175e4c2400b89e31a8106d60b883a9096e02dca3a81b5225e085c3f487eb041205cc2169405230a0e4c242825d11ae393419c910c890b03449bb964e841306d4897821702e20ec405b92af0fd612dca3a855304120b5495e825d1c9a3e048864209888612dc46b84852d4106d695780b728ea06d412e94a7002a52020dac17106fa02dc1d883a9096e008415392bd0d7e4ec416a8293036a10b429994052c9e053c2698de2836b12dc95e8289092e19fc1ca81b504120c5c780954b2a8908269ad95451c11070631f95c8836b07042048115053a3354ac993a127f905c625b8497016e498ca3a81b50a7e14cc0b882d70c460b4cae1869b286a5ae495e866f1c9a4f340ff95db25fa42a42c18f9f04d605ecba48bd082e314fc1dc878d0a66110c25b8021041244bc10b87e90fd61f449d5817111ae027c053898f004a14bc088983491af0b64a40945500f64f323e8c25b04be291c242c1a12c9d08262428dd518f6097c9798208836b12dc05b926328ea0e540da83b90efa15243b6912f145616c49c9869b0c461f44204917d10f728fc69047d193de5d2451f8adf244a3e0c9d541b5836a1f44169835508e11f4605b9475036a1e3698a86d584b64aba268c5ad238906d6bea8553096e02dc9319475036a44bc10b81470fd6134416b86232bb61b06a1a93cc89a3051c1848e5d05aa072c95e8a15255d06d6bea80b728ea498c25b8497004219fc1ca81b5090a0b5c31182d3286a5ae495e8e4d279a07fcb058c252bce13444e2956518cd13461358f9e890b0dbc19e801b002e523c12f8209a75652020dad7d50aa6138425b8497016e51d41ca8115053a0d840da825b090906d619f82a70cfe4af49d5828905aa093c26886c1036a0824108820d169d06d619f8b1515d61934ada8985036a2afa360c33f0d8258dc19f8e09062e56e2360cb151ad22bac8fa85cf2b251346268863f1e3e53fc80a463f81b6383c13b8e6089a32c54ae48aeb0c9a21ea242c361255d0ce62b6944c84cf0b4c31180211b9611c45e9833883832bf457c8ab518c62bc205bc69104ce134422780b70c7e1b0421897031236134495380b72d16099c22786912be6108431f869900423e4c3608431090a5c0c3c692870af21fc435387f3101a0fec0fa83950382500c2a485a90aee12e492d86d50fa2235c96747d191d6127c9678c011a4e1f445cd48eb96322a8c58d87d115711b5685295f715be40da0e0c80d07f607dc0fa8205254e19fc1ca855307725a341c9832f2b262c343b892af05a6070436a849f2b2a42fa0e0d3db0382193485f954d16391e36b45869100421fccbea855309e248fc67640b789a2113c133880d07f607dc95386910d320084aee84ed016e23ac40683b10e9e37cc1c9855314461e4c3c69523230a145a475c021077215243b688eb14463f4421785831a2243b205bc0210d321a4440684d1089e099caee84ed016e246e16b92ae89db36ec2e040b78752134413383952b265f542a98993254e13b448d93db093e02da48dc4ed2faa154c4c9844f101a0fec10292a712362da485f8d23037206ec727491babba19fc2bc8a230e7a246a276d7d5089e108440683fb040a2c5c2bc8a2317161cf49ed88030b9623e4470892b09da1d849cb864d165d2c5e406867f277e10bc58b8aa3164658745904b8b8cfe15e4511873d2ab64b1c81b4b69a062036c72b430f996a31dc18792c88dab333c7d444d184ce4a9c26882d728961b54476d703255d1b5640683fb09a2099c0fc86d5132651349e646d58d221a642218c2e89a312dc24b8267101a0fec0fa8205254e1a64010867f072a1b54268853311da1fcc353894f0d765a2cb46857909e21524af583b9065e564c586c5c916d22c3496395171a752c362e488fb123a2e2c5d5806316192ca61858bd4961b200c5948b0c975747d42e44b8ba3ea07065608b37165e07045894b69996e47d465a48ed89a21b544c9880d07f607e434c93cd11da5eec16c8b35801a092a576cae9166a2c0c5968b3916222cec3c588010d564ee2473c4970b9223e447a892b11ce2bb486c4b2997622d440e08b8a961b2eac9e48b6895bb288c68a44ed95424bec55344d18daa12dc24b8267101a0fec0fa8205254e1a4434c80210cfe0e542218c2f0fe2253c35d847f2d1615e42d485770972496c268958d0aa6500c2768d1b11af562455f8b03165a45c455444ed8d4e32a42768b9300c62aec5868a7716520f5cb1844ed8b9223e446b86a728022b74a8b897109d92b7618b830b19362b74641540194ee13b2654cadf2a2e25c46544c2f901a0fec0fc81f700424f346178553280623ac98b821e985f2034607852f29fa3f44a3446d5896e099c40683fb03f207dc953869900425f541d494010daa253cb45864109e230bc91fc355255d1b56953880d07f607d40fb81f904ce5f541d494010886125c1028395279a1144476921d262e264c36a851d1a291b5633f857914461cf436a923f0b9223d447390d88dab59d463395650daa57eab3ac5c92ab647d4891c06317352bb6401875c92372bb448d92c71efa018c91f82711776539c5b7491ba246564a36ac64d12361b52ab2c3170616327a891c5c923ea02de85f8c8f1a4e34bc66d80b722452bb6ab28c672ab63df45768251160d) (q (ReplayFast.packedGroup 6 0x2bc657c8afd156a3c245784b8b885a3442568cad1196d2bde57b8a9896c3333ca884b2f84d63e5a4d6c9ad066d2ca6124826b16c1265619795e280f751549a74019932a006403d499580f6185c153931b254e4d2c40683fb03ea07dc59782d705aa523c90e877f1652476490586370c723f44511844d289a567c6888b8b077226546b54b8ba91e0cfc1d48249143a0dbc01e970104ea3bd2597c80d26964a9c03d861716521dfc8ec920b0c6e27cc31c8a0d303a11347e88a232b3e344485f8b2f1362055c8768b33837606f46fd4b2fa54e4d2c85f8d110f264c6c153948100362cbcab99500965f34441ca833f07523d4493d858306de14cc08a95a496531ed475942bd89261adc15e42f98d160be49ee4b17a27e3442586d10f28a92bde5618abf22322ada03dd1eb00f52bb6957837d15d5292e52594c31ec52baeb0f8892957b3ab49244aafacfe2cccabc8aae89af30646b484d700c62d3c24f8b50953f29dc54f817b061e0a0c50a8dfc953f2adc55d8abf158a2a642c39640942b06e40de8ebc88bf2bec8fa845e92a3254457b4a0994ee2756751898585063bb222fcab508be2be24a8ce03153d246e08f878d1d8123ae76c8b6914ed239e7ba82712065235e5048aac8fa3341c61083d917e51e365f883d71a091d9e561857f80c62d4a294c3171651137e55d839f2e91135e55e8a9927962b0222fc20b0b9d0ce655e8a9926b22afa187d12d02f60a0caaa42678652520210ece5d0fa6471205bcf4f2b9101ee05b934b23ba51d43f5807b075e087416b82d525ae1b5210ec021016e4d2c03d83b3075e498ca3a867f22f2566419c80c30182031c76a94cb255e188c133854b2c1630942c190ab0c7e122203dc0b723ba1f9c3f4934b24c651d4be5821d00f60b5c31182d322f645e4ad5959901860f441dc824b04ba003c651407b816e0874be5830f07724abc05b807b05aa0294010934b0ece19fc1be83f388e20826204848880f70b64024917b22f20824339807b018625441524339844245ecacc8a14861f087405b934b28ea0c3c052814f2c1e595a187c0b72f960824182c9d5255d08268bd8208843b0ea405b934b16be47743f397cb004219fc1ca821d05ae188c16983552b8608fc8bc8c97286a11c449f981f099e0c142998339225a388cb4a830f182d0ce6ab595b923560c3e18694d2860b160c896956b2b7246ac326830d207d08761d480b7269651d45af86d4841347743f382d922f25664339807b2c2105c612e92ae816f02dc98d83b3075e51d49318171262a099c36a4171816e4a143f587e700424c6c1d9876728ea08741d794db0a9606342a08171089e44c4b3982090b62498c18294350c464aba182d60709ae28fc90d41718a82152c98d92850fce51d410e94db096e110c0b887d10413246c9414171896e125c93183370cfe16c40b894350902188c6c98409147e32b46618cbf1e122f720b8c5b124c64424b03915b147e2fa205bc021016e05c410496990ece19cc1ac91448413008495387b50f7656341fd870506b207d40fb81f912ea48744d0897b05a60b543bb915700b601244a883b882e302dc30f802102e25a643b394350ce60d8c1d481b5096e4af467092ae82e302dc01092a70f821eec1fd81f502e2113c83c87770aa610b42918d112292160c818828321d105c605b87bb07f607e40fb81f5040a1ed43e092a70d22187c010867f072a125c25b8777088605c42fb86bb1342192421b92c3278a30bc9e6873d0e5a143427a845122925134104830502f60c3cab28aec861f125c10488e71a4615fc08d8b96860b2fec6018b4b138e2ffa104ccb3061e2bca0b8c69112ea1ca438186ff2df902de33f80b724c60ce431182d30d365ae4337877902e24c5423894df264a4fa4a7185ad09be57c451f92cf181a2e4a0b8c0b70672188c34d82d702e2113cae182090a6610b429185291a2228ac1f9928327a65e3c51f858316d22c62104c3392b8602dc31196b902e21a6c3378779286a0b4c16b844f28ea19fc1ca8305041244bc0ee95db0ff215e489f8d11206e4b1cac992970b8e47d459042098c465ae434d866f0ef2154cae1943524c651d422f83a90496002c007843b041244fa22fc2d328ea0c14ae186232d721a6c3378779286a0b5c010867f077208fc3c68d110862117c012981f2bce564c7af90bf252e3c24585478d8cfe564c7af90bf1e12321467c8ccd16165d6c67b463f9efe2fb219cc171089e0ce498a8485abba4aba19cc171089e02dc93182a706720ea4242842d1a2255cc82c448586720ec40b8844f016e51d40108553090a44bc10b87eb255e577492a8059237e517416a8293009217c2242d2af06720ec40b8855309c20ea405b9263054e0e541be84850ee24f6caa58409022a4a1c66a80e12b264ff49b98abd166628dc5874485aae65814b91433982e206d62279131255d05c605b817107520ec40da862305a6570c34d94352d720ce4b109324867351d425b82d3257a188c125800b04ba003c16b9263067658e419c912f14fa608219cc6230496003c931869b0cde5ae4a1a8553279a08260ff960b21524ed20dac171096e02dc9319475036a4c54104842d0a665014957837d04ba2ebcb784209836a05c41d884b7004208248979669033e085c3f3837f065a080c9f4899d05aa154c0a280488413) (ReplayFast.packedGroup 6 0x416209bc45f00261a7c21e86a10042052409b85072d1606fc96989eb206d06fe21e80130d42117c283968b132628f40a380af268e514c34f8df72f76486400a8089045209a41d481be95bf2e2c2a949eb9a22267489f48c7937a508405785072a6231ec2a988c725aa10b4a938d11119d231e63d8553085a532a34fd1eb00264d1c22f9453096e1a8421e8df708861a7c8848ae72f151a7e2218013268e117ca2984b70d4210f423f978b06ae0ea42889317255d09a613491a52b251446b278baf25f1117e8f58013268e2c5c21e8df7137a1a8401085110c4647cc34f962311ca19c4463844f101a0ea422f87c6918f4ac49e6451180262c5c21e8df7137a1a8401085110c42533c472880d07521f1c281927f18563502288c43d00264d1c58b8511075206d2288c43d06de004c9a38b171bee26f43508497088612dc288880d075244bc4f5855316e21afcb2793ab25f24424127832729fa2ddc56f88c696ef02bc95a8c51287e0b2413e8e0696e3004c6fb843d268e2c5c573c3a90da927ae299875707921fc435f87bf9f964aba288c4b7087a004c9a38b171bee0ea495e86d487930f243fb445f8f7e1ee49f68a22887b004c350931b0026117c9a3843d162e0ee4350814f0a8a278c0108df7101a14444de92870a66147451e89eb2a460fec0fb839315ce097258bc01318991446310851122552b9e97c8443274d27ae25b922a88bf004c4f5845e95bf5d3413e8f4893d74c6c350445fa3d6004c350978b072a27ac21e867f0ee2117a4f5c013268e4b7c20484d7077227961be92ae938b0444924496d841e4dea463c0ed17263194620888b18d1207e0468c3285ef0bdcb304603aa9232ba294d54b1865059ea9195b102ce289221ed32f0027004c21e8529003230841d482170c0648f416a938306de44bc95387e724c64fa419e850330ad180e0098529184200640ee89eb0a523084009843d042e0ea418492a724c510f68f580130a520064610843d05ae48e428181dc887b004c21e85290032188434d86730cde4fa4b5c8c211abe0b640539383103e10243b885031a0a32ac3018d0715bd180e3019000903f14a400c843d0c421a6c33982d92706004c33793e9042e308493193d503fe140c0ec4557948e097a294d2150025135e26b8b771e860d2c73d44d7a0de469c79a443da54e004a156c7e9181d09a64f2881e802714a4a3a92632f5a10f431182d30d3619bc13491fd04960064005800f07ea0fdc9c281f503f21fa41e880132f7e09745b890de84d314a421e86230d3619bcb5c943505a60b5cbd6926323d60a9c010833f304608fc1348395003230841d4835512da0ab424b8d11195a30649ce842d0842135c18789c51b950ab691c84e128ea096c311869b286a5eb433f844713d613ccbc782ad1f8e271460b88e7062e319a134c529087a188cb5c943523d60fd40fc8269092e2c5a134c43d0a52188ca1a82d707ea07d40fc869b0cde608c19f96b923d609a491c915f15ce13842d68d9509e6155c8e0827f206109a621e85290c4650d416b83f503ea07e4a3a926300265ae4bd691eb0042380c9e68c25118e579c13490de9c0710f4311852928ea498c1fa81f900260fdc3f481f72d7250d4bd691eb06b60e3c12d93cd21be09a4473443d8a525eb48f58e03003218846af869b2d7219cc16c948f28960104055873b087a01cca53913f1df5380e29497ad1ed914a68f585292f1537ee7b6925301692cce5998ff896ef0d341a48ec086830d048374b339d460d2c80545298a5200648fe8529101a308400c862116ee1dc459984090f725564281841f0016003c5f992ae9a2b4e3419a4b778a5220346108021003237ec1d78447087e112c8b08b7715be53d25bbc6210d221d3c5bb8a230a06240c2a98edd0b512dde9df82551a29117e65b8cb31006117cb2491f500c62dda6fdc52918c74c6c1dc4529a3d60ea41d9833f184200646fd8b3318c60b5c16983550a5248e2631ce0300312cce28e880d092e567c688452989e61384b45880d07f607e417f851d1fa20a9c223959f18220ab463192c71f8e2ccc294839e9c07203428e84470896567c6888dfdac0a40da6fdc3a9101a1a446108021003218843dc8dfd2e3a13e41b784db24b6170435e8dfa9bfb20341d98691004200643108503087e154c60796c30a5d37ee31b8641255d378e010801b002e0caca4783271bba4b0ca404dcbabfa34e26a0c00f008a5b62027d091212e3eec0278f849a4310bc35d848c810b06740424c2ba7d230aa683d56305fe07940554d0580822b9c21e81ff03f20764a4748eb8a92160c21f855111d612346884ced85ea4b8a670c549270532b6010981f195a3442667c2711cf925b634d947524c625b4bbd8012999b44c48848ce0995b26744a7913e8a431cfc0ad953f0a4132a671080dd1f5d055e59981569397037471d443d804210f44e584b699470d5cafc4ca1a9c20684b004c9b85e60962631cae7227e344481b4ae7887a2b9a617c1350f9930866ca801898330084931943527a23442606c00f17e752ac2fb94ae87830f0424a4bf1801e0cf25f6d1eb0b612fa64ce849297ab139c78e4bd389ce40425e8c72f2a852ec673794ff1d2d2eaea27825c972f09ac7ce4afdab9e48d45e994ba955713eca1d4019a3d6006254ecaab061a2a7257cc73f1941)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc62e488f911ea221444682f106ea018c5c74375832a0f12178d31105e20dd40318b7885e333441788b8c8aff15fc4ca89cf80c62d3a4cad88511f222141ba80631691050658a8141132a2c0c5548b3d097a2c424cad885100623e4442837515fe2f5c5844141958a2afc55b8a990ff6050243dd33511d51e7e4e78b1e89a34dc4268470f8d1e1b9c36f8efd12b61e7c4d04433837e10d41b7837111d61a3c34a869900424ccc1d483b323d6205c0fb8553055a2b7421983290e1e21ec4ca44338d2a1a3c156895b11de10cc2e095190a5d26562a994370a5e110c0da487190e20baa43dc43f0a5d10d60df88eb0d1e1a5434c8021022a4cccbe8933507520ecc8f58817040a07d40fc839506ae0a7421a84f7128e21ec32986e5088a2e244ad94d92312265416a93f713cb161485c499585b20a246698995303a093c2c29167123627dc7688aa2932b096c59490b9217a27dc5a682511da121ee0df88eb2fa20d5c34a8021128e4ccc0fc81f523d60ea499a930b095630ac16c86f30ae212262c280b6886b23ac99a97d1037e0ecc0108817266607dc34c91eb0aa62b7414e83a9086a4e2c05b4435816e356c8538b991a7233646168bfe84d31fdc3248968837f09a447586950d3200842a597d1077206fc21a91fd089613cc98589e5128d10d60df802111d61a5434782690a961a64be883b90e9e4ccc0fc81f703ea205c99a853309120b54a25948f257e0fcc97186dd0869122634a868f0e9e4cd4299854509121a7432986dd1402256c4b485ad15bd1a7640b844f261614dc1f986b50016005402c824b132a5202244d33303ea205c99a854b0a66151434786950cfe141c98c89e307e6194c36e8b89140225a4a82887b09110fce2279807261506fe01088eb0d2a1a3c134854b0d325f441dc874f266a151433f86e5141206fc16b82d52d5a0fca0dfc02111d61a5434782690a961a64be883b90e9e4ccc3728a09102e1b7c3fb84470956125c1ca81f903ea4cd429985450cfe1a740df82d308e24afc54f84890c7e402c1858bc8953f2bc446bc8d715722abc58f4951850641320dfc2d908121bcc65b8a9f0a2e12e40df895102f6070406d89c11caa1e74aa24a9f9bca122234ec54b0a66151408a8507263213dc22f84650ae221ec568869d0381282637386df088646ca4e5c5ad1d72434248dcb6911db03844e5487b8b0a3352134c8eb04d223b40c79332886b2e247ac4269923623ac21a88ed0d324ccc0fc82d3257e48e491e91eb266a16c40a781f703ea205c1ca867f0042154c56e8899089e0f44291887b04d1246e47586e50dbe23b434c933303f210d416992bf247248f48f593350b62053c01086950d1e0ee43a788170cfe110c8d9847104d22824c34938b214e246c5d34a09829e2822134c5b1182e09a4578830f06162f2a21ac8ed0d3247ac475933303ee00841dc8a9f102e1a542a98add261614dc21a86b5083e10fc00597032b512b7632984450dba441221ac81711324c2c227897b0d6a10d40b84a9f91d61b9436f88ed0d3247ac99a85b1029e4ccc0fc81f700421a5434783b90e9e205c2a98447088646cc50d840912b6305c89a95c918422bd2476d7d111d7004c34cc54910a61dfc476869910a61a5c00c841f0016201c91c940311d61fc46ee92ae91d7214c47686970032008434c86910e8a10fc20f800d001647ac40384472a424e0cbe297d515ba288c7e894c711d523b660c86950d1e19744078a9f2472107c223800b11321bc46ef88ec953f306434a865d26665f54be2940303f22a7c169923d04964afc005800f251230f46f0930a987b203c32e854d0b6215440a7853f0dbe389451f938b1f3e0c3c7784a9f98321974a0181b52faa306432e85512f8a4ccc0fc94030a9a214c1ca8497153e30ae16a944b1c524aba54fc5b1029e30ac9c581c1153d30ae0a797e118430a0c99b4c1990a600649c197d523fa495c16c4c17996632bc2c38cb8858b0bcc1624c158c3e1cdc0ef93690aa61c0c64a4c13885e4b12607d3fd169d2a361ef8cf08afb4b44a37457b8afa15ec6658581198d283e3468a8c8563283c4dc408b8562022a4e0c9c11b953026118957a97d71bcca6e4be180fe4c024b9c02125851aee06793788cef014464d44378d7610da2fdc5fb12e50bde33b82f694ff08d453f4b0584662c125efc2151bcd2e9e0a78ba68be308c42f84b8b814a3d325bbc7e91c352dc629c8bea8cd7440c3354b1792d24472492c80912492b7e40b8ecc951b08c45464a11807a28424fec1f513f9268e03c89a281af03b406b43ef87de4802045c343011507c607681f095b7201c7b04ad983563d9256bcee90dd92b2e6048c15182515f62be8cbe86574f44247832b13392a6e65085ef245110c62188be8942b0fdcb8283f48abb11c41aa83f70aba0fd224ecad92c4e2b5c24e8c6093d70a0c50a91991ca1173e4b685ce9327203468c4485890a113a164cf2504fa0b22467ca9b15963b4456d48c7986e2f741f38cc28e9b25840ed469f987a2f0c2c58c3888bf0034a97443d828a04d4012426982f65d245ee41bf97be2f849ac8b4682af055c99141498e9a1c4429787e72d8504de080852e802710f400986a1226647ac22f8d9500264d1ca29869f087a1a8409b932f015e31ec2278adf0292231c4678a3d2a4d05266ca9453067e) (ReplayFast.packedGroup 6 0x22416486df141e0d64ac6980a89a34ccc0fc822502921b7c04a802101da126c1dc8925226a471a24dd33303f20814112844d0886052425884ab0dbe0dd495386930d1a20241ca809500420ea4957824f141e126c08a88cf097a14740e08fd10b0614cc5e28d2318ad12f63dc8507260d126e404836f1dfa484432289a1079249ec00b8e2886eb4a9c349868d10120254010965525be0d54005800d06c60ea41d9958d2666549c0fc92bf1c5213b44c985530b32288c39e91c71e4e0dd4244cab908bf018c5a5437586ea0f6c5858063170d0dd662b8c271892313c62d8c55100654f2104c2711eed06a61388e18829302543508375089a125c25884ab0dce1b7c0d480952a6a19fc9999335044a07e424493cf0772126cc0e9777257e0df433981490546117c104449b877254d49e7947b09364abc12e837d070a00542388a2b0541126ea3d930d01124abc12e945f13c6102434f80b689134ccc0fc933503520254a3d83a9053a5ddc95f80c90ce60a8c0a4c7d302910a76a3d86d4835306a430f85051ed106a604a947b0cfe00849999335044a07d40fc829d086606a48a997771bca42a4a4d878306de102491d41a995ce0ee40d497f70fee0e1495741a99bca06a40449232886751ec351867108650dd604a86a1089a12c425586e70dbe122431191d103ba025435192df0ce619bcb2a800d299651eca9a836326660ea41d98a2b03ea37bc3ab85750a6616141ba4489812a188cb2a800d299651ec21ac02108674ccc99a81f51849100e2008403216d0ba62da85b90b76351a140c2e904fe453a13dc28120663c6c13d8fee87e7290423243c5861631da0a0ce5b01b640da04ac141012a5e2a054c03d02a102560a0931b028202541e280210f6a1a446be869700321eec30f83f3278a1d3c916956706720bd405483fa87e71ed43488d7d0f760ee4604896f30390f160a0931b02825e2c04a8777004202540a08691078a0fcc34b80190f760ea48f583fb03ee142460a43f38d2e006430f83b906b21cb4ac6938321d6107a1e2c1412f1602540a086970032142491c42698a96154439a414184d202540a08f530a9241ea1cfcffb1d2a13a48024339a70648e416c426984d2050404a97d528dd0a2e90a858484d3025439382690282187c14582d71bf50a2e04a85052d920a2c2a2850d09ea142438d87270282187c0109475286a5eb45828a711b66161418790be851702542a282690282187c14542f18fd25602145d6b926521b02134c09502820064284962e84cf1e243c38cf2837f1fec3d54141afa202540a0836517ea02542868141812a05041339335037d099e3ba86e30dba391a0dfc141012a2fd404a87770282025430f93cf0dfe0a2c01085090a66152c1dc83f328961a720a0c0950042050432986e30dba1c044ad4141a3d64cd40a04157949a50ecaa14141812a05041ac8baf06c605262d68488828302541b193332faa0ea440b81f504ce1a3c04a861f0dbe12ac7b48141004213d497485710e1e4aba0a0d19d21b9025634c80950d2e004a08bc3cb294a294a04ad1eb004223ac0ab865312b61b7437281bf028248f416986950d3219fc178879708961114329864b27ee5f441b08355012a08942a987ed02910256be88395232200842a5853326664cd456f820503f215e44e594d90e7a02545b08117206e32a44fb8269139e33d469c8b9919b20ef425e4269893654345c84117861646aa04acaf7022e27dc04a8b2d15d22c0c5278b3c812b10d440180952551055e0df814105a647ac2ae82f111d606fc0a0923d05a61a6443d83c50a964cccbe881f906c24afc1348157067261a40318c0e86730c3c0bd806306164ff45b5415784d223ac0a082d30cfe1a640df923d05e221ec1e2933303f24afcbe88361072a07d410288170d2a00840ab84970a6e46243cf830f1571055e2a583392f8e055c473839f0ecd0ce6299854b0956111c08b851709720ce41f7c9eb27310ce619c876684d323ac0a082d30cfe1a640df923d05e221ec1e2933303f24afcbe88355072a081440b85330a961a5401085790b5a252c98584970956110c08b82691a6e273c4438d25191a343c67a8d3919b21ab40ca87890ff60fba134c0210b9223d48d782691a2633744448c9084d323e449588030866093c134873d2fa510ce219806316cd10ce47a91af06164aeca2b4117822e2cb459d8ae9157e2c445548b3d164e1cfc0ad81950f121fec3c241178b9223e44428117086a10cc1288ae31e122bba219c433281633f4553443595fe3c245844433966233f458341178ece2adc54c811715650f1691c85b126665f441d981f906c24afc1ba938b18425d221bac553102e0c3c1ba849711da5f1c2278abb0a462af21bac76730d2137a178c1bf30a623aa0a0c1bf11d6008421a81410ca61b8c36e8efd12b5050621985330a8a06fc21a836f11d61a540108141065223bc99a930b0956111c2684141837e10d41b888eb0752205c0a0844704cf4c2c44c86b50f7d0506475881710f610cc29981bf086a0dbc34a802102824c2c1f985370d6a0054a258266828321ec47584330a8a06fc21a8371075239742bc836f266607e410288170a960c6c1ca86950d3219fc01084970dbe110c50e8a07291e378c4ad82d90fde1e0c3248289049e05042bf82f11a7234dc3fd8bd719e9)) (q (ReplayFast.packedGroup 6 0x1f4c2c290428577575c96c800d04890a7e14f82ba82e3145c40b912f102e4a446a486b12e6e4ccc0fa90a92bae003400a824502e1188e01f824a879309c4823421da66a113404c8d490d5e205c94893b30a92152c027802107720874315896705c6512cb819733065e463210ec04f0a9615241dc844d102e02649488d4927665cdc10e82d1291e512c01f93332e06092c0fa81f71f99087604c844d1a924a7c40b92910a92152c29984b1092e013c1ca86450b0a16b428b84b907920874311830b2085191604c844d1a924a7cb9b84b10c8a537c0d595852c7d191604c844d1a924a7c357881725225cdc25886452b0a42ecb1f464581320b7a311cbcf1922324cb3f8c8c843b2bcc0318b72809f4cd440b821d0132008402784f706ae188c32c894701321bba311c3611eba3efc374862b2b0623ba301c73f16f917264b6950a809f180c04c804f043a152c2a286530cb229bc3779515004223bc3b180af0c46272c2e44623815e0d5419484ed859a13b2301c21d01321bb22c9d76f12da2ffa276cc5d178a312451b8c56843b152c10e44798ada118a10ec099089a180c027964707520264226973718e60d541b084ab0962125c02793351a9213b499986af0ec61ad40fa96871bea251410e84511e4e46ac61f8479189d087685485c8809f026410e844d004219642c9821d009e113404c8659088a15142a58355136200844a98851266a23cc1d4933324421abc35988ef129607d48c485c90c0a11842c28f30809f026410e844d0cb20084027859390a20b8c47993330d5e31e4477404f8132087422686590ca611142a285490a96013c40b9154809f0d5411f802112a65cb4325839510a24cd447983a924421abc4a588ef128e2bf426684610b0a164c16890ed217a013c1858b2515ee0f7c5854593a1da246c7cf90bd04a22c0210ec545013208742c9860389da4aba2c9c0210b251726b64817b0911164e1aa82412e6e492c6a484ed1296251c2c98f7904e240fa10ec0990dda12ac2a28533043914a6141960c843b14a416d86f305c65b148c1836f05b65cdc92593351a920ea4a4786b5043a2f845dc452986aa0d8412097372496008427685290a2e15742c9d3351a92161426688ee8abb0a0c5cb45299296352228ec283219513b6b9b8d49102e0ea435a8fca893747ac2a9434386863a42054d49d0151121674a86791e250f2658d8aa3163e4d6459142fd85fa2d6a1bac0af007a3d6a17ecc5b187e222c62b42c98ac654a2064c9b30ae1026604c877f01321ddc04c855101910a764d685a68293138c81e40c98192113c04c83b12262052404a92df255d032604c829d012a052406485490a9a1db440383b125be0b2451e92a7029e0bf4bf089ef15d65a2c51742fd8ec628bc1ba42c9a5be12dc9578a230d7e190214ec4d10193026404a8021101e12c436f814925be032434686930e8a340c2a487790f224cd416440d78812180c82140c9829212c404c80950a92203c3b68a2b0dbe1fdca3d92df07620a7406480d705460f24984879d225e0b262c180b6853b0ec496f829c82930ed404c40d7a57e37b417e409981324c6c06b4099890a026404a849b01ae12140a48365254e455a0a4c149089e121406b87bb0f6a026430f809505924a9c1fd91eb12f607e427689bd0e6d13b63e0871712f22b1c05795e685930524227848501ae1eec3da80990c3e0254010872d0e3225ec3048b050cda13b4ac382c889db2b1c1d48dee890b026400940d789a202660a480210132187c06b86b50dba23bc382844f09da57742428225077113b604c80d7012a19b430f802112ae1a8a242c7f32c720e4c0b7980681af02640a480950042121406b861f2a6a1cca242c0990292121440487190de2194c90844858aba0524985443381ba38c204cc09501324b7c21981490042035c35a86dd090912f6294844e81af20243788653124a318a04cc4330042147432986dd124a4844222895d0c961a4c346880902920e5404a931b254e47ac2e08a01140e1f1c99984bd09da1cf4ac6857903f208dc936980b17c6536406b8b9916f62d9c5ce91c71006026206bc0af01ae018c57b40d7a38e40dc4fb90bd2a1a2c7c67a80d718ad147621986931012052404a8021089e605437884852caa0d54005851c8aff31046348c6b186e5f0c62544ed9dfa1d5c54344338b26025496f84ed0dc6194c30b8021225e47ac99981f50afe3b3c338843314ba27922c9c4ed0abb111401084ed0ca61b8c36e85930aba052404a85330a721b8c30b8ecf0ce619c48c88021225e4ccc21981f514ba160c8e38f308abb185cadf855d0c12111450d459389da1b8c32980951d9e54d41d48ab08aff13b437186dd0aba0254767455d8ce628ac1c293f68a53490495741e183c25d3228ec9470a46601a276c0952a6a052440b8021261614dc35a86230909137e3a9859289a30254350449ba5de5f320a4c095029202bc9978149012a591a164c095137a004c30f87c12a76533c0bd81dd24d505260a482c9101a0fec8f5801303f202544de861f012a00846fb96232a3e4f321bac0ed15d60a0c99b8c36859311342218149096212ac36f83750d261a34404809500424ccc11281f909a20b241dc93c5124a1d3c6f99135141619247a5945f011214a2164c4d1089a110c0a484b109561b7c1ba80950936) (q (ReplayFast.packedGroup 6 0x5d249c59042860b4d5418285b10dce44b4aff938a835b4d540d6900b208e1926ab5864d2b7106b60d69355060906b627080e701ca1b9cbd7802f082e227445487b91c52096c70b8017035a17d42aa864905064264a218fbc8f730a0cad14305a3560c34adc42f1813a00841b7862b05b64e34182890117c24bfc02991512b9e0bc23cec549029d1e6611196f28f2f19ec150459f8b3e1f2a3c2c7f7070a2a4a0c8c21503b604cc0a181908ef3112400c4767950240da3abc3d3033e50923a9c6cf27751d3e2f585ef1c2903ae10a80eb03a91cf6310801880ff0dfc03f82028e67343c9988c8c8e4f314462a858118b90c16118938d05b60c1402a89008e1f1744ba446ff8d9e43e2374d3d507251a7e2938d928cf34d54335c0192c3518fe53d90488aff53ec1e5457b8c7e5512011c525004513666bd9816843717444c141318ee612f206bc0d726aa04c42a8971e826315ec09884d9014a026c050854b0436264449b89591e1a030c508457ba6aa154406b979d026213640528ca71d4a06342a7854b089a086c077919f2bea59848808a81076612f48b08c32897b27cca144191a1e60722097c57b10d5035e2a881310a96086c0c880d7027604e409780f1286212f20c8c1310a96086c06b813b09b250c42bf40d78436035c0988997032112f68798a1081af035c34f928d026202842a0854b0cf212f420f85eb0cd64aba25ec0c7097919e606380c3026202942a592390cf259ea34fc0d701e115fe0728a1081af063406b44d98262563cacc80c101863b5206bc4470d3e039409880a501421504259854b04364d540c38a1f144a0aa40cd81a109b20ecc12283af254e0cd423786a101ae03b42bf469f992e04c2276c0a5192d122e0ff96972f01103e850972e82634e142a0854f0262152c10d848b088e112c01083b3075e4d2c8d0918723ba47f42d895f525e2326420787e709da0964267858310d513b60609817136617b42fe9450891715442a781310a96086c9aa84ed0042122c34f979d07660ebc07891a1230e4774a3b922101464bc4c0b87e71b0a160c85c469f8a8213b422783b3075e03c48c991310bd6188c957448b8a9e152c24544ed87664d5409880190dd20b6c0c382e31c0a03940c6821b075e4d2c34f84ed0812153c2a58c170b62113405b46e98d3e0ecc256844d026206342a0854f0a96086c37480e50c460b442f585ed0bde46746c983af26964774a1e85b10fce1fac1e68a3f0ade4b5c9c5904317561572374c4ad089a4d5409880190a9e152c10d959905be1bcc1d7934b061e4774abb87e70aea160c37146e7a11a0a0c7fd45298a525912371c55d20851b06a628ccc8d5b333c74f469f8a964d2c237469d80de5e1a34cc4d30045091e74a900309ce3fea11dce811f32139c7c6418197aa3c52098c551283a04c410d8187030200fc71341818436091c07780c7233e0634098854b26aa08ec1d986992866153c2a08f2f13e650a40c08c5f206d1a661238c990436467c34c418193e650a49a895a1030108ee10d82471932467c0c381311c4e010411d8699875e385c957423b81da086c07780c7018603048cf817726aa0354971979d088a4d1cb3084651dee299c0269173047620aa34ac021220224fc1e9832d2849091e0988247076647e2123c54f0262061c10d8a17075e0ecc22680e5031a152c9f794a31c4e01042a095f5255e38a412f8bf30de617d42fb84992636302c1518d930812379451f88c6827f00f409f41318aa2153c078844d043603a406180c12b56091c0988f6c848f0ecc0c6935501e2113410d80e9018a56642a586952f0a0914123936d001e17b42f78541244a605c01185a90b0628fc797926f207d1a5610d83af061e4aba2bfc7cb147e15fa348ce6723991a3e5bb87f68cf317ac9be46498102119224cc5eb13d1060624c8cb7178630ec6118c390c9a060203fc07f078e36fc9ea42ad855a14ba24ccc351872126461d46458fd21fbca7893428ad30ebc4bb4517af5e432c30590cc89db0f1c68a42f185e21822266c56921150eae51281d903364f541d5833c886b34dc8f48d0e811719a404543efa6c6486415187990add0c3eacc917b1c2d0c16101938d17c10a7e5a18b3a843b0fbc18741718702282a027c17101320084283804f10121f0c4ae9736809f05c427b85070a8a15242a58533009e0a7c0108099102e1bb43778659128e0ee40108099102e1bbc376865911de0cbc0828851225e4ccc0fa915d04390a7e027854b0a9205c427b844d013200846a4829f2ec218ac1828946853f113404c8d49102e4a449d983b9266a5ab44f182e32e0648220b8c171053e026415d42dd92ba3efa15dd29f11e50a7e40b912f053e05c404c804f0a92152c37688510a8a14cc10ec5850b5a0874a25947725c642e210ec3951236087214fc02102e202643768659009e15242a588172e5a29bc3fb88ef077215142668c310a2e1c44197829f02aa02bc276429f81321bb41dc8a6f0042196440b972d0fee23bc388832f0d5e214414f94772e650a7e04c86ed102e4554b968a6f0fee0a7c37995d705ba0034940429f81321bb432c86530869087646b8af282e3026440b8171089a5cdc3e24171902e0874af2844d013208742a4854b0a6612ac2588497009e35243578817252244540b884b909e2314c14f8a350576) (ReplayFast.packedGroup 6 0x1b44348831121e483404b83df2735256687786c30d96006487849578cd2199c7e2495385063e8a4a5d00b14b63c9249bca472ee124969aa844b0131246e3c483df25c9241638093609207038459048ebac2e3aba474c02112bd23960108ee091c3240cb2e48df8e0a0d7c0b38dc691af4a7c72248c7acda571a405c6ab2dcd0af615e919c8f931fa450c479fa69602523cec7bd0f6e1c84506865e8ecf1ef43db870128351ba67a482651f1d1a561b3929c8c83190491086ea86770774a4e833a8b671f2c3e484990c4e23922b4cb9300c62c62290c8010a41052680d8149208504060808e04864f01bca8e43098eee559a0a1c14300910b0e2f785eb199252aa0f4c8090c321ed434686dd16aa506a0cec6c90d0905ae9aa804e82133c3c1328f6a816b12bc8aa4057a54e02d495791eb225e4cd43f487e7102627ccbce810903d2067410095db008a092402b82cd05860ee41c9952327d25984068816a858707fc16180b484930254171419da25e204c99a92af13e64a9c0f492a502125e743f591eb042e02d418080e904920ee4a1e91130612080c0ce90bb29020224563844d088a124c3b34309830629f2124c24903d24cd4957912f102627cc3f491eb042e15a419383088493085c084912f10264cd495789f303d21fa405a8249027a0ee418481fd2d410c2650286e88493085c53e8a350a964f54ae841e982124cd4957912f102627cc3f592a7042e02d41d481e901d209240a393fb2d9229f49ff8309033a46542878049130d092695789f323d6358400982e3059a11342228b29092612720f4c0b502124abc99a912f102647ac01095db028604cc1b28045133a004c17182cd02d712742184109816a05ac1d4810882d705ac2a5824882d747ac99a912f0fd2204c95792a702d6231c594821703fe07a40ec87eb016a0ee42d9899b014a578440597ad0d2a2a022d9cb291a224abcbce879d091a53ac2d9479d888a4aba2d9d2af2f3a1234a2285b28493085c0b581ff03d207648978813266a4abc4f992a7254a5e743f591eb01ae11342258445165234442469445157a4b3a0f4c16b225e204c99a87e923d6008405a803d008a07a40c695c1077107a60398021087a033c25b824882d744bc4099335255e27cc95392a50fce47ac01080b503d207f40b58183007a01140e983b90026237485c8079013e01dc2ba91010f3e1e1e0318b5a864f02d4b8783b882d707a48978813266a4abc4f992a7254a47ac01080b5064e0ee41bf816b02de102483a8771086311345944327830e02d20f4d12f10264cd495789f3254e4a948f582170406281415481a1038e4f5485c840913550426957844d02124cd48f581e901a20314124cd11165107a6084912f10264cd4957979d23d64a9c10b824900ae54cc88081e910161e72124d12f10264cd4957979d23d6008495380a5012a029c16d945b2cd226bc193899d049104261d9912f10264cd4957979d0fd647ac01092a7042e0c0446380ef11ae1e1c9268095014e0b6ca2d8a052cd205b44d7810914d610c4124cd11165e09223c3c21701de44bc3f5830110264cd4957979d23d64a9c02b95330f0d235e957979d06ca0d5c009911328b60b6c3c3d10103d32b1c1148248826b14cc9e0409b8e7e1e1c25d8b6311be2384474890503d24ada022c021008a088406b83fb102604d404d80c10186031449f8a7f0266041c475409b844203a404d81c71c9504d611083fb10260084022891b127e03a40e9813511ad246e11083fb102647ac06b938691d73f041dc48d781ae574c2a948cf89ee5052189c0d701ca27f47024135828e008406b8221026a5f241dc40458626011401e804305c6235c46748e789ee4e4a46bc03d044203a48bd8043001a002c9aa966129925e7495748cf808a00f4acc82212b56170c078917b0966010c01e888da24a1e769aa8f2f10f501169aa80450cd50c4e18980d7076a1e72189d355008600f40228313028a4a9c0a180f100165f2c44688c7889a4aba446d17b26aa4b8c39a8f2f14650c4e00c82e2826b04d40a2822101ae24fc07489fd01360c4a443d1570a1a57ba43dc0d726aa316c62c8b5b18ae2a04960428f8cd20a3a02bca1300ad21ae11092ea9057205c94847ed8dd61abc2fd973715b51f1eb3696148c0308cc0b182a30542180451247bf85a61efc8f987c3a6aa02623dfc2d31b151b9e34b80188dc743941b746d59fc209f47874649888e02622aece6f09db09f474f44cf870a096a187ce0704fa38f20d6c4950a224b9a058c0b1035a325a182cbc10aa506b61d480b1042a44bc5af87e7035a067c70b9591255d06b605891eb16be039417e8215092e50941828f3d274641248059047035a0ae41388f66835b035c0d6430586de4e3419e85f70da90bf627680b1a69602c20d6cc3f05fa094461340b1835a0ea41878b5f1e7a0884259935507f61f9c05895992b224e8c82386491e4d02c679e91f301ae528c8db803f0bde02c4713807900ea05d497e85850b5a14cc26e8a3f060a410a187c1ad07522d7c11082f104b24aba178c0c3133106b625981ad075200848ee87e7101a08848bc82e3061e295416f80c1018608fc8648025099e607c2c286e2835b0e5407280e707522d7c9a583fb088e0bc41aa82d108e206b2182c5b1271615720d6c2d1095a12cc0d685b1060a)))) (q (q (ReplayFast.packedGroup 6 0x4d54a6b407d80fa2674232413b820a54e40a8952317d6267409d48e181565b1405748b390a650ea10dc5d109e2086c40685b0902b0cfc8fe45d78bae1ef42d847f3956a018c5a34101807a074c3f989e502060404a4747f383a600f44c3469f83a21a7c154478ba33e4a820ccc78b0331101e01088b28727101c1c9470d846623820b3c61122d504ee09d8166816b205405a44798fe61c32162c0cb2ebd0206040847880a301441624403880a100a34dd3550d3508c61188bde865708d4195496bae2658ca3ccc0211405043608693908e9b00843a646f1a28a56ea26ad1eb261112be1199266892712bc3598815091a124c26a80cb0e0e4dfc278852528c90b669aa82e30d360b62324c6f10c921baa0a5d355137a1a849c1814b0f322a0243bd14d2c111a6e9a5869b0d411cf600c941c8d3750749a586730e7a1a6a3dfc0c512e51a1628192ac82971884338894f029507c63fe81f0836317dc2f58cfe81eb03d4a4981b0824b00c4ab081b7000e049231ed4450ac217f4bfc84dd2abe042a18cc3190f7e1114776431990ee18f43428eef1dbe0c6475189038d9a240a31ecedf0c7a25ac078463d8c7a113a4b5ca090d0a3bbc31e8ec51d4a3a8c3668a0a90ef11344ea47bf85063a8a342ca09247a3a8c70080db063218f43428019072a3a8c07692df0d420d548a387bf0ef2498474783bd26962b32342cea304fe3aba31ec44b13a90c868c4896a86333a8c4c2844b1d463b14135827f1d0a3abc31e8ec1140e38045068eef0c223a8c06d802901da1b0c48486851b22227445388a10bce001c43c883310ee243c000868707ca0f7c19083190ef20b941be825a941f4d048b44a079d4626145038e7b0c3a00fc22580b3141a3bbc76286c314152836751828304fe3bb44928eae94171844153802f0d0a19a474782d1141339ec503c2751d4527deb2f94b5092a1fbcbd34055a896014402a82a893574d5404c97d0904b003403c8bd08dc72f148d18c56856b07745e2413d8e061a7a027c04f015d015e0b682ac809f00f405680790a0e008427b89b91f1604f40a386e30a1a142c29985450a92013c009973900ad013e027882480af26e40e681c706ea0804510803d2b3602b414682b50706015a15ad21f0fd6128c688907f186626ac15a46e3807a577c4fb86e3015d280639f8bcc8dc7110c226854500e6143428584f70dc6487c41287eb27991b8e0a381cd00e60a340108099009e1b8c31589ef096d27de01e80ac93df4b8424a487f9f86431c86683bd0f5221fa1c9c22d28e10e36920838c851b0a341c980ae8c7f18fc821439387260d8490a4393851a47e21c5c1d30f950a3616889eb07260d84120835b07160a324f4c50718f50e2e4f783f50bea07dc1c5428d87260d844f591cf13d20b4416b8087242a47acbea978b142a0fd41fb81f50fce0a347fc83c313ee0e9c1ce8b4917022a845bf8a0116c927de4fb8b6f155a2eec5a98bb71403162c41b49f78736018c58343c3878649445df43c3874e0e745c2428d968227dc1e1828d2df6522a4fbd2c7074e2a741ce831717010e4e4f5839313ee4854be283b8872727ac0108a012d5a0b4401e809f225e23743f487e707264fa48624a0185a227ac31185eb23d647f494e91cf13d200f44fb81d3038e07346179083282a4af468891eb096e15a40a489fd850643ba4fbc9eb2d5927be90a83f7142a538c3f4968893d706349c249e9afa206341b093352d592796283814c93c74e0c04c43c39ede41ba0ccc1990785273eaab8393014656aa4ddc5f50bd602549aa869a933706ecc044191992e5664ad5819082c7084c010928b249a029c0b14999891a0bdc24746718ce226ea047c06d006203dc0db822b011d22ce0d3921c82bf49dc0af41f18d561a0c0f8484587da21123a3c2e504b91a2e87b87470d1622ca3a3c04d088a434a345d0f70e8e3e6c0178611082a227c46284110d16520c840468b82ee18f430e868b088a1dfc32f844d0d864d5402790e7094e17142a98a6f0a5d1d1e135903c899f1fbc3f489a1099d1c363f4838114c11b8e50b807706fe1c322d2c5a5101a085c0a387470e5a1034b649857247a1b8a4cbc27f20d52656a2582e2932714e45ff48458f1616dc42249918f8214145fe953528f619b4a33861f055e0c42337d59d18210abe33782ae930f035c0c581852921260e1b0814e8ef33f943bc82751e5504fe0c5813e866308bc120823f05260cc49334977904a02ba4adc0d701291de67f2877904fe412a3bcc95b12ee419491e898326aa03c43bc8ca69307256c4bdc099012a47ca4bbd04f12b648f4721897720a618343df8fb9056e01b44bd86a901aa192482e497ba0a636447214979a6aa02524bbc95b247a47cc951809492df4b7c4aec7c30031256e4ae89b112b52576827895d12de00fc940895b92b641924b7cea920ce390c16781b712f2414c3088909114e20cc4bb495d86c225744b7905312f33aa48278e43036e419c91c850320c207743e587a9180925de9fc800092df0d84754904f12ba390c0db9067059e0cfc3088ea92a3a001c037806d117a276482b8fb91ac641844b6c561298925764ad906512ba113482e495da0ce256c83291bb1f7219a47f280ed06c23aa401586cd12be2574829495f8c221a124aec95b089641924adc2831fc921a6be580b0812f) (q (ReplayFast.packedGroup 6 0x15845284123a6aa5e74b8a979f08c902ee33583630102412405ac28321fd020610d80bb01020efc4168a5d01ee0d8c1b0833f203618444cd9043024602d494c84e12492242444e913b02fa40b44338fb71b563904167832682fb25b431e8fb72856390205ac08106c6086c80d80bb077e297441681af036e390401f8dab01563edc03c80b48247020410d8363203602ec1df882d005629748ed889d2276048c0d781b71c8200fc6d580af01563edc1538067077a0a3a091c08104360d8c80d9037105a00ac8ed88a7108202ec52e80f70cd60cfc0918223048620b452e80f70102086c1b1901b206e00ac8ed88a710820cfc091817d06c2184494c9249113e231444e881d077e266c8218401017608b41ca864b0c3a11143bf9025009a206c03382f90d86018c25387c71645090e4168a5d01ee020410d8363203600ac8ed88a710820cfc09183610c224a64924889d103a0efc4cd9043080202ec116866b04861874222877f204a013440d806705f22a147ab42f9a04a197cbce862d2ada488c2144243a06e088e3768a5300c62c8210dc0810cd60d8c22596d5088e411c31f8a61206d02ee04083bf0cd620b41b1836101765b5422391f3137a1f2c821863f0376301205dc3630102406c121803f0cd60d8c17c851701020efc4168a5d06c20cfc05d80a5236e17b42f782228177090c535803f043619ac1b182f90a2e02041df882d0056297482380bb1f6e0a9c3348443033a40da121c66b06c60be41b082fc843719ac1b182f906c20bf410d8243048217bc2f6836305f219ac28b8081077e29744168361067e088e07b901b1336410c05d81af2532138492494450d3e40b49eb822281774b3453580ba8447219c7db421b86c60be4335851701020efc4168a5d01ee0d8419f901b204a411c4cd862f20860bf48dc91b71f6e23a41de866910ce59f4816903d043613c411142fd90d203c217cd35501020efc52e83630c3a11143bf89f32f3a5c5422692532f3e406c3df80f13026467405dcfb7016b219c8164081877e20b40158a5d0cd60d541b1822f01da0bf430e844b088a1dfc040935513e61134929979d2e2a1efc078967b193258a4bcf9813007e02748ce88e9079659ac4ab802523d647749a587e7303e15d42c2887f141a43b2040c2fd089a0d8c3358a5d105a03dc015849305fa1dfc28e951504d61b0c225861d0c960efc1aa833f045e0e540b5896516462c9458c875f0f5224bc49388c111b2220c04080b509d612e44a388f2816b03b411691db141a129444e85e30bce199c33180bb103a21e423d842b19fa0c7a040c2fd0c960e543bf849316461d7c49788fd077e0d8c335882d00561474a8a8b250f521e9c225816b16325cb453786c301da43047cb90ed0b8e257c2738b1f0cce1a2c2ea85d3016a436c04082f88a3b1874226925312062cba17ec3bf0cd620b41b1836105fa5b5422387cb0dda147464c97d9050643ec87781bb0f52295228ec283120643ba17ec51d06aa0bf4535966914490bf624983bf14ba0d541b186f126aa19d444a836306aa29741df84930de219ac1b083b505f91bc60768acf0506432c7e983bd10ce2c2c37890e0912b124c076866b06c61bb444a8acf1642240c4ac489586c632641d48b5f0442385c4a946758ec64b5c797451d89260efc335882d06c60d8428e96d5088e28f40ee80f11571147628b80ed0cea06dc7e7851c89270d8c07080db0926396c2268675850639a2249c9fd01aa36ac0708363092611347e4449393fa111401f80d5112a03841df882d14ba03dc3358363067e113486091c910ce436c03c80ab035e4a9c94c84e109d2139c87690e70ac2511423185a7092619d24fec0d51b5600fc44a80e1077e20b452e80f70cd60d8c1b0833f0a2e0a0c87790cb1fa6219c8708079015606bc94c84e1266e18f487a486794d2219c527489581c20d8c225844713f90efe1b1889506c6402c076866b06c642d4540908f105a00ac52e80f7067e0e542229093150e227444f88a1103a21e4462890f089a429450686cd01c2129c34385e30bce198c33287ff04d610ac1df831e950f476c8474a8186c6112c44ac895216529fe97386f3089a4f9253dc2210f15088e2b0822294e346e416880771b5617b45af82a094d700fc168940e944b28948dc4a6782d612da530c66b06c61f2c36486ed1a7929761aa83630ef1296e36480dd221505060a080dd01c2390252ac4970dda307c529c6c92d82411a489c6c9122652fa527c2b9077a01c41474a3f81da4122048c091037606dc73140919ca606e4856405d908220cc091800900ba024244ac2832015075610b81d487d322541f44a3d837606dc7324a37833615b499d911e8cf319e404c497b81e20252335c97b26aa19ac91e92a2944b0b446ba4a2384d63a82416c36306c20c62032c0dd005220b44198065000a45ba510c0292b89287e48888a512112876186831719262d7c5924223a36a01e401f80ab0b52031c11180ee94370a0c7734a1985a219f4989954e9427113475b4a0d8d9a257a505c2831d79282675e8a0785063a52501ce9505723a1a4f2c3831c2d2756641888bab8e23e4495880311161d04be946d990021b624dec0a501d5261e7f48feb1fea29b4ab8498584de39f227cc37d242d107e90984f9083e003400793948117184c04549739502) (ReplayFast.packedGroup 6 0x367a104c4e106de437c95783c90d5a139c19c836304110f2695783bfa39e0ce21b7c28504de3dea104c20920750d8e381953a86c30634467433987923df2161c1cd28aa2c3417989ff0f99092e02382c304950cb60828512864f54e48578dc685f30be41b7414ba7ca26944cc401980323ac4503814a80333a545058a1300323afc01783271d2a28343338eb50cd23a2407086111212227c46286cd30490c9e0768e9484e73a541968a092f9618749aa92531cfe09ac74a414b88963af200cc019307a0d8a00cce951416006475b814b08923ac20a5c0191d6e1b94208873d012900660a584971d2a02549aa80191d5609cc73882d701e1052e04a814b0d36140c19c414b9d2a03b40108ebb064e3adc1b0862106c64d5464c80f12fb24e0c0a5879f1376357c58b85450b090d8e1938eb71d2a025407680e1159d0d8674a867904fe3aaa1aac04723f90cb613a8e70864f111c33c844d1d7a0a1475541e19cf239bc3658e76818707e4061803f063e08bc49f820103fe4274023877723c647ea061c047007e4a0418f822f127e030c06380e5040207fc06b91f9049647f405285eb0bda605c0f0844f288e10ec29185330d3214fc5b881130b060ee43e5832d0af6427a0f0c1f90f16030c0639355089e511c21d85230a660784b84431f83f20fd4023822f007e24fc08280e5018207e4bb0824b0bd61e2c06b97cb23ba0ee43f489ce85fb011c8fc42f7854e0bdc8fc804726510be6023836c85ef0a9c06280c126aa440417b93d70f2e0be41539101018a030c06094c9255d0be63b4979c856f18a4883424985b20922147c7032841090e3db87bd1341088e30f88ef062105f60238154825747f437392de81232674247408f9c7e037481a405d808e521c00794f8804f1414184401f808e06343bb88868003011c940800f0c3a000400f805d29f2562c4d7401f808e4a04005800f00022fcc824826b1f490006000801f008e51dc013808f1c7e037409540278efe011ca3b844d01e2009c94a92a71571009e0788817225e2ae2000c04728ee39ac3bf928100161874000817d25c500062228f91008e51dc0aa8091003e4a0401391fd05be0a9c82480db0ef208b407b90c90001024602389b10c3a4a0400580911d064b8c3bf817da4a602d62268850812326c451140818c3a011c11787750169007e4d880811d42007c1358e82803f26c4040801f088a3b2a00fc9b101020244746804702aa1874940800b2ee24b8c2578ced29aa007c753889128ee37fc75f8ea1035e0a9c0138421009a05f43798ed300de2884417839306321c0c771417da21253147e8857a8123011ca3b815505120b7a047c44d01750206023947701221dfc0d79281001e002c0aa861d045e0b7c047826b02fa0204bb892e319da12bc929844d0ca629bcb968f3b109647dc4e5417d9c3e3e22095c44d206902ee06d80e11cb102d694a87f52f3a1d9a047d009036e38fa040c09100ba42d40db8e6a80bb11e438289af242e53e43de87b70fee25347594047877e20b40158a5d01ee08b43358363067e020405a8e6b036e023c05d805d008e18a491c96d52e3213842a287cb21fa43dc0958585107a1554921405da1fe39ac0db90cd0a2e017494c89d909c2139c87e90f70ac225b42d48fd52d7e0adcab440bb811e20b41df83630cd6020405a8e6b036e02ec7ea82b705be2f1205dc66b06c6020422290d7009a112c41683bf016a39ac0db802b14ba03dc116835501760a9c82480db14fe000686684011cd6438c03794e5000102ee040866b06c6023c41683bf016a39ac0db8a3f1789023e41683bf06c619ac04080b51cd600ac52e80f7045a0d541b081dd2daa4334200808f0176111486b804d02fa086c871806f104220c4c07904884374c4c90c417d9cd63f5454b83bd056e312205dc08f010219ac1b180b506c20774b6a90cd105a0efc73581b714ba03dc1168355067e43fc28b929909c2139c87b80bb00ba25b451b8fd5152e565c1de82b71599017686684011cd600ac871806f00ba229cab840bb86c619ac04080b5298239aa047c0810cd60d8c05a836103ba5b54866882d077e39ac0db8a5d01ee0cfc15380bb21fe145c94c84e721ee55a487894c1219a1004735817d088625b486b8fd5009a023a0bed0cd1cd6569c87140bb854e02043358363016a0d840ee96d5219a100441683bf1cd606dc0158a5d01ee08b419f844521ae013422690f101ba298c45e80011faa139c41790f7103625b403790e2816b020433583630176412422680b482472ebc93085ac817700fc1b1866b01020efc4168a5d01ee08b41aa812321c610140be96d5219a02ec0d78a6b1faa0ef4038821b079607d40fe81ff01de524210dc02b07662e1c030811d103653ca05dc66b06c602040be96d5219a0efc4168a5d01ee0cfc45e821b144a02ec1de8fd4843702041b1866b02fa5b54866882d09ce43dc2708a710e1502ee5f7866b06c60204878803f209202ec07091c3014a2c2a0bec1230cd60d8c040803f077e20b452e80f706aa0d8419f90fd03762a24aec90cd237248e4b8c8fd509c20ef443e41238cd60d8c04083bf105a297407b833f024643f40dd8a89219a112c05d41238cd60d8c040904906aa01e401f836101761874222877f2386048c05581cb03a209ac7d29253126e01549719279298e))) (q (ReplayFast.packedGroup 6 0xdbc5ad88c718ad0dbe058917b044203141ca875900425964051809d11ba080c1df872f06dd0efe110941327610dbe3d0858512790ce605891d5063b037c3ac830b07720e540e080b125a64d3498a82d9063a2c8492e8aa310020ce413983d90f120dbc58f972b08150dbe40088c70ebe1b343d64339816200848f5880d254e2c7c1fd8ab92a9a07d40af8b1d16321e44b46859909be25d48f6431d83820c74185c1c101be02c406b83af25a64c5498d81c5269a09ccbe182d999ee0c5c5854273964a0c5c69e41c599b60c5c58041c1afa2205c05886b526aa19244928817016211348bb40df81be070416c865d01be536c13981c501624b4c98a97d52f8a0ce418b8c01196a33dcbb7836e85b309cc0e280df03822c9418b865d1a7909ce06f81c10efe196a0e2d34b01be070405881c525a65e2c3ba8273012a4a7a139d78b004219543b541c580421ad484a40df838202c40768c5b01be4a9c1858c0326aa1ad434b932119f208945d0978b173a071465b9853008e2654bb841c5a54e0cfc1eb811b00325ab494e82e281bf03b462d80b104e634fc0768c5b01622c8c18b8d3b23d6205c1129315266a34dcb4a8cf91806164c3ff81c5092e037c9769176838b300c67c931f1a7d070605880ed0382071462d8d3f05b22c8c18b8d3b0d6a4c2c41591eb262a4cd424b867f1a6e33e448d8c0285b307140768c5b038202c4139c0d7018a596460191a116be4c5424b836b196e430c2a28d36838b070405882d901ae0efc1e2854d0a9207141398b5f029d09ce2d880b104e62ffc5fc90a714362d7c1ff42738b6209cc50d938b214e26020e2c0d701622e7c5a58b9923422d7c8bd9315092e0ad42bd8087038909ce0588b5f04e50f160e082d9077e153418643bf842a5f22186c0d7016203b462e8b5b178a315c8d08b5f22f6125c619808707a90b6616c80b1061a536cbe293152faa0ce418b8d3d1736300467b8cb5041a0dbe1b7858d0b1634742a38d3486df536c5cd811b2d3a4f1c1b78cda8673536c5908b2515462ae45858af30ffa5dbc3c48195023647bc58c83392d3a4f1c580836f8636466a19cc58b0a8e2c7a186c2d9016202540ae42d981da2b3ca6d87868383008407682d9061a4d5440486eb0d2e1a343498acf18b61d1468191eb254e3f44b6d80af0dc64b7c0e0430d85b202c4185880726964a9ca6d92d326425f54a018a2f061a0c7618b9122861b2c2c5798ab916020f5c18e895085b302c435a82d9061734ec18b934b16450b663b1879f01621af435c87f115b502c6058881706720c2c34b978b061a0b6432b87ec861b0ce4185978b072a47ac1df80b10d2e0dbc18686ed092e0a0c463430d86720c2cbc5839523d60efc0588697078a0dbc01093550c960f2494f86b10d661abc39488c720da3422185c30d01624d54592830b19250f26325836f067202c48f5978b136e0efc1ca8497118d0f16058933526aa0f22186c3cb061a02c49aa933506de0f1455c83a107f90f1618683c507ca0f2c2c5836f15c20b641d0830b16ae596a1e2c0b1266a0f121e5c3cb0a9a0efa1e5c3bf01624cd4186833f0f4208949aa94e905b21fec1e58aa308172ae4bb7811b06d651b42988b1a8797018c1b743bf81624d541df430d861a02c49aa91eb077f2c7c1858c8c861b02c49aa87ff061a4cd4c2997d505b20dbc1df859711f20da41e4cab9078b0c2c5e743bf81624d54580830b18fd0dbe058822526aa2d9c1858aa2867302c49aa91c6861b02c49aa83c515e50b66058935516460c2c64840b1a6ca0b64058833911ca4e9216cc0d706de4d2c1df83c905b2102c1d0830d0795102e64696632f9632421e5d34b035e46c216cc2d919250f261df934b01ae0dbc9ab97d5283a47741ca83a90ff20f2450e8d3c87930f241868c8d192231fc2c5864d22310f2669d8cdb081634d21dfc54501610b661868d3c81633cbc1df80b101ae4d2cbe5941d05b2011c1b543bf9e5e4e949a5972b242a01145c540b181620ce679780a5274902c606b81af26963cbc05197cb283a47748f587f90fce16c419c836b0752011c1df80b1149a46541e0c25b01b502c606b941d06de011c1d4839523d6088417c831b0782096c9108e1728ea02c464c43c1835e036c761864b248a163443b8cde877f035c6ea957f02065a1412c85730b063b0a1b7cb9b061a2d9a1b5c1af029e0ad4169433999160c3468e42d38e6a0c6215ac1af04e62e4c0908b7284e7046c08e8cae84c7053c139423b859a05ec15a42098a460daa0d4ce31036e3fea095d455078104962a084da81b708ec10481a9024a4abc13f90df12a60a0c13580db04c63a0404380ed0f7206dc0958fa127124812095c7772a82011c09582d323ee480c0ee857a8477082409292af04fe0a0c13590df04763a04131d1cf12a508ee208811504760d8c4a94209824a4abc13f828304d6437c1aa8f8c83530494957827f1c3a437c01f948712a50496957836f21be06a40928e3d007e521c19c412583524abc1b790df008e47f4092896f2089049679392af06de437c02391fd1ee208241679205114e21044198263024a06dc4ee41a9a55e06a4131c3bf0d5906a619c92af06de437c02391fd1ee2082449688a71066183413886272a82188c15381a907923ddc07c8f27036e277413143c9a55e0dbc86f83638e06) (q (ReplayFast.packedGroup 6 0x1252067c1690b6a0f7c09d81390fa633d42c98d1b022a1f6c0f581e30faa34e4174847b07e61c0c2c9813902d216d452b85bb1a1e48a41ef813b25ba1fc40f88495058a033c5e3853f0e6907c623d828f07e504e60b485b514ae16ec687847b07e61c0c2c9922907be04ec2498563059216c40f881c9027214b430f896b11de12520f8c0cf0196120c5e3831123ed04e623d83f30e06164c914810702d216ec2da8d0f14ae0f7c2b282c90b6204e4c168d390af204ec08a81c90a5a05cc884849522423364646894f0d662ebc1938d3519ea1c940f88a412252315a09cc8d102722672164c3f307be15940b485b514ae16ec687847b0e06164c09d84930f821ef4b2882c9129e120ca54826d029d0fce2c983df02d204ec08a849308f616ec2da97a51a1e346c1f984650f6e15dc0ff84432cbe1252232c115027605a41ef85b50b26346c1f985bb1a1e5e9424985b1088627da1f9d2d50b6a33d43ed81eb03c61f54a6894111a720ba61748bfe87bf16dc2da8d2d02d3124c2dd85b9095214e4685413b892604ec254813b02d211ec1b2917e82d304ec2c985bb0b7205a40a7853d1a1505a623d859302764a9c2a797e907e504ee2dd85b51a1e5e9409d849308f616dc2da847f090211f40b483df26ce501467143dfaf4a045423d87df03c607bc3ea85b519b250148b1856b0ada0c4413683951a6e59345cc41698926120423f847b02d24d9c2b5856d07bd0c9e2da8d3703c61f5419343df822a11ec0f187d50b6a0c441368d37064f5b845cc4169892611f4bd2811503c61f542da81690a5e1d2469b96e10a822e620b4c5b5022a5e940f187d502d22e64b70853f1a6d0ba61ef8c288277124c23d85b90b6a08d4890870506be544c2c982e92fca04ec006832708fa12a4a028d24864f133423286f326490ba623d84932242544c2c98327001a0d7c234870524524d9c29d87df0b76078c0f787d50b6a14fc2a085391a9e2e8c1749509197514ee23d91210e0a124ca89859306be0c9c006846924521d54082847f0a7e28a4406873488d316dc2dc85b526c611a423e84a90a75164e286847a864f0d7c38283268a7750146ae446988f616ec2db85b90b6a11a46a58d450a764dba2c7c8df06391636002861a8b0706e42c788f11146104a2bec51f08f615f42c1858d0b26165c2d180210a6614fc2268dc3050a09f46d78d870c4e011c1b18a7d26de077c64a45c78f8213422d1c52b0a72164a2cbcd770a7216d45ff81b71b6d164e2c185b90b6a34942dd85b90952342a2c6c4470b071f8c23d85092472112c13b457d8afa11ec6cd8275239e361a2bec51508f503fe37e80ff0991151e2e887030f8215f4a3390730dbe0c42298c4892535147e0588d6e8a3b02ac0c18189142d144e2218dbc89bf36041468d8e8997110c6e7427784ee1f5a174c5bb0b6a0ba42658d42894f1134a508dc2894b45b4bc842c98a0e1c1c65e82c91ae1124e058883884ef1d2c13b8838891345b4464447b921a113431a41678bba22e40b34479806a476a224d231196910ae30c87730cbd08c610a823087fb15c424080c8877f00dc42e82268257442409542fbabba036a17bc7dd1d150b4e32580da846303c49aa86a101df0bdc077407f991608841fe80c504625f2403f423181ae375c01e80e880ff0ff42fc807f283a088406280e9233e035c1dc83bf1202042c25984432e3501fe169934b0e6a031411080d701d250741dc91f90462578417d876300fe10aa118c221018a03a48fc80d707060df41298255142e08c45a280ed08573ca465742d3a6960b4a205c0ed0d06545a1fecb5f19150f565a2855c879709546b543c98bfa4b121e2ce110ea23cfa1ddd3432bda12347e8937e86df071c5e381cd00a50ce63b98619149a5f4432f431d86be54e20cbcacb281a065c6aa858b1aa5070e2c5820b263a46a40e1430d93ae1c1a185ca3b054909fe13f898481a751840698dd685b30d1418c427381da3c84165904484c719cc34d80950d45071615a826283831c643958608832b15245fc40df84262a0a058c195270a06540e080b101be4b4c33a917b16be468422689f11ed9037e06f8273032a11344cb40df832a02c450a80b12342065413981c50382265c06f85a31a21037e0e28195242a02c498a978b051209cc06f9111074e41a2139c30b032a0704058941d2f16485498a82d904e60f7c244430b832a0704a0e92d2838b45fc0cac1c1016206545af83a9076607148f5826b0382037c18583170c9a2a8c49a8b1e8617448c59041958382037c3ac80b101da0c2c1dc831d018a08841b78195067219d4624807f2cd256348f5830c86730dbc0ca80df01620c74062830b262a4d2cb2c8b87195633ec5f783392cc633d21b7c30b01620c748bd8221018a037c3ac83b9038200840768c59173632d49a59659014602741df8d3d18022374012884f273e34ba0cac31d01da0dbc0ca934b18b906561b780df10020eec18580b1063a468424b917b044203143ac83b900424d2cb2c80a3013a0efc5cf8cb90af6301446e89010672046c0ca939f1a72161428f436f81be0eec18580b1063a45ec0438221234203143ac83b9004203b43d0836f18665964051809d077e15ec5ed88dd12024e7c65888d3096632ca1b7c78901be193418580b1063a468424b875907720e5407683d90672) (ReplayFast.packedGroup 6 0x5641d1982317b50ede2a78bfe832b06542a08b4a832b06540318ab8832b06549aa853905ef2fdc24b886a832b05649aa8c0101ae2d2c3ac80b1032a14e45ff95c711f224ac17b86d8832b035c5a58159124223f4ae3899282b30edc55c815901ae2d2a0acc3b7157210541f985c50442056424b92eb17ed056620a8c0107e6109460183b117ce05641ca83b5100a0fe41ff8194876f0edc212c85318051056be8935515720ede1db8c0287e72ffc2a68c0285ef300c1d386c324ea0bda1dbc3b708bd0f7e142903282a7010c1b3982d254e054a0f4d2a50c3220240f49088800b1974002815d0bf64d5499a944b0687097406d40e780e6039c5204327a6aa426c40b8648863f1fdc4b4937e863b01e4864945885d300f428e96ac817708d45d84049814e0122047c0bb011d0b260278c752afd00ee8178e9900762f4cb91426b84ea09ac73642c58a121cda157c9a104b90a3e01088ee84ef1ed43dd81e92ab108d67378ea105960062045cf1f207241047d9900501163f7a001c003293d026e001809a8447000c49141f1800617ca0f7c0031051078e00187e48313000c483403b81da4d7a01bc0371dae3c5201bc03b006e3a5a0c1c4852c320d0c73740ffa23603fc0f241699872308c56494e71875059e221964e82770bcc2f8412d950a235a093d64b1d365d0207fc31f0519039e0c1818914210016010800501ce1c4c3da822281cf25e4002861f101e1d9451586a2800b26ac2238ce1000902a602780a8800b00149aa812d01321e02071c37d1f95001636e87690042194430b8979055d000e09d800301c637440028d8881c700142218276800b000c00280ff0a261f8a002c22f0006001423d81e303e2038c28280e70c0e20e442181690d021c0c29194650d4a059c36b82d71321039e23d8505000600142218d791b3a05a46e6863d0a8e37240b38dd281c707c40f181ef0006038c07384ca81c71d6c07187b3024e210a0f8d1cf08f5049e306812681cf078c30681ef0006039c2218d791b7236c4093c17f069613a40dd812683c7000c0f1416781da1b2c0b341ef88f600140f5c03f290d078e6e884430fad05a627392b91259039e002803d08f60a34a3e836701ae039c07280a51459054601e810725e61f340564003800605446d08493050611346f5415181fe0544253849282a3054430681691191054623d84f509260014bc888ad103a22dc44e957502a211346c784df1b0200fc06b83672829054623d84f50b7616dc01c98190826177c2748453089a00140a88dd882d3207444e890882a318f46f8413985964eba07fc00508f60104067c5092fb5000e001847b088e14240f180cf1169000e001847b01fe35dc286815081ff03fc09c977281ff000c3f1847b0b6a13840a8816901f213946e085d11b6e03fc6d4870503d607bcbc888b1115e00ac4308823099217840f88d872a760d746d7817f16e907c60f8822683df000c270815102d211ec3f184e51b8236dc07f8da90e0a07ac2e880f90b7616e406b81ef1b0e07c411a8037044e216440e88cb0992179421242358fc611ec309860f1b8a370c37285c683e311ec6db8021054e0b2c4c88dc483df11ec38285b90b6a189c1ae87370a8633120f5c47b069e0d2c6c3953b1b5d054600187e309721084002810101fe045423d85b70b7216d46d49121020a544ca02815126c6153c6ae41e388f60014a1c87b30c4a16ec9c1927d0dae540c3524151800a11ec0b4803d02a20d7c28a8da882d3001423d95371aed000e00184e309ce138425c816901ff04e407f4169884205a40f182831ae5078e002847b0b7616dc2dc803d03c604046d6823522420414a89858f280a4d8c4ce8d4483c7001423d87b10f660d7c1964169800a11ec0f1803d02d204040e9831d0f6105a623d8df11b5a18644ef4003894a16dc2dc81390986130400185e1082d04e646680cf91565e42002c493000a174409c851f0afa00d42db85b503d605a42c18493019e110c6bc4169819e124c0b481ef089a36020f7c51f0afa00d42db85b50b0507ae0678d7f0272124c2be813b1be214c426541398afa11ec09c84e909ce37a409d8df1050a36d41b1827d1b19078e09d8d8082d315f4306851f006a122420a413b889a124a002c5b70b6a34b409d80050926147c23d87df0b76078c0f787d50b7216d40b48a571a4a343c256951b18ae07ac38184fb0ac6369c2d885d70a8214fc2928b991a6e1fdca84894f2dfe32ca0f5c5b50b7234942dd8d0f085a15045cc940519b211ec3ea85050a7e346cb718d3682d316d40028bfe8277001428f85b501622ffc09c81b91b4504e605880cf1ae5001606781dd0a56124c23d80050f8204e2002c5b70b6a34b42958493095615e40d7857d0a3e1f843ed85b90b6a16740028d25016234d469c842d0276376c8ff860d08a904ee28f857d006a16ec2dc861123b61a0c22a889d2a3a16346e440058b3a166c2958493095615e40d780cf0a3e15f401a85bb0b7216d423e8561027618448ed91d3113a0a9c40e951d000a109c6bc97951b9904ee067857d082211043f087db0faa16d46c18dd30b7e14c46ab8d590da247943d54139895a12ac26840cf88f60fcc2c983df02d204ec2dd85b51a1e295c09c80cf259659440f587032452253c3958541029d07ae0ff85bb0b6a343c23d87032842))))) (q (q (q (ReplayFast.packedGroup 6 0x590c085433381ee4a62195cc5926aa2b3a162c62505890c869a4871c86131facb5342f38bee17bc12e8ec884e703b4139900685bb008416e91ec8503125c03d427b891a024408292e082a702c480341298162007a01dc0430665009e083870302a5007e00f9037239e0cc4140401f804e112c00f84e100765d4481b87030ee618641d54027a06600ecae6903706c60c8200fc01f004e04a41aa832a8253007cae6402784f640ca00fc027003e3a641a58280804f007c74c803b131240da00fc12902fe3fbc00f8027206d007e094817f1fde007c3bf844b20224ea459482f31e363d54a7f401f825205fc7f79033003e09f478d401f86aa007a13dc01f29e904a681b827b02521864a7a4129807613d413d8361107e00ac1a3812901ee3f6c184828084f70d8441f802b007640dc27a870306c6189c1b691fd0e6e1dcc13d436d867e0d7409480f71fb50d861b688a31e360f2413e836087932924808436da06e228c1b643aba8521cc4a3395150f390db6015836d082640421b6c03b09ea48e2179c7c323b100ee81b836d06623a6401395cd089600ea013c3311d32011c313862305e6009a1b6cfef05020f7c13787731eea189c547427ba066007c13d4331831a0cc21a3c1151e3629d41a38fef06123f6a1b0c44b20650cc62868365029e4a9c5fa401fa022192c2278421066224b4190889d1142232c487801f1d324044306903706c214148009031008e06ec013942d1766291481a82a71f5e1ea49cd4361a06e0d8c81787770c4e011c1ca860d0c9654ec18486f51fb6131428c8361284e400437683451982493c2908cb686c30d8c817903106c205dc0fd81bb20010d863bb92ad0aa5007e190801f206d0cc61988e990697473c81b4333808e0d82198c64b2022139c81b902f06c60cae1ef8fee86430a147f74027804e045418ec1dd0329009e1b1902f0c4e1ddc0238505004e47dc7ed9001254e0d145ee84e72e524042179ce37036e400201dd0370ee6186408a93a91652494c492803b2001090e1218a4c857b271417c428b86ae371a131c18d2c05094e129833084770d2c18c40e3867e0ee2066c2e3016208ea03dc07b0a0613cc21f844b083a106c06694d930b61acc0ff80e30cde1bb2071d13d26aa0084539914906423efc04a947a819b10fc279850300f6112c066807b08961bb421f80410a1213cc2858503016201ec225854504c6106c9aa8095057a0a2c40491f3004214dc06d980d11323db4071871085173044361828b03ba161215ecc1100421b0cc0a92bf08821614145c8ed203e3ecc236902684c7106c9aa86ed04c60254404981527be4c3400a879302970abc06d407b8a0613cc284843f0a8a04440108d11083a106c9f2814b00f611a4a62848d01224f4419992e08297052c21f81110a8a0104688823105bd052e21f81110a8a34441188041029625141144231812a19c4b85848c82230104078410f80820772066c6ed113215bc2b981ff23c2321a03ec753207d010603e917f013a010403e96d5242a117a020c09d00fa112c22380410dda02544bb4041888e027401080412f26033421f86b700f227ec31492391c1a26cc15e81e507910106066810f088e027403e8041019e10fc4fd86291c1a48f4311856f0f960db41958d11051643b2087c7e700fa0fda04ec07d0082111cb1480cd13f65b54680810f013a12fa087c0410442389a066c07d08963db203ed1eb00fa0d5422580cd0a06111cb148c99022216c4052810e82234d2c03e40cd888e0334020807d089610fc64c81112e3217ac53d80da822315cc2b887f100f25e7c4d9410f8462584c4b995cc819b111c8f580cd00fa0d54225843f08e64d2c05b85852b9a02941188972819b140c2ff952480fb0d5402080cf089610fc223848308be4a9c1fc9107270617ac2f685ef0dda043c0c685410a9e084c54882db02220aa42d3807d002e033406d407d804223dc012807d15b1044610992a7004207640f286b703360eac048840905f2344460b9166821f0d5422f810f0efa44ba066c2f304b900960108a171522009416d805b019a516a087c3f9220e17bc9c1835508be120c2238041019e112c21f91eb225e085c2a987e90fce2a44297810f0222074c6519415246e51e418e92dc82231bb4953802103b2169c20f81112b99043e087966687f30d5422f844700420104067844b087e140c99a912f042e1fac9a28be907f237f2241c35508be120c285850330b9120e22591070bd656fc06d41119a22123404887f1296a044420482f90ee111ee69e849f1a710efe18c83bf1e050dfe1b882f9271a0dfc19e4469a6c65154245857088cb0e1ca1e445f808202bc05580952d89115616d80ae857b462c2cd8c31129e0af203dd3e500f5114e0239280888307fc4b1443b8c062e0c3a18bac83c721d40f142b3a27252c2036c06d0c2a0acc354442781623a4a0b8c1712b1910964a5942f0305105640995bc87ff0a0cb1d43f98d0a34421f9c4b10aa50e368b1843b0c860e321dbc7b70f7a1fda1d1c215268a008483a81dd028a1d3217bc50502d506560ac93551572117c112815982b21d6493a8c01074606545fd873f1d1624bc47e82f71572018cbab83b716950bde60083a302b206545fd873f0eb249d4745892f11fa035c5a591eb17fe0bdcae343a382b20e8c1d38b4a8747) (q (ReplayFast.packedGroup 6 0x5441241c38c321d9a0dfc04704a5067e13591ac81c3038421941178042045a0b8c5f7182504f6100813c828b00f41894121903e2bca062d2bd0d824eaa05fd29f0e2e433a05ec7910b32269a042d1eb1732057c5cf8121173602c40b88b5b0d0602f455180bf16ce067c042808710764af45c84085833e05c45ad91eb1732057c5cf8121173602f45519303032a085c34180c5170e0f743c492b313924ef45c98c310af206844e8833b16e602fc5b3933d0d4226340eb8441028a080c042843d11ba291c5bd830320b502164c691eb173205c45ad80bd154604845cd815f173e03145c383dd277a2e4c3418789256615e49818195017e2d9c220819f13920214228845d062a2e420cfc17116b647ac5cc815f173e04845cd80bd15464c0c0ca8683018a2e1c1ee8789256615e44e481a1042e486496e87ef0fce1fc47a081da818b02fc5b3817116b647ac5cc815f173e04845cd80bd15464c0c0ca898d018a0a6c0cf85790b0e27b49968b93137210f20cfc17116b647ac5cc815f173e04845cd80bd1546084499e868308161f6422b40c582e22d6c8f58b9902be2e7c0908b9b017a2a8c98189c3032902fe0b88b5b23d62e640af8b9f02422e6c05e8aa3267a1a0c05886ab05ce449c2118289170e537c4e440bd82be2e7c0908b9b02e22d6c34186a10162070c0ca8631017a2d7c0628b731fee563c11c82fd1e4502f605e81c3032a057c5cf8121173605c45ad868323d62e640588b671276449c48b8919170e46bc48a819f038a2e4405f933112720a245bd94df07a25ed44e48783037e2e720e2c1c3032a02f40b88b5b02be2e7c0908b9b16ce449c5c3819f2c2612b40e18195017a05c45ad815f173e04845cd8b67224e2e1c0cf863104421a0c35090a320fa0f8c4f28b73008e3e5205ec2210179070e110815f173e04845cd817116b647ac5cc80bd07ce082c2c5868308161f649724171a3d62e640908b9b02be2e7c3fe81710442070c0ca80bd263a23ec48e81c516be5f545b39547173902f68f58b990242125c97580bc838b057c5cf81c3032a2dcc8f58b9902e25074be583952cfe2e720e1c171014a48540228c9682e347ac5cc812117362a8c0b891eb02424cf45cc815f173e2e1c0e281952222246cb9881c2838b057c5cf82b523d62e64551821102424cf45cd957d173a48541ca83cd1726193456981c4856b0ad48f58b99154604845cd8171a62a05c215acb8702be2e7c8f58b9916e6048499e855f032a2a8c5cd80b12f8a2e740f3c64d2eb103be07780f0838b14cc5ca417185c22d9a0afd78b072a04845cd92a7269647ac0ca976f267a2e640af8b9d0c9a2b4c5ca839520da14cc5c9415fa54e4d2c0af854d02e1057e0ca8aa302be2e1c0908b9b0e421c7c5b98b93029e0ad400c83e116b64c545b3854d267e2e620afc54d02bd05c6953817101120264bc5415fa54e04845cd8b99100a06540e287210e3e2dcc0af8b92838b05c40ca8b990a922e4c2c4812117361e7c5ad83db03ce2a8c4da81c5032905c6403854921a904861e7832716e6205c4c69333266a07d40ca812107ae0f845c38b5b27021e4cac686330d2e47b4382817105c6189c477876712cd05c699981f5079e0c9c5b99335032a04841eb8b87243a0a241f08b5b262a2d9c319958d23d62e64be89355154602c4043948f106a485c5c886b302e1048699a97d1079e1e841938b7326aa1b0c05883df054e1a5c8048687122222941a382e31e265ab422f802d00323fec0908418868f02c48049355068e13841aa8ffb0832481401c8e2f051a00621efc195154602c45ad80af30e10f3e5cf832716e602c4be891eb266a2e640ca93fd07ca40142d883cf0a922e721e7c3952cfd0ceea91833a864f5f441e78b93064e1cb440b935507be255454286ea864f5f545ce91eb1732205c9aa97d1072a0ea45bd8741225e4ff42e4864b064e036a1e7c3cf2faa2e721e7d1eb1732205c9aa8aa310060f3cbe8839507522dec3a083df07f223e447a892b235e1d84325882b23962d9c4448b9087f3200c10892a92c9215e424b82dc87bf022404c43cfa6aa2a8c8f58b9904222e7cbe883cd872a0ea4aea8b7a865b111c00f432b88960c96058807b888e007c03d92391ed90c762258c6f1ed90b56a3f938a8113111c044417b82f60c72157c17b03290566058817b03ba0562044c089089602c400f804100f648e405880dd061d0276058807b003d022615780b1003e188404e86a1299e4a9c0888acf015e01ec91c8088813b025404e897a855f0abc31089790d4619b44e942afa6aa1b0c0588697254e0cac8f98195055e2bcc11c83e11e250abe01088090c42112cc06889901b6605456b82af2f8e1c64192871100165c62145d355265d069ea589016832f3fdc7f48fed0cce06ca082c043007a0922081c03d02060a34082410381ae088414583fb2cd21f9c0a68103079d041608282d5032e52b4ac5958d06ca0cb2082c077007a4aacb34810505160ebcba58600832f4c5401e8233032e328cb344197a3d6069c1d99665064637540cb85ab04b242e20d3d181029e54e40d384b525090f263299076875711fc18f429985320f32048c02101210db6017802d0052382a1b0c0d7029e08546eb407d8dfe01f21a5c6b50d621acc8a195d6868f06540a782b500310c3618684dc8217) (ReplayFast.packedGroup 6 0x2c4bac419b83ea055a0c3c62706ba188a0bacd1102510256088809482df189c1ae873882db349c58d849f1a49039e2e985d50fee158c07341638a0a1864098879d0241054616d812e82672494023844d02660d640a3c2e3061223ca04fc925044a11340a8812f05b65b14171814700420ee440b83fb11e607d4b2e809f0c0905460a3804708a61874a3b800d089a04bc492865d044a5cb416f83b9102e0fec47981f50d5e5974147832f2c49051e226813281e703cc3af412f889602d60be8925016a04bc99a80b126aa02bc019816b17da0b9a097c0b1089a249415d844b025d04ce4928850816b0a9c1669101026602d4a994133889a1abc479410982121ebc4a190b9033e03dc4cd956f0c223c8a097c809254e00cc9aa80210eea02240979477089a29bc377917703d21e3c382822507f60c241dc81f729ee0bca097c089026500ce0448033025e04ce2269514825f20240f98331025e0b8c16686190eea02fcab38183186504be34a8c7d02fa0a9c0008809254e1e84010861905be04bc3708701026618e430486611df206540d48e9682674a9c010878f03860aba097c453001a05f402380210eea26dc9ae81e92cba037e382958c80671dd4019873501be1a54282817a81bf0224019812f0662037a097c2e3059a30ca019c089089a18643ba8365008e033455582cd067e007c9398033260a3c8c78e8e6f1c0e1844273800680670b3478a8e971c6206a480c803310b652fa044c0890cf1001ec0c88a7106606dcab08007253104962a58124822350749a5936b12ba111c088407f8d5601fa090c773149a10aa08bc0470496002c606410b850a09c41bd41038242065207fc2990681039e085830c81a7085c0d08811000a076204fc32f22a20f2204cd22509b6068a029c041089d01461419196804b2994a62400583a627ac012805100a6026498780050aa5026600283f280a7014c01289eb00a2126a029c099007a014401081d3038e07343be87770eda0e2c02980b1013e24fc26c80e5020e176c181409f80a6014401e83b506c1014e2a681c7039a1ddc3bf8099051a039c020862b013e0e2c3be803d00a2328c012802103a627ac081836f00a6233c6eb80ff2d02032455280d304c64a3c8f840ff804210bc24392e101a21e6418980fe8207009402887770efe026414680e7008218ac04f876d0efa00f4651802103a6113c25b8103026651e44ce8117197a11fc54d4117a5c227bc10f831e8207039c4f580510efe071c0e68041089e12dc04f828d01321ddc1c5877d007a328c0e988cf1bae51841fe80d101fe040c08b40ffa4e204ba073c9eb004a00f405480ad06ea0eb40ba409980a20a2c4f1405180a2013c285850d0a8a152499a81cd03a64d14010809f2c5630bc0a389eb007a0ee446e830714ce34441468b2880a3051c0e981c713d602941d182b102de15241dc40258a66011429c8025038e00f4651805107a60a340e689e322024ccc1fd87eb01320054073807300f20ea49e682291c522ca204cc3fb0fd24ccc4f5802102da080c04c81330752267470b849d0862036a04cc8cf192a034a028c025039a00f41fd87eb30350096052828d008200f404c853319460b6c2998041014a02641468021131e027c0e981cd007a040c1fd829b0fd21f9c96e8051020e148c0a884dd0bfa0092028c53f014a07340e38021131e080c04f89eb192a14bc028836f2c720ee2079d2590b95037e0c189af1295012690a83b300920ebc109933313d6153c06b80df096e03cc0b180ff2bb61204311854b0bde4a9c14e4163a42a0ebc1d989eb04260cec0b18d1481e703cc06f82132666035c2a784b7242a0ecc02483af13d6061c0cd928901b5069616c900a83374af40628a19034207520c3d21501e6037c109933301ae153c25b83af199a036a079c44d01bf48541d98049075e27ac2a7854b01be0774953957681bf47f4a3b844f2262036a024d215075e0ecc4ad821326660a9c4f5854f035e035c0108177064e111c22680491e8a069406f84b7133a12040798ccd254e09a41df40dfa42a27ac19384470092110c0c383af0766084c999854f01ae0084502820301be066c0d0805b049212dc0628ccd062a462a0d2d21513d60c9c22380490886152c0c383af0766084c999854f01ae008425b81a504060cec06f81a10812016c06281b104b5069619382132666035c2a784b7242a27ac22380490a960ebc1d9802103ca267424092a704d2169c20481a513590c9e90a83b30426153c06b8327079a4a9c1a343cda6661dc21a3d215076609a406b82130a9e27ac99983af030e152c204917d067607fcaed8d110082034470b86e9259d0cee5028d14864f152c90a8187075e0ecc4ad89eb04264ccc2a795cd254e04c48b082e305b62ca433b8c170552459a190c3190ef20d1485943158bea096c1d7983b2f7d0c4e54d9410825f3e1c09743038ae2273482142e78f960b0a170d8410afd0b0e31f8c5c817f008405f423384660c8215cc70908c90ad6400954685370b0c90c41c583fa279200ec01d03890a6611d88ea82e317ac0b8428b814a0a2a135c79b0531094e30e9252827b13d409e40278a02009a07ac0b1086901ae03580f4845f08bc2d94201816221ea0edcaed1ed9026e2c0809a833b18340ce40978572025a0ebc0b10e65055e4a48156838b))) (q (ReplayFast.packedGroup 6 0x550407482130599057e112815f26aa018c567412d81d204b2109c2270066084a113c21301d22a1210fc0e92ca5084e074880925224a9c100d3552896052e0749737029507ce497875e83d33c8caa0904883cb0a0491c419d8026461a088c7cb22020b0a072c3110a0a159a06ac44b01a9035e074811101c903560a982831e250116058815304fa3c4c0238045054e4db4805404582a655c413e8f13022e3f5c02388a1121e2274465881d0af200d404380d508a20794022801f081e05145b080f113f206743bd80d70cc211ac1704045808a11ac23e94b11ff907962aa85612006526427380190662402a06ac1532ae2229c450890f1066227445480350c163ffc52d94b3297a45ac00f846b01aa1b0ca3941db807e114a0ebc33f0e69073607482de838f03a442841998a0a0424482414581d21bb207ac6a101d30224be840e5892e0394688843f04610396044917e81af2c4c0cc8b3681835e2c8f1808905be07e416d82ff007e521cb5a40bb802604a2050c01301e1011623084630bda2cd2009d7cb089a088408880bb088e035c9aa80db008a1384a0e83b906fa0e0c05080e5142e051400982a72696596405180b1018227c40c18cb724be32d2060c0b1289211c4a43857b2015004e08880b1089a028405d91f927ea036ca0e80d72f960ee41c18145044238141be93551496004c06091e328c50306763958d03061122009d7cb0966004c08880a1017647e488040a1895a113406d97cb0442044405d84b32b3203a48bd90830bea02849eb89e11119028611080e92b32113406d917b210617d4c0b85eb0182507408884b326aa4d2c17191d103aa05645dc82de808b507422680db2f9602ec25980d707720e0c022814501ea4d2c39a8c1705aa076c05280a10489011622680db01ae5f2c05d83b9070a088422384b32b3245ec52397032106126402281a101625f8403f41a18b523f442d84045808a075207ac44d01b6035cbe580bb07720e0c70280f5014a072c8fc80b681eb113406d80d72f9602ec1dc83831c0a0e1425981a123f202dc07a85a88343113406d80d72f9602ec1dc837d09664d2c2d880b705a211c42bd912c81774d2c05d419f810a04740ca40f58aca0c1205dcb5f055603d40cf80bb0966125c06b8a79095a0684b4a81c711ea46bc0588cdd1a2626fc64841c7900a035c9aa89a927ce083c5a941a18342248447e95c70109068615a80b123d232220cfc2ab095a29e4a0e8089008e03d40cf80bb092e035c9aa81c716a22ef45b68ba517024c7412881a0838f03d424b9355038e275465241c7a6aa336c07a819f0176125c9aa888b04a235b460e8d51263a068647a91af05b60a2417540f5833e12cc06b935504424fc45af941d0112011c1d482db095a0a2407a8bb51ace327c6728d4d04a221c4a0540f5833e5074044804705b60a2411084ad16be4fc4259849703ae21b407a419f844202ec17881c716be0884a0b82588323193440540bba42a02c40d7833f088e0224023819f032213840d0803306b23d1429486d5066602ea0d0c089089a21a20c8c19f008e08540d08b5f0322039415481c5038f113406d41a18162085422397d930ae0684673812700fd067e0028190828708fc0a14171810a046c0ca414d80a2507a09bc14d2d0a04dc2a9416da64e1fda0b4c67b0622525209fc13f0591058e1d4809e82a31e5445f91de8167047c18c4013895a0802007c4150c961874129817d22fe02cc89b824d26560fdc1fa941d15aa003400787e90fce07d40fb839100260544c1582c7054105461e88945066a03fc0b4401382fa507420a80128167417c0be83f503ea0fdc3f3841504a62b5401082f901660f44194979d0c3a320430440b3882a094c0be83f70fd20fd40fb839105f218744f98bf1016504ce0168226826302240cf4025a5ea0092090c04701120b8a084c7bd23ed032e1568552819300ac73940818112054202bd1d70aa6525402b4033810200ccb868109019202040e3844d0ee6008413b82dd101a1dcc0108277088a11342158d1102e2032c1dd41098192113495640c980660422040c03301920204084d7d102c503262a28338810300ccbe881210a96021428685330ee65c7c2158033038e1134a0e93db1a2205b46b483a702e21cfc3ae806303ca24bc5928b1f032a23f41b440338ee600cc04f8033026604ba019c033066202240e380b1088a112c22687730c32494c215863702c65c7c0ac8081067e0d6409881092c523264bec90b1032a4d2c956822123ae270450b80c8821302c468885451286042485c807f09d208d2098d3e502e23484c0092e703ca1152040c42b0c72058c3b986190c6e113409892950a8a4d2c7e8880d1a22268c6904033866202c4225804728ee00cc0408158838f02c4226801e82eb12dc0ba41c3a57a09820dcc14f12e2109a0d8c1b91d2d06a617d8052833f0b8c097407f80fe067c04280632f962c620cfc55100ff01fc9aa8b1900c60894042407f80fe125c8f592cf10d65c2203fc19f00fe02c400f84b30ad1067e2a7807f9a3a49bc03f9285102e347493781a9103201fc06b819e80ff346c058808500c6083cb73807f163106a640b926f0fd61fe468f8819092e4b3cb8480d72f3e0214210842d074e0de468b419f833e2c64a6d81a380c602120cfd1eb24de2c6468e8d1b1a3e) (q (ReplayFast.packedGroup 6 0xc40f742f785c232da174c06303390b8695382c3100e15240b1854d21a90b0e3bb8852813348a404c429b8a060bda0a1c0a7028502a64f580a882131dbc084428f800a0ba20e2c1f7038909ae0748d4880030224000413d83ee04f2133c0e92e6d09560fb837e827704ec12e424b863e1732035c33f084900c6018806a846b11ec05d421381da08d2091ca97024507f6308899a828b111c0a241f3858e034c00f41e588fe56ba046c19518b602340f8416381125e2c04a80f4828f03a441540a39db6028c74f409f9e664882040c0e9013e011c16d803302c6051c47991750101058e0b197d0839303a432040c5895603120b9c77f0eee292a0b6c335066e005ca66415d853605ba06ac0e90bf605741e040c581d20514be8877f018a027a040c0470d5e1ad41478267065204c4a2d8080818b011c32c80c50066035417c88f30d5e0a3c04083290d6a516a06ac04702610316019844b018a5f444d8816b02620014131957e8193021403180c2818b0634be840c18ac2230c27e85fd0a4e5544ab694ed039209b44f440118082112c0f280110182384413a8e3c818301040f2801104fa0a0c7034011818200440f2828104fa0322060c0110896035c28a81531dd606dc062401183ca0a0422580410a2a1044125807f0022054c0608195078a06dc0de84ef01ba09e446c81f303e1004624b80110d92037405f80ee819354dc06b851501aa384c062c1950183125c953801081474edc00f402380461cb439091eb1939008e9538022805b00bc01680c8804703040238089015e0b6c057816d01821cb438c872b00ee1c3405187b70f7a0edc161867d23d616a48f181f50045028e03b80af02da0304019808903fa1f9c993879123d64d0c03b872b0e321c34057821302e6028c25780c483fb02248f6416d81821cb41ac87190e5600cc10992270f26262c917826b03fa0ab40e095dd086e16f405140c1818205b401f8a45254e0a2c203416d8066022406092a7015e5acc145816d2e06036a0b6d2a704c60304044958b09aa0edc1c092168183030410c92a704c653e4406931b02d905ce17087f682db02240f5982f2d8a0b6c184816c818315045218219254e098ca7c821301121d54b1c817304aa07ac2a091eb101a466c8f180c12d8a07e414a82f505ba3f4405197fb144e0c1489f4219a54e02ba065c0630431008601080ca8027004cad6432b80262382193c01316b1015e0108056827f004c09f40e78026039a0e0c021038109ee010827a863f00841d5431d8026117a081c01302050ba600982e8862b004c9f94313804258aa054c01301510c36009925c860f004c3f9405580260152027c013009d0a36009828c8607004c9e642ad80420ab217fc01306e90a7e009829e85f7004c2e742f380423e2a178c02113390bae009877085c300846dd42dd80421ca216ac01313710b26009938e858f004c68842c38042170215dc01315290ac60098daa855f004c53b42ab80262a2a14ec0132b350a6e0108714853300844b0428b8026512a13bc01329dd099e010894684c7004ca474261804225020efc02103bd096e01088dc815b004c05640ab802602aa057c013015d09660098ac884a3004c589424d80262c3a118c01315c908860098b3a8433004c595421580262ce2106c013160107fe0098b1e83e3004c59141db80262bea0d4c0131605067e0098b1a833b004c579419380262ad20bac013155905960098ac082b7004c561410f80262c1a078c013167d03be0098b2081a7004c25b40c780262c2a061c013159d02ee0098b24814b004c58e40a382ea004e8f580128143166c0694013802603c40508215014a02ea050c01304424bac05180a1018e004c8d08221283a02248c381ff018602dc9ee90b8818f507405080c703b64d2c8f585b10b5a004c8d0935509e21524bce897f28b6507404482db044247ac05d40c7802646840d480a08177507404480bb0026043a051d34b00260884a0e808901de031c05191eb05a9031e8f58584814715e40638021014247ac05d801312e6028c0b29186821f58a464c80ef0b8625ca063c0c7033903ae1428152819f187432f40cb8482094ca0c40b9833e01fa04dc0830461004608780cf001a002c0208509002202142a7963c802305dc312850904961cc408791f7049a3114a4a8aab00fe15e40678011001a010421f8515082203acaed8a7d055a032c9ba82190ba6119cbf38f69091e064c3538251041a026c6948d2b1a161fec13380b903e2103466b409b841a056c12c8cf319f233ec3e7809a84b30fb412c8d0d1a6202e439f8d3304ce1fec1114259897624cc46a84ea84a32c945918b1b16162c743fd8844849b1424312824b2aa601fc2bc80330a2a10440ca85b10b5e153c29c8085023a081c27788db10920c941ca9265175e00645468d2a821f0cac08781950a1201fc91c80330a2a093408e846f0109093612692ad05a90936773827d1ce9043e28a810e84971ddc18e40cb8a12189427f9495019508cea04857484630fbca62422780860d6c113422980de51040d78667113a2284454890f08b2452c2aa952a844f27ac6e3415f822e036a096c237059902febc5812d0426008407480331056057c99a933323d607d4b9b8e4505c60b7c8f686b30d621abc05f862704661824ab3870325b62d720afc12d02be) (ReplayFast.packedGroup 6 0x14143c28b4506b2144206bc59501a5035606b80c98d9200aa062d23905020cb205fc15f011502d64a59117015b00147924045867e0a3c4a5401381620054bc5839502c61f2c009929f0b3e0b84953833f1c82023498d94ad101a1f140228bc518b2315c40080ad07ae3122056c5792bd20212022c02b059a2514167978502fa3d2c7fd8045303902ae045800101b6252c08b8b328003252c0558001166502ae055861d067e055415386231c82406c18c8479114e20cc80581b7089a52fc00f40ab902a252a054c37d02d9027600e82da807302c40c1401d80724a9c131801d00da0a2c31194770bd60d0a01fc72d280d007601c801d05a200fcae582612d6901e600a830280eb00cc5994071802a07ca01cc0b10071012e00a80d28073012c146807500720cfc599947702bd00e6020804b051a0c64025807520160b5c015801d05a20a9c04e901b002a00e427084191142243c44e88a9227618447db866900f240b4038948906ee065423585a104ee0b1c00f4079802a00fc18480790b42007c05682ea80f301e4bfe830927d2166c0e897f923164e3415485fd04b60cf204ec02b013a19a47db409d8c7e00ac270901b0c2200e48b2841880eb012c1468075011706943bc4075803a152c025828d05f201ce17480848097022c00e803f280e0cfc0c3948709c20b4414680ab05160c24033807300ea02c48f583f507ee07dc3f487e7071e08cc71485850b5a409c74e8fdf1fe63de4202804a811700fca439214810f03e40fe401d8162021c00e806d808e5e2a00ec06d010e0b8495391eb0c4e00fc39b84990e0600742d4828d00da189c03f808705c21cdc381808a803b4a9c00e80aa810f47ac036803f010e027405485ab280e189c02397d503360fd2054c08700da02748f586270396169cbe28156813b01b403f828d2472189c04e408780da05bc03f91eb0c4e0b4401f828d054e49f4043809d824e0d8c459408780f215e42d38123015615840d78247016a027404383bd015102d605a8faa8153005467b409d81523f62043c09d016a021c1de80a99fba139c748408788a2021c05440b59f62139c74340a999ea031c0a8883719de4af4642409d9f563a5c7ec901320a20d141de86fd07d1022e91c812680db022c2a7807f013a022c05882d7007e0a3491c80ab06125d24805924900e616c4092929f05f201b204ec049011701fc04580b1013a48e4953803f051a5d2492485a7256a02a400a80d32f8a44bc2a987eb09a60bc418140ad808e4852054c015051a007c163808501661aec17582bd06250276b95808b80fe02c4168803f05ae0a3404587cb253e1f2415b82630156572c0d0801524921c3c25180e680db0054181806d003d022e91c828d01622fb4ba4406d802a0b64175405f802a022c0b1805f051a02c400f861d0086114c222803305be1054129806d242a45fc56a94e32e020b1c973827a80db0054021854b0a9e089c16390c900d9024690a917f270a04da045c01500be00cc007406d8122041c13d405f8162058c019808b00da04fc0e9805f1e4901b622580331e4a001488b806c8117058c015801f088a112c012836d1e2a381c8ed88a7106623fc78282e3003e381c78a802b1e2e223c99c8f1880db0a9cb1a405f807a08dc02f804f027e02a414e80ad05fe0b549539101022201e41af813d05e61c9c045405f800a08dc01e96c5097d00160448005004b04b40158613046e017c04e80b5203628cc226801f12121aa403688a7260a01bc7db883304f20cfc81694bf1ff206bca4b88e7088a009205ac44b14610276198808f846e07ba02fc2371c8200cc1874051802a174422180d3201a11ac22681a68057014401591cf2091014605a814c805702fc82480c91dca40647509819113a2074028864b0802031401593f505a6017c0f581171c7e023c7f1822d01ee08ac40d8fb508860272028c051018a035471f81eb2091035606280c920323a8411b81e9054e479c0db9008819303141aa844b029903167fb8285017f411405ac03320910276037902b180e408a040c54129c100560a2809d2fa202d4074809d01025f4406d8817044a051c135814b03921abc00580150752091415091250191027615397d1010202fc1129335010a065406a812106d60314223809c818b138405897d1018a0204361816b0066087c0e38131291a06c40148e34826302040988e30836306c418a41c7afa200cc10f8267018a03a414d84f5208215bc4e041b189c202c4be880c50d86541ca46858b0536409a098c16b05360cc40d8901481ab19741d880d4818b0314be881c702620d2c10080da82630204098826a8403020409841cd8bea17b44f341c7afa2011c37981c71e7105162258144838f02040e6412f867e4a4a040c201089a5f4410086590ca619740e38081025d08060a38817266a080216cc2d90ef10016002803d051a0caa0aec15d2b650c7e50788fe861b3594a31430980f202aa0ffc38d226104de42983f70fd204da0f8c5d125d107be0198f6c82f3614c0f781790752458c18d832303fe031c0f88541010907c610781f10a6a55f403f962d032907c610781f1061a0e9c3e3853300fd05e60f780bb2266021417081f1061a0e9c0bc41ef8a82068a0bcc53300fe07fc10787c7017641b49538194823b554484286db040500c608e81790236)))) (q (q (ReplayFast.packedGroup 6 0x6bc65985b10b121d64270873501ce01c4876844d0c9a43ea03bc741073a156a038d1eb02ad01a604e82de809f041435f80d1275627fc523873a808b0e9c9f0403d82220e6c0a2403782ea0e6c087401b9c92001c0a940138d9e0322007c2a7008a004c07a807d054e02bc076802b008a004c01b8683018a01f4007910100ee0a9c8f5801b134a1d5ca9994252cde0e641e381690466013c15d8213029613d4282803d2009006e8f5801a807b00dc076802b001e0b2c1f18086803703b4062807d001e440403b82a7053a00f4019801b00fe13d4282809b07de01c40b38490806f03140198037018a01a41989214806f003c109801b01ba08e4153800f220201f403b8045002603b4015801b00fe1524062821301ba0cfca3182a309ea14142a2804104e6182c7898a591e2a3c7478f83e1002207ec24b844313da00dcb4a89c71835006e062807d0082003c109910101da00ac0228013054e138406f801b073e0b2c9d68f14803704f43818077003617b4a9982a3288a02642918539089e442402540df801e084c076802b048e0b2c0c040dd818a01f402080ed0056003c03f850509ea021c1658c0a810f3c4c78a8f1f010e3c72027c07d054e013a062c00f01da00ac80582cb1e490236031813080fb003c1664045801e058c16682a70432003c0b182cd054e440415580ed005627ac9c2928507660114134894b2e9218fc2a58cc2808b003c07682a7021201140b54069801e0a9c16682c92201003e007828d02c603b403e802a801f0314034800f01da3fe40468089005501a603480df001e011c0b180dc81bf003c02381631e0d03761588f0a818b0a9c007816326da0a9c02393e31e0d003e0b182a7018a00cc00740c5818a0a9c9f180ed01ab0a1482340c5818a3bfc07540c5818a03b4015844b27d618440b284451ee6113400f80d502fe27d41378e1881ab059413f40c5858603b4046802a80bf113402f401b8a0a04f438191d70a7e521442b809900361c34188407d8cfe03b415382cd28fa3904076867f054e0b34a3e807c814711ac160408d81da3904076807d859e402a036c0dd01dd004e062816300da004c5b992a700fa053c04680ed018a37e403182ae806f3c7c01b8e6f1e2a3c8478b84e914da106203ed2a7054e0b84051871722ae00cc16284f5015e004c046807d01da058c0158e3b1bf238f47188e390c1603e44cd8e2e811b004c046407d81461414953807d01460a9c0578163059a189c89b800d128a0b0c9b7873701be0a8a051d2a7054e02bc0768e41002601f4046c2a7254e040a03ed2a7054e02bc0b1806d80da0b32009c013254e05c2009c33f054e01f400980ed084e023473783490031023619f82a7014603b45d98df90586004c21392a7010a0e9404640a3802603b45994013854e004c05180ed0155028e04482a700260cfc0518018818b0a9c10c40a381da00ac1678213140629146fc4013867e4a9c198801280fb4a9c8ab80138026053a034c01d23f1019629484e9016d01868bf8031811200ac00f80610d92182c0188011008e036c8fe844f2bba019471880e1063e04b47d58069054e0a447fd814707ae0f644894069808e47f49b6901a80cb007417e4061806200440629016806302240158611080200440238237072a007c06d824f022e00bc8ed88a71066035436490631b4a0a1c116886302520a9c00e8e3d00ca52fc354817700c206bc10380690062103c05181bd250e01f2094c089003e00ac364804726da411a06ac011008e03548a0936d23f202ac0a0812c81ab0044023802f011200ac00f91db1142243c45388330c220a9c00e895f0d0e178c3d080d50252411c327814100ca52fc79b9663025904a600e804706621ddc8fb815881ab00740238e4106621ddc8fb817a802303540948f2104e23bcc00891bd1e4a0cc40c1401181aa04a400f80890056004478a8f210d9209c47798647005e476c44f88c5113a21e40da91bd2bba0dcc36a978d1e3a148c15f91bf08d612842e28f2502e613d4104818f0aa504a613e8011000a00b4044802b202e3a7c8ed88a710c204e40a940d5889e004600f801100820c3c00f80dd14623c8406a80ee819f05540944015802a033a010c0150041003e00a800e830f00540dc417d802a31620acc01502b105be00a897082db005411a416b802a11220b2c01504a5057e00a84bc82af00541754155802a0b1a0a8c0152f39052e00a9206828f00541284145802a2eea09fc015176904c600a8214825b00540ed4127802a0592092c0151701048e00a8b5081e3005407840ef802a03ba08ec0151acd044600a8cea81d3005464740e7802a32d206bc0151779034e069803301b5034e3de87b71342035c39681c1254e174400a845b01a5035e06b83b70f82191406b83b701ce0e14bc540e781ae1ef43db89a105864a9c09189050f82039c10d82e30516097a073c0150222034c06b87b705861ef43478541076e1c044d0936f01d212049538123023a2414aa887c1057250bcb38955f26a60b3400b978b0162039a08ec11d25cd048e16187bd20aa24143e0910105b65e2c98d833101620f5208ec3871c290446161936f01ae0edc3de95510f6e26842ca85d9298a118408e8a470712070a06bc01508fe035cb6940e98c4a5f740ef800d0495039e00a83310066034c23e81e50aba) (q (ReplayFast.packedGroup 6 0xb8c03496c505f2010401180330eee036c36a8c0b09da00c429480f703fa02dc02a850503e229340a181d10275006613a827d002e08dc4498033248d005e11b801708963db400c8359046e005c2258a4a8033005c22582371eda005c0208089002e08dc01386250a2a543c28780cc802f08dc00b80710032011c198803318160d3c1ff855c808f005c013c071000a08dc13a894a803308dc0138017000a006200bc051002e111422693e523d6033a00bc0b1008e01c400b8033046e02d200bc0050162011c038804f046e252c06d952d002e13e2023c0b1009e0d5c044823706b21a4419f800f0266217c452802d00a2027c023894280a3013c11b83591495009e0198026809f001411b804d811e01f200cc0710032109c1a782371e59011e8ed802a80330d2400c4045a92a50ec1564001821e00040d440438066011c4d880ab00e100f601e8043076a1ddc0388005010a1524059807e80870004021403d800200f4021c0f100c6051201ed3c3007a1524bea8186807b1054075803d27860b8406b812307ca01ca01ec3a100e500060008084804b02c40184003824201c2000c06301de004c1f880b1004a1aac0228001007a02142e2804f02da0e9c24f864d0006010a000c64d00261aac05880252dce127c022864d0162058c0268000809f058cac585790b96496451c40018eb2000495394ad055e053c0af8e9e800301c43ac8735208e00140004045807a0114026849f00261aac401804f0b4a02f40ca80a5018e2804021404f807a127c04283a7008a013405880130d5619341f880430176000e401873f15f2000c3d1950c809b02143ac85c5009a05e42a9404d80261b4c24f820c808b00f424f808500261b4c106803d010a0e9c05880250c9a011402687c700fd0136038849f010a0e9c00986ab009a01fc08f8a39125e249c4948847235e220439181ed05da0bbc127826506a60d4418d83bd2c720932026c071093e02141d3864d10060094aae915901964a9c157404580e202141d3864d00261aac40183f10162009427080450e7e4564adb8af90006543408d8119125e1e8c4718b630ab21be42c884c6808b00f424f80438a66067a01ec0b1004a0644009403ba62a004a01ac3a900e100be08e83a7027d00a6004849f0089009e002807c804b083c04240138462068ca6d80b1046247ac6468c9103ce03a2008c0330155002601e83a7073a0492002c0b1001200140b1863f239e0042002c01113f600441468005001e00940b1801f00563b9400980ef0d0e287c0704025804a0044021844302c600a40178027242a5c02013c0110086041c17884f7004e0024007818503160204136856d035604ac03482e6805f47ac02540298022110c01280430052409428680908053058c015800500220a34012844300123b9401486c50d8e017c007802f1b2e3fcc7168fe91fe2065c4c384e32ae206cc228851b113a229c3328669103a232c41981891f4e52c4460808308d61e54049402f850a0012014c00f0d0e24444528909050a3fa2012c009004a0cc4044863e804b47ac008803b0662002402f8031088e05241ca818d022a01fc04285490a66009469c8d3f26e634aa012c33101121f2a008c01100be3db2008c3310159001602f80251e4200147b6400980be00242e880608013141c02f8163005600441468227001200c400f80db005202740178411089e01648e781ff0282028a017c02f064a38c2017c09d00d900a6008802580be473c82340098a0e004491c8227051a058c015805f001e002480b8e3d1fc200bc3088909004a2274814881d0886012c060902108d611fc81d804d0852411c1c9862d06ce189c0cc87650ede019c125400982c6141c00892391dca089c14680430056110c004804b2fea11fc240826d006a38c40288ffb005222b404b8fab035a4b9c02781cf130604da01ac16324723b94484889d11422074025847f08d6058c91c8ee5005600bca588ffd1c66025c7d690250106189c06980e500ad00260b18ee500220a340158507080600240378909113a00d440e94b1203901be8078e31201a199c03782b28013100c0b18ee50a0e0044113828d0056003c05c8d99201e38c48068fd90cce00a4037862f009a11d423b822d018a20bc48594bd288245ac34480d9035e1b1c3d085ab0aaa1a7445d88270012215407e80fb0df61bdc11140c5845a0134317881d0bd20e4ca1186f5202614644be40b98a0e00444848035239e40b201ac1630056199c113828d001e2274450881d121e452c3d080251c5638cc116862f284617a428c86f50dfa60b44be8e5e804b229c4198035045100460b1802b00be004422381010886009478b8f211e2a381c0268479113a207444d846b0095004602f80111ed902be078815b04420a7cbc1409d82c6004a04dc04700e1011602292f6813303fc0434019869a006201bc037074e0212043c2f900e101f626b837100e101cebea8071a3d6067403880630a960212038c071195d017616e805d079501c60078071016232cc12c80e700e6079c65b4073801e01c4a6d832680e301c465980730326084403e94db263632dc5f29385072a0ebc5ec407d80e20c1c039c04900e501c60388cb729b601f403882f680fb06bc2708cb30b1216c40a780b101723a72038c07130fa32cc10580e70b121934079407189c2) (ReplayFast.packedGroup 5 0x80c01d85f7149a0332001c0b10006003400591eb0026009406d80c5018e005c04781170762022c1b18304802f252c0c1805d06fa02ea009c003001a002c98d846f12960ebc04780da800702c4001400d816200ec0058003001a2054009854d05c201fc3bb926880270254005803b00060034009931b101a038c03480bd01b60df41c2805f076e022a009c00b0076000c00681d7017d003600683b100d500360378055001a4c6c5d4864d019d00360eb88930152036a001c00b23d6026c1248055063a000c2d8806500fd002e04a801700460074005912f254e28d410b81d50fce1fac0348a7d001a03242fe80d3014a02c4045400d812a002c03480a1298a008c00e912f0fd6576cb958017011a205403c80d8801702c40098095001601a4170931b0046005c07180db06fa035cac6808b009a003401f401381620254005806900ce00ec8f181f705c24c6c011801701c6004c06d837d0115002e01180170a9200ac05880db015604bca43800b0e8d00ae0588549002e00e4049803b0a8a152c0168023003a0e541538031092e0874042802b00821f443c6864d118d01060a98e2f1ff6018c8f340398a92152c00b80e301b60df40458283064100b61aa80228057018c09340238a96005c06d854901c60df401c401789c20254153809b029a302c0118f450a5200b420b88a71142225c4878a4b0a0a02dc3d48a5f07d606ec00b40238136010412440038006008c04d804e800f0254028801d1c5a138401582a7084e3fd4305807b1fd2001c7f3405d867e543a01ec2e50079000617280008027017400940a9867e02a206cc1350025035e19f82e5039901c60bc807081a70cfc18640d1867e501a011c02300e100860108070819f0cfc0b740cd84aa01c2065d8670025005e00b81e081930b9418540c785ca0712062c2e5099d030603881bf002502f619f822e81770cfc172874e8173285400940b580260cfc9ec40b3867e33a2056c33f27a9029619f810c81470b9470b409f95aa004a04ec33f28c5025ec11807081270cfc8fb4091867e4ec4009408f85ca0cfc944408d8602004a044c71b00e1020e1ae807081030904038406f802e3c82036c2570025019e14a801280c30a4c009405f85ea004a02cc23f00e1015e00b828680ab005c7374051802e3c42027c0171e49013617282a4808f03440094027811a04fa00cc13f0c9a2eda00bc163000a08dc02680b1002e001400c4017804e00ac309800f002e08dc038800505f200cc3bb80db0daa302c01884ed088e03dc294813303fa217c05b88a50a0a110c2e88243009611e4288830f05aa0972013c02b002e08dc002801900e2))) (q (ReplayFast.packedGroup 4 0x3db40ae838f13b60342003c00100062ccc0038283210d001e11d80ea8003000c1fa81f7012e036c039978b000e45fc7b680810aa600248988001008a021a004c09700e6000c8bf800700e2154a000c31b012e01cc8bf809500d2036c7b68553003a093c1fb87e907ea07dc14491310a5e50dc06580b1001602143558063047a0004437839b133d001e00183f70ff20fd4102809500d20a249c280db049e5e2c004854922fe02c4c08807b000e113c00984970d5608f443991af11fa245c17d918f056a006403180ae801b1ff4137800c802700f4017400d8d560fc4a358063123e1e9421d81e2801700f4013400980061524bc5809f01720fd4030806703ea07dc005808100b200240418089241e01b47a391d70225002600180b90016025c04f80c1003a152404a82a7001a004c0048317006d004e2708427064a0a0c28b801b20e1003600180d5000d002e7b68003812a002c00192a72f8a01a400681d7002602c410b924d1296022c00e8a352bb601342fe80ac8027002c00197c5254e00340eb912f0fd61f9c10b972b00920244009801d03aa52e40ee4013812a01a403392a7049210240538313016a0a649c681d9008e4674a5b400d812a000c03482172f8a4a9cb95800b006a026c12480db226219dc029804b199a19f488f80a30aae) (q (ReplayFast.packedGroup 3 0x14400b80da8027025c0d14001801e0002006c0012eae23e4442864d001a004c0b0874302150006000817c80330004aa04017800202ca00ac001072d004e0008c6c801b0004623400b8002310a004c00118e1001e00080c28007001403a4001800200cc0028003016202aa001c0010006105404a917f00fa02640a88015010201640b2863b012e001cbc583f500d2027c21c81f703f202c4009802100b60a5c01b83c3055a00a40064007800602c47fc40038002000c0588042800700140018001006602c44a540038002026c01980b1009d00060028003242a036c001978b0002001c42983f507ee04bc04e81f70fd2) (ReplayFast.packedGroup 2 0x47ac00780070026068c00180050162000400c80aa8003000400780130346000c0588009093e007c22683af29b601bc2a0800c8013000400781a30026000c1d78395000a536c05880090016193403b893110ca015c127801101b5000e007800529b602c4001884d002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37240 : (runProg 6 (evenMask 217) (s37240,get4 s37240 0) p37240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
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
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h20 h38 h58 h88 h94 h96 h100 h102 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s37240 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3269 63),(R (R Z7515 u88 88) u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),Z4348,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5162 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),(R Z6900 u58 58),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3564,(R Z7677 u58 58),(R u65 Z238 65)⟩,⟨(R u20 Z988 20),Z4700,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2007,Z5439,Z2007,Z2007⟩,⟨Z2764,Z7065,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),Z3764,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z4829 u38 38) u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2172,Z5702,Z2172,Z2172⟩,⟨(R u113 Z2943 113),Z7186,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z588 u44 44),Z4060,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1371,Z4988,Z1371,Z1371⟩,⟨Z2354,Z6159,Z2354,Z2354⟩,⟨Z3119,(R Z7331 u58 58),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,(R Z7536 u88 88),(R u65 Z31 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z4436 u38 38) u102 102),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1765,Z5192,Z1765,Z1765⟩,⟨(R u113 Z2573 113),(R Z6932 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z284,Z3635,(R Z7715 u94 94),Z284⟩,⟨Z1072,Z4738,Z1072,Z1072⟩,⟨(R (R Z2051 u36 36) u38 38),Z5504,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2803 u102 102),(R Z7093 u88 88),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z478,Z3831,Z478,Z478⟩,⟨Z1260,(R (R Z4873 u38 38) u102 102),Z1260,Z1260⟩,⟨(R Z2214 u44 44),(R (R Z5801 u38 38) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3004,(R Z7212 u88 88),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z648 79),Z4112,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u20 Z1408 20),Z5030,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2387,(R Z6379 u88 88),Z2387,Z2387⟩,⟨Z3177,Z7395,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3420,(R Z7562 u88 88),(R u65 Z68 65)⟩,⟨Z908,Z4496,Z908,Z908⟩,⟨(R u100 Z1847 100),Z5345,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2633 113),(R (R Z6958 u58 58) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3686,(R Z7753 u58 58),(R u79 Z328 79)⟩,⟨Z1089,Z4765,Z1089,Z1089⟩,⟨Z2104,Z5569,Z2104,Z2104⟩,⟨Z2855,(R (R Z7127 u58 58) u94 94),Z2855,Z2855⟩⟩,⟨⟨Z501,Z3880,Z501,Z501⟩,⟨Z1291,Z4902,Z1291,Z1291⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5817,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3025 63),(R Z7246 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z694,Z4164,Z694,Z694⟩,⟨Z1470,Z5073,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6555,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3220,(R (R Z7443 u58 58) u94 94),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z149 4) 20),Z3496,(R Z7629 u58 58),(R u20 (R u4 Z149 4) 20)⟩,⟨Z969,Z4628,Z969,Z969⟩,⟨(R Z1918 u102 102),Z5393,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2700,Z7031,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z372 4),Z3719,(R Z7816 u58 58),(R u4 Z372 4)⟩,⟨(R Z1127 u94 94),Z4800,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2136,Z5640,Z2136,Z2136⟩,⟨Z2891,Z7159,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z531 15),Z4002,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1328,Z4949,Z1328,Z1328⟩,⟨Z2326,Z5863,Z2326,Z2326⟩,⟨(R Z3096 u44 44),Z7290,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z727 15),Z4264,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1517,Z5111,Z1517,Z1517⟩,⟨(R u49 Z2511 49),Z6643,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3244 63),(R Z7498 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3292 127),(R (R Z7520 u88 88) u94 94),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z4368,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5173,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6906 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z249,Z3578,(R Z7687 u58 58),Z249⟩,⟨Z1023,Z4712,Z1023,Z1023⟩,⟨Z2019,(R (R Z5473 u38 38) u102 102),Z2019,Z2019⟩,⟨(R Z2778 u38 38),(R Z7071 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z446 65),Z3794,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1186,Z4837,Z1186,Z1186⟩,⟨(R u108 Z2176 108),(R (R Z5789 u38 38) u102 102),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2953 113),Z7195,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z603,Z4074,Z603,Z603⟩,⟨Z1387,Z4998,Z1387,Z1387⟩,⟨Z2361,Z6199,Z2361,Z2361⟩,⟨(R u63 Z3128 63),(R Z7351 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3327,(R Z7543 u88 88),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4450,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1788 u36 36),Z5320,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2577 113),Z6944,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z294,Z3642,(R (R Z7722 u58 58) u94 94),Z294⟩,⟨Z1077,Z4747,Z1077,Z1077⟩,⟨(R u100 Z2061 100),Z5518,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u63 Z2814 63),(R Z7106 u58 58),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z483,Z3859,Z483,Z483⟩,⟨Z1268,Z4886,Z1268,Z1268⟩,⟨(R u108 Z2223 108),(R (R Z5805 u38 38) u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3008,Z7220,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z659 79),Z4126,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u96 Z1421 96),Z5040,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2396 u102 102),Z6411,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3197,(R (R Z7400 u88 88) u94 94),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3439,(R (R Z7566 u58 58) u88 88),(R Z87 u68 68)⟩,⟨(R Z913 u84 84),Z4508,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1856 100),(R (R Z5354 u38 38) u102 102),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2645,Z6979,Z2645,Z2645⟩⟩,⟨⟨(R u79 Z340 79),Z3696,Z7766,(R u79 Z340 79)⟩,⟨Z1093,Z4785,Z1093,Z1093⟩,⟨Z2109,Z5580,Z2109,Z2109⟩,⟨Z2871,Z7141,Z2871,Z2871⟩⟩,⟨⟨Z505,Z3885,Z505,Z505⟩,⟨Z1299,Z4908,Z1299,Z1299⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5826,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u127 Z3050 127),(R Z7256 u58 58),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z704,Z4176,Z704,Z704⟩,⟨Z1491,Z5085,Z1491,Z1491⟩,⟨(R Z2476 u44 44),Z6571,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R Z3227 u94 94),(R Z7473 u58 58),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3521,(R Z7636 u94 94),(R u1 Z195 1)⟩,⟨(R u20 Z975 20),Z4644,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1923,Z5401,Z1923,Z1923⟩,⟨(R u49 Z2707 49),(R Z7035 u58 58),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3735,Z7827,(R (R Z400 u68 68) u88 88)⟩,⟨Z1145,Z4809,Z1145,Z1145⟩,⟨Z2154,Z5649,Z2154,Z2154⟩,⟨Z2906,(R Z7169 u58 58),Z2906,Z2906⟩⟩,⟨⟨(R u79 Z545 79),Z4020,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1335 u94 94),Z4960,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2330,Z5870,Z2330,Z2330⟩,⟨(R u108 Z3105 108),(R Z7296 u94 94),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4280 u38 38) u102 102),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1521 u32 32),Z5120,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u49 Z2524 49),Z6659,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),(R Z7502 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3296 127),(R Z7524 u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z767 15),(R (R Z4388 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1712,Z5177,Z1712,Z1712⟩,⟨(R u49 Z2547 49),Z6914,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3595,(R Z7701 u94 94),(R Z269 u38 38)⟩,⟨Z1051,Z4724,Z1051,Z1051⟩,⟨Z2027,(R (R Z5479 u38 38) u102 102),Z2027,Z2027⟩,⟨Z2788,(R Z7082 u88 88),Z2788,Z2788⟩⟩,⟨⟨(R u65 Z452 65),Z3816,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1194 20),Z4845,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2180,(R (R Z5793 u38 38) u102 102),Z2180,Z2180⟩,⟨Z2961,(R Z7203 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z612 u68 68),Z4092,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1392 u95 95),(R (R Z5021 u38 38) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2373 u38 38),(R Z6231 u58 58),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3153 127),Z7368,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3375,(R Z7548 u88 88),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4460,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1798 100),Z5325,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2606 49),(R Z6949 u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3651,(R Z7730 u94 94),(R Z298 u102 102)⟩,⟨Z1081,Z4752,Z1081,Z1081⟩,⟨(R u100 Z2073 100),(R (R Z5554 u38 38) u102 102),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u127 Z2837 127),(R Z7118 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z488,Z3864,Z488,Z488⟩,⟨Z1277,Z4892,Z1277,Z1277⟩,⟨(R u108 Z2269 108),(R (R Z5809 u38 38) u102 102),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3012,Z7234,Z3012,Z3012⟩⟩,⟨⟨Z676,Z4136,Z676,Z676⟩,⟨(R u96 Z1427 96),Z5048,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2400 u102 102),Z6459,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3201,(R Z7405 u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,Z7591,(R u65 Z126 65)⟩,⟨(R u20 Z922 20),(R (R Z4596 u38 38) u102 102),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1871,(R (R Z5383 u38 38) u102 102),Z1871,Z1871⟩,⟨Z2678,(R Z6989 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u79 Z346 79),Z3703,Z7783,(R u79 Z346 79)⟩,⟨Z1108,Z4791,Z1108,Z1108⟩,⟨Z2121,Z5596,Z2121,Z2121⟩,⟨Z2880,Z7148,Z2880,Z2880⟩⟩,⟨⟨Z509,Z3976,Z509,Z509⟩,⟨(R Z1312 u58 58),Z4918,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5835,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3061 127),Z7274,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z712,Z4184,Z712,Z712⟩,⟨(R (R Z1497 u94 94) u95 95),Z5095,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u108 Z2491 108),Z6591,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3233 63),Z7486,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3540,Z7649,(R u1 Z213 1)⟩,⟨(R u20 (R u4 Z980 4) 20),Z4664,(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨Z1983,Z5413,Z1983,Z1983⟩,⟨(R u113 Z2732 113),(R Z7042 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3746,(R Z7832 u58 58),(R (R Z405 u68 68) u88 88)⟩,⟨Z1155,Z4814,Z1155,Z1155⟩,⟨(R u108 Z2163 108),(R (R Z5674 u38 38) u102 102),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z2910 u88 88),Z7173,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z556 79),Z4036,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1340 u94 94),Z4966,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2343,(R Z6099 u58 58),Z2343,Z2343⟩,⟨Z3110,(R Z7310 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z738 15),Z4302,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5134,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),Z6691,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),(R Z7506 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 (R u96 Z3300 96) 127),(R Z7529 u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z788 79),Z4408,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1737 u38 38),Z5188,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2569 113),(R Z6918 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3613,(R Z7709 u94 94),(R Z273 u38 38)⟩,⟨Z1058,Z4733,Z1058,Z1058⟩,⟨Z2038,Z5495,Z2038,Z2038⟩,⟨Z2797,(R Z7088 u88 88),Z2797,Z2797⟩⟩,⟨⟨Z462,Z3827,Z462,Z462⟩,⟨(R Z1206 u32 32),(R (R Z4869 u38 38) u102 102),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2189,(R (R Z5797 u38 38) u102 102),Z2189,Z2189⟩,⟨Z2998,(R Z7207 u88 88),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z634 15),Z4104,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1398,(R (R Z5025 u38 38) u102 102),Z1398,Z1398⟩,⟨Z2380,(R Z6361 u88 88),Z2380,Z2380⟩,⟨(R u127 Z3164 127),Z7385,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3397,(R Z7553 u88 88),(R u1 Z44 1)⟩,⟨(R u20 Z875 20),(R (R Z4480 u38 38) u102 102),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1809,Z5336,Z1809,Z1809⟩,⟨(R u113 Z2622 113),(R Z6953 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3668,(R Z7740 u58 58),(R u15 Z309 15)⟩,⟨Z1085,(R (R Z4759 u38 38) u102 102),Z1085,Z1085⟩,⟨Z2083,(R (R Z5558 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u127 Z2847 127),(R Z7122 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z496,Z3874,Z496,Z496⟩,⟨Z1285,Z4898,Z1285,Z1285⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z5813 u38 38) u102 102),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3016,(R Z7240 u94 94),Z3016,Z3016⟩⟩,⟨⟨Z689,Z4144,Z689,Z689⟩,⟨(R Z1444 u84 84),Z5053,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6499 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3211,(R Z7422 u58 58),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,Z7614,(R u65 Z130 65)⟩,⟨(R Z964 u84 84),(R (R Z4608 u38 38) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1896 u38 38),(R (R Z5387 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u100 Z2685 100),Z7020,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u4 Z364 4),Z3713,Z7799,(R u4 Z364 4)⟩,⟨(R (R Z1123 u88 88) u94 94),Z4796,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2131,(R (R Z5621 u38 38) u102 102),Z2131,Z2131⟩,⟨Z2884,Z7154,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z518 15),Z3988,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1318,Z4938,Z1318,Z1318⟩,⟨Z2301,Z5849,Z2301,Z2301⟩,⟨Z3071,(R Z7282 u58 58),Z3071,Z3071⟩⟩,⟨⟨(R Z720 u94 94),Z4256,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1507,Z5102,Z1507,Z1507⟩,⟨Z2495,Z6619,Z2495,Z2495⟩,⟨(R u63 Z3238 63),(R Z7491 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3553,Z7669,(R u65 Z227 65)⟩,⟨(R u20 (R u4 Z984 4) 20),Z4688,(R u20 (R u4 Z984 4) 20),(R u20 (R u4 Z984 4) 20)⟩,⟨Z2001,Z5424,Z2001,Z2001⟩,⟨(R u113 Z2743 113),Z7051,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3760,Z7849,(R u1 Z415 1)⟩,⟨Z1174,Z4822,Z1174,Z1174⟩,⟨Z2167,(R (R Z5678 u38 38) u102 102),Z2167,Z2167⟩,⟨(R u49 Z2929 49),Z7178,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u4 Z567 4),Z4046,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1364,Z4979,Z1364,Z1364⟩,⟨Z2348,Z6135,Z2348,Z2348⟩,⟨(R u108 Z3114 108),(R Z7316 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z744 79),Z4320,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z5158 u38 38) u102 102),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2532 113),(R Z6887 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,(R (R Z7511 u58 58) u88 88),Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3270 63),(R (R Z7516 u88 88) u94 94),(R u1 Z5 1)⟩,⟨(R (R u79 Z757 79) u95 95),Z4356,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5163 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),Z6901,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3572,Z7682,(R u65 Z239 65)⟩,⟨(R u20 (R u4 Z989 4) 20),Z4704,(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨Z2013,Z5440,Z2013,Z2013⟩,⟨Z2768,Z7066,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z437 65),Z3765,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1181 u95 95),Z4834,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u108 Z2173 108),Z5703,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2946 113),(R Z7187 u58 58),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z594,Z4064,Z594,Z594⟩,⟨Z1375,Z4989,Z1375,Z1375⟩,⟨Z2355,Z6163,Z2355,Z2355⟩,⟨Z3124,Z7340,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3324,(R Z7537 u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z793 79),Z4440,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1782,Z5313,Z1782,Z1782⟩,⟨(R u113 Z2574 113),(R Z6935 u94 94),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z285,Z3637,(R Z7716 u94 94),Z285⟩,⟨Z1074,(R (R Z4742 u38 38) u102 102),Z1074,Z1074⟩,⟨(R (R Z2052 u36 36) u38 38),Z5505,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2804 u102 102),(R (R Z7094 u58 58) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z480,Z3832,Z480,Z480⟩,⟨Z1262,(R (R Z4874 u38 38) u102 102),Z1262,Z1262⟩,⟨(R u108 Z2217 108),(R (R Z5802 u38 38) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3005,(R Z7213 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z656 79),Z4116,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u20 Z1409 20),Z5032,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2390,(R Z6387 u88 88),Z2390,Z2390⟩,⟨Z3185,(R Z7396 u58 58),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3432,(R (R Z7563 u58 58) u88 88),(R u65 Z69 65)⟩,⟨Z910,Z4498,Z910,Z910⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5348,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2634 113),(R Z6970 u58 58),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3689,Z7755,(R u79 Z331 79)⟩,⟨Z1090,Z4766,Z1090,Z1090⟩,⟨Z2105,Z5571,Z2105,Z2105⟩,⟨Z2859,Z7133,Z2859,Z2859⟩⟩,⟨⟨Z502,Z3881,Z502,Z502⟩,⟨Z1293,Z4903,Z1293,Z1293⟩,⟨(R u108 Z2278 108),Z5819,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3037 63),(R (R Z7247 u58 58) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z695,Z4168,Z695,Z695⟩,⟨Z1471,Z5074,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6559,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3224,(R Z7452 u58 58),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),Z3508,Z7630,(R u20 (R u4 Z158 4) 20)⟩,⟨(R u20 Z971 20),Z4632,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1919 u102 102),Z5394,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2701 49),Z7032,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z377,Z3722,(R Z7817 u58 58),Z377⟩,⟨(R (R Z1128 u88 88) u94 94),Z4801,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2141,Z5643,Z2141,Z2141⟩,⟨Z2896,Z7161,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4014 u38 38) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1329,Z4950,Z1329,Z1329⟩,⟨Z2327,Z5864,Z2327,Z2327⟩,⟨(R (R Z3097 u44 44) u58 58),(R Z7291 u58 58),(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z730 15),Z4266,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1518,Z5112,Z1518,Z1518⟩,⟨(R u49 Z2514 49),Z6647,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3245 63),(R Z7499 u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3293 127),(R (R (R Z7521 u58 58) u88 88) u94 94),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),Z4372,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5174,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),Z6907,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z258,Z3579,(R Z7693 u94 94),Z258⟩,⟨Z1025,Z4716,Z1025,Z1025⟩,⟨Z2022,(R (R Z5474 u38 38) u102 102),Z2022,Z2022⟩,⟨(R Z2779 u38 38),Z7078,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z447 65),Z3810,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1188 20),(R (R Z4840 u38 38) u102 102),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u108 Z2177 108),(R (R Z5790 u38 38) u102 102),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2955 113),Z7198,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u108 Z604 108),Z4076,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1388 u95 95),Z4999,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2364,Z6207,Z2364,Z2364⟩,⟨(R u63 Z3140 63),(R (R Z7352 u58 58) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3352,(R Z7544 u88 88),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4452,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1789 u36 36),Z5321,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2593,(R Z6946 u88 88),Z2593,Z2593⟩⟩,⟨⟨(R Z295 u102 102),Z3644,(R Z7727 u94 94),(R Z295 u102 102)⟩,⟨Z1078,Z4748,Z1078,Z1078⟩,⟨(R u100 Z2062 100),(R (R Z5523 u38 38) u102 102),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z2815 63),(R Z7107 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z484,Z3860,Z484,Z484⟩,⟨Z1271,Z4888,Z1271,Z1271⟩,⟨Z2229,(R (R Z5806 u38 38) u102 102),Z2229,Z2229⟩,⟨Z3009,(R Z7226 u58 58),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z660 79),Z4128,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1423,Z5044,Z1423,Z1423⟩,⟨Z2397,Z6423,Z2397,Z2397⟩,⟨(R Z3198 u58 58),(R Z7401 u88 88),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3452,(R Z7577 u58 58),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z914 u84 84),Z4510,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5356,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2647,Z6980,Z2647,Z2647⟩⟩,⟨⟨(R u79 Z341 79),Z3697,(R Z7767 u58 58),(R u79 Z341 79)⟩,⟨Z1094,Z4786,Z1094,Z1094⟩,⟨Z2110,Z5583,Z2110,Z2110⟩,⟨Z2872,Z7143,Z2872,Z2872⟩⟩,⟨⟨Z506,Z3886,Z506,Z506⟩,⟨Z1300,(R (R Z4912 u38 38) u102 102),Z1300,Z1300⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5828,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u127 Z3051 127),(R Z7264 u58 58),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z706,Z4178,Z706,Z706⟩,⟨(R (R Z1494 u94 94) u95 95),Z5088,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R Z2477 u44 44),Z6575,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3228 u94 94),(R Z7478 u58 58),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3525,(R Z7640 u94 94),(R u1 Z199 1)⟩,⟨(R u20 (R u4 Z976 4) 20),Z4648,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1977,Z5402,Z1977,Z1977⟩,⟨(R u49 Z2719 49),(R Z7036 u58 58),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z401 u68 68),Z3737,Z7828,(R Z401 u68 68)⟩,⟨Z1151,Z4810,Z1151,Z1151⟩,⟨(R (R Z2157 u44 44) u58 58),Z5650,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R Z2907 u88 88),Z7170,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z550 79),Z4024,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1336 u94 94),Z4962,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2338,Z5871,Z2338,Z2338⟩,⟨Z3106,(R Z7307 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z734 15),Z4290,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1526 u32 32),Z5123,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 Z2525 113),Z6663,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),(R Z7503 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R u96 Z3297 96) 127),(R Z7525 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z785 79),Z4392,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5183,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2548 49),Z6915,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3596,(R (R Z7704 u58 58) u94 94),(R Z270 u38 38)⟩,⟨Z1052,Z4726,Z1052,Z1052⟩,⟨Z2028,(R (R Z5480 u38 38) u102 102),Z2028,Z2028⟩,⟨Z2790,(R Z7083 u88 88),Z2790,Z2790⟩⟩,⟨⟨Z455,Z3817,Z455,Z455⟩,⟨(R u20 Z1195 20),Z4846,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2181,(R (R Z5794 u38 38) u102 102),Z2181,Z2181⟩,⟨Z2992,(R (R Z7204 u88 88) u94 94),Z2992,Z2992⟩⟩,⟨⟨Z618,Z4098,Z618,Z618⟩,⟨(R Z1393 u95 95),(R (R Z5022 u38 38) u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2375,Z6283,Z2375,Z2375⟩,⟨(R u127 Z3154 127),Z7380,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3380,(R Z7549 u88 88),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4464,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1799 100),(R (R Z5331 u38 38) u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2608 49),(R Z6950 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3661,(R (R Z7731 u58 58) u94 94),(R Z299 u102 102)⟩,⟨Z1082,Z4753,Z1082,Z1082⟩,⟨(R u100 Z2074 100),(R (R Z5555 u38 38) u102 102),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u127 Z2840 127),(R Z7119 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z491,Z3866,Z491,Z491⟩,⟨Z1280,Z4893,Z1280,Z1280⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R Z5810 u38 38) u102 102),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3013,Z7235,Z3013,Z3013⟩⟩,⟨⟨Z677,Z4138,Z677,Z677⟩,⟨(R u96 Z1432 96),Z5050,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2401,Z6467,Z2401,Z2401⟩,⟨(R Z3203 u58 58),(R Z7407 u88 88),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3463,(R Z7596 u58 58),(R u65 Z127 65)⟩,⟨Z960,(R (R Z4600 u38 38) u102 102),Z960,Z960⟩,⟨(R Z1892 u38 38),(R (R Z5384 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u100 Z2679 100),(R Z6990 u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z349,Z3704,(R Z7786 u58 58),Z349⟩,⟨Z1109,Z4792,Z1109,Z1109⟩,⟨Z2122,(R (R Z5617 u38 38) u102 102),Z2122,Z2122⟩,⟨Z2881,Z7150,Z2881,Z2881⟩⟩,⟨⟨Z510,Z3978,Z510,Z510⟩,⟨(R Z1314 u58 58),Z4919,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u108 Z2291 108),Z5843,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3062 127),Z7275,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z715,Z4186,Z715,Z715⟩,⟨(R Z1499 u95 95),Z5098,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u108 Z2492 108),Z6595,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3234 63),(R Z7487 u58 58),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3542,(R Z7651 u58 58),(R u65 Z221 65)⟩,⟨(R u20 Z981 20),Z4676,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1984,Z5415,Z1984,Z1984⟩,⟨(R u113 Z2733 113),Z7043,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z406,Z3756,(R Z7839 u58 58),Z406⟩,⟨Z1167,(R (R Z4817 u38 38) u102 102),Z1167,Z1167⟩,⟨(R u108 Z2164 108),(R (R Z5675 u38 38) u102 102),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2911 u88 88),(R Z7174 u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z557 79),Z4038,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1341,(R (R Z4970 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2344,(R Z6115 u88 88),Z2344,Z2344⟩,⟨(R u108 Z3111 108),(R Z7311 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z741 15),Z4306,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u96 Z1651 96),Z5136,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2529 113),(R Z6697 u58 58),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3257 127),(R Z7508 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3317,(R (R Z7530 u58 58) u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z789 79),Z4418,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u100 Z1752 100),Z5189,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2570 113),(R Z6921 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z275,Z3620,(R (R Z7711 u58 58) u94 94),Z275⟩,⟨Z1063,Z4735,Z1063,Z1063⟩,⟨Z2039,Z5496,Z2039,Z2039⟩,⟨(R Z2800 u102 102),(R Z7089 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z471,Z3828,Z471,Z471⟩,⟨Z1235,(R (R Z4870 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2203,(R (R Z5798 u38 38) u102 102),Z2203,Z2203⟩,⟨Z3001,(R Z7208 u88 88),Z3001,Z3001⟩⟩,⟨⟨(R u79 Z645 79),Z4106,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u20 Z1402 20),(R (R Z5026 u38 38) u102 102),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2381,(R Z6363 u88 88),Z2381,Z2381⟩,⟨(R u127 Z3165 127),(R Z7387 u58 58),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3399,(R Z7554 u88 88),(R u1 Z45 1)⟩,⟨(R u20 Z877 20),Z4484,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1817,Z5337,Z1817,Z1817⟩,⟨(R u113 Z2623 113),(R Z6955 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3670,(R Z7747 u58 58),(R u15 Z315 15)⟩,⟨Z1086,Z4761,Z1086,Z1086⟩,⟨Z2084,Z5562,Z2084,Z2084⟩,⟨(R u127 Z2849 127),(R Z7124 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z497,Z3875,Z497,Z497⟩,⟨Z1286,Z4899,Z1286,Z1286⟩,⟨(R u108 Z2274 108),(R (R Z5814 u38 38) u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3017,(R Z7241 u94 94),Z3017,Z3017⟩⟩,⟨⟨Z690,(R (R Z4154 u38 38) u102 102),Z690,Z690⟩,⟨Z1447,Z5054,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6507 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3214,(R Z7440 u94 94),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3491,Z7616,(R Z139 u68 68)⟩,⟨(R Z965 u84 84),(R (R Z4612 u38 38) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1911,(R (R Z5388 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u100 Z2687 100),(R Z7021 u58 58),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u4 Z365 4),Z3715,(R Z7802 u58 58),(R u4 Z365 4)⟩,⟨(R (R Z1124 u88 88) u94 94),Z4797,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2133,(R (R Z5622 u38 38) u102 102),Z2133,Z2133⟩,⟨Z2885,Z7155,Z2885,Z2885⟩⟩,⟨⟨(R u15 Z519 15),Z3992,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1322,(R (R Z4943 u38 38) u102 102),Z1322,Z1322⟩,⟨Z2302,Z5852,Z2302,Z2302⟩,⟨(R (R Z3092 u44 44) u58 58),Z7287,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R Z721 u94 94),Z4258,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1508,(R (R Z5106 u38 38) u102 102),Z1508,Z1508⟩,⟨Z2504,Z6623,Z2504,Z2504⟩,⟨(R u63 Z3239 63),(R Z7494 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3557,Z7670,(R u65 Z232 65)⟩,⟨(R u20 Z985 20),Z4692,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2003,Z5427,Z2003,Z2003⟩,⟨(R u113 Z2744 113),(R Z7052 u58 58),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3761,(R Z7850 u58 58),(R u1 Z420 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4823,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2168,(R (R Z5679 u38 38) u102 102),Z2168,Z2168⟩,⟨(R u49 Z2930 49),Z7181,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z568,Z4050,Z568,Z568⟩,⟨Z1366,(R (R Z4982 u38 38) u102 102),Z1366,Z1366⟩,⟨Z2349,Z6143,Z2349,Z2349⟩,⟨Z3115,(R Z7317 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z746 79),Z4324,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R (R Z5159 u38 38) u102 102),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2533 113),Z6894,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),(R (R Z7512 u88 88) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3272 63),(R (R Z7518 u88 88) u94 94),(R u1 Z8 1)⟩,⟨Z758,Z4360,Z758,Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5164 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),Z6902,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z244,Z3575,(R Z7684 u58 58),Z244⟩,⟨(R u20 (R u4 Z990 4) 20),Z4708,(R u20 (R u4 Z990 4) 20),(R u20 (R u4 Z990 4) 20)⟩,⟨Z2015,(R (R Z5445 u38 38) u102 102),Z2015,Z2015⟩,⟨(R Z2776 u38 38),(R Z7067 u58 58),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z440 65),Z3773,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1183 20),Z4835,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u108 Z2174 108),Z5704,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2947 113),(R Z7188 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u108 Z595 108),Z4068,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1376,Z4990,Z1376,Z1376⟩,⟨Z2358,(R Z6167 u58 58),Z2358,Z2358⟩,⟨(R u63 Z3125 63),(R Z7349 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,(R (R Z7538 u58 58) u88 88),(R u65 Z34 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4444,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1786 u36 36),Z5314,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2575 113),Z6939,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z287,Z3639,(R (R Z7717 u58 58) u94 94),Z287⟩,⟨Z1075,Z4744,Z1075,Z1075⟩,⟨(R (R Z2053 u36 36) u38 38),Z5506,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2805 u102 102),Z7103,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z481,Z3854,Z481,Z481⟩,⟨Z1265,(R (R Z4875 u38 38) u102 102),Z1265,Z1265⟩,⟨(R u108 Z2218 108),(R (R Z5803 u38 38) u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3006,(R (R Z7214 u58 58) u88 88),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z657 79),Z4118,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1410,Z5033,Z1410,Z1410⟩,⟨Z2393,(R Z6389 u88 88),Z2393,Z2393⟩,⟨Z3186,(R Z7397 u58 58),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3434,(R Z7564 u88 88),(R u65 Z70 65)⟩,⟨(R Z911 u84 84),Z4500,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5349,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2635 113),(R Z6971 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3690,(R Z7758 u58 58),(R u79 Z334 79)⟩,⟨Z1091,Z4767,Z1091,Z1091⟩,⟨Z2107,Z5573,Z2107,Z2107⟩,⟨Z2860,(R Z7136 u58 58),Z2860,Z2860⟩⟩,⟨⟨Z503,Z3882,Z503,Z503⟩,⟨Z1294,Z4905,Z1294,Z1294⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5823,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u127 Z3045 127),Z7254,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z697,Z4172,Z697,Z697⟩,⟨Z1473,(R (R Z5079 u38 38) u102 102),Z1473,Z1473⟩,⟨Z2454,Z6563,Z2454,Z2454⟩,⟨(R Z3225 u94 94),(R Z7467 u58 58),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u36 36),Z3515,(R Z7631 u58 58),(R (R u4 Z163 4) u36 36)⟩,⟨(R u20 (R u4 Z973 4) 20),Z4636,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R Z1920 u102 102),Z5399,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2705 49),(R Z7033 u58 58),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z383,Z3724,Z7819,Z383⟩,⟨Z1129,(R (R Z4804 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2143,Z5647,Z2143,Z2143⟩,⟨Z2897,(R Z7162 u58 58),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4015 u38 38) u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1330,Z4953,Z1330,Z1330⟩,⟨Z2328,Z5865,Z2328,Z2328⟩,⟨(R u108 Z3100 108),(R Z7292 u58 58),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z731 15),Z4268,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1519,Z5114,Z1519,Z1519⟩,⟨(R u49 Z2515 49),(R Z6649 u58 58),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),(R (R Z7500 u58 58) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R u96 Z3294 96) 127),(R Z7522 u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),Z4374,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5175,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2544 49),Z6910,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z261,Z3589,(R Z7694 u94 94),Z261⟩,⟨Z1046,Z4718,Z1046,Z1046⟩,⟨Z2024,(R (R Z5477 u38 38) u102 102),Z2024,Z2024⟩,⟨Z2781,Z7080,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z449 65),Z3811,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1189 20),Z4842,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u108 Z2178 108),(R (R Z5791 u38 38) u102 102),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2956 113),Z7200,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4086 u38 38) u102 102),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1389 u95 95),Z5000,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2367,Z6219,Z2367,Z2367⟩,⟨(R u127 Z3151 127),Z7359,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3359,(R (R Z7545 u58 58) u88 88),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4456,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1796 100),Z5323,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2594,(R Z6947 u88 88),Z2594,Z2594⟩⟩,⟨⟨(R Z296 u102 102),Z3645,(R Z7728 u94 94),(R Z296 u102 102)⟩,⟨Z1079,Z4749,Z1079,Z1079⟩,⟨(R u100 Z2063 100),Z5525,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z2826 63),Z7111,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z485,Z3861,Z485,Z485⟩,⟨Z1273,Z4890,Z1273,Z1273⟩,⟨Z2230,(R (R Z5807 u38 38) u102 102),Z2230,Z2230⟩,⟨Z3010,(R Z7227 u94 94),Z3010,Z3010⟩⟩,⟨⟨Z669,Z4132,Z669,Z669⟩,⟨Z1424,Z5045,Z1424,Z1424⟩,⟨(R Z2398 u102 102),Z6435,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3199 u58 58),(R Z7402 u88 88),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3456,(R Z7585 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨Z915,Z4512,Z915,Z915⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5360,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u20 Z2665 20),(R Z6982 u94 94),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u79 Z343 79),Z3699,(R Z7768 u58 58),(R u79 Z343 79)⟩,⟨Z1095,Z4787,Z1095,Z1095⟩,⟨Z2115,(R (R Z5589 u38 38) u102 102),Z2115,Z2115⟩,⟨Z2875,(R Z7144 u58 58),Z2875,Z2875⟩⟩,⟨⟨Z507,Z3914,Z507,Z507⟩,⟨Z1302,Z4916,Z1302,Z1302⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5832,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3056 127),Z7265,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z708,Z4180,Z708,Z708⟩,⟨(R (R Z1495 u94 94) u95 95),Z5089,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2478,Z6579,Z2478,Z2478⟩,⟨(R Z3229 u94 94),Z7484,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3536,(R Z7641 u94 94),(R u1 Z200 1)⟩,⟨(R u20 Z977 20),Z4652,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1978,Z5406,Z1978,Z1978⟩,⟨(R u113 Z2727 113),Z7037,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3739,(R Z7829 u58 58),(R Z403 u88 88)⟩,⟨Z1153,Z4811,Z1153,Z1153⟩,⟨(R (R Z2159 u44 44) u58 58),Z5652,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R Z2908 u88 88),(R Z7171 u58 58),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u79 Z551 79),Z4028,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1337 u94 94),Z4963,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2339,Z5872,Z2339,Z2339⟩,⟨(R u108 Z3107 108),(R Z7308 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z735 15),Z4296,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5125,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),Z6667,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),(R Z7504 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3298 127),(R Z7527 u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),Z4400,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5186,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2551 49),(R Z6916 u58 58),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3598,(R Z7705 u94 94),(R Z271 u38 38)⟩,⟨Z1053,Z4728,Z1053,Z1053⟩,⟨Z2029,Z5484,Z2029,Z2029⟩,⟨Z2792,(R (R Z7084 u88 88) u94 94),Z2792,Z2792⟩⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,⟨Z1198,Z4847,Z1198,Z1198⟩,⟨Z2182,(R (R Z5795 u38 38) u102 102),Z2182,Z2182⟩,⟨Z2994,(R Z7205 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z621 15),Z4100,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1394,(R (R Z5023 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2377,(R Z6347 u58 58),Z2377,Z2377⟩,⟨(R u127 Z3162 127),Z7381,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3392,(R Z7550 u88 88),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4466,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1800 100),Z5332,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2610 49),(R Z6951 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z300,Z3663,(R (R Z7732 u58 58) u94 94),Z300⟩,⟨Z1083,Z4754,Z1083,Z1083⟩,⟨(R u100 Z2075 100),(R (R Z5556 u38 38) u102 102),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u127 Z2841 127),(R Z7120 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z492,Z3868,Z492,Z492⟩,⟨Z1282,Z4894,Z1282,Z1282⟩,⟨(R u108 Z2271 108),(R (R Z5811 u38 38) u102 102),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3014,(R Z7237 u58 58),Z3014,Z3014⟩⟩,⟨⟨Z687,Z4140,Z687,Z687⟩,⟨(R u96 Z1433 96),Z5051,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6479,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3208,(R Z7409 u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3465,(R Z7604 u58 58),(R u65 Z128 65)⟩,⟨Z961,(R (R Z4604 u38 38) u102 102),Z961,Z961⟩,⟨(R Z1893 u38 38),(R (R Z5385 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u100 Z2681 100),(R (R Z6991 u58 58) u94 94),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z353,Z3707,(R Z7793 u58 58),Z353⟩,⟨Z1112,Z4793,Z1112,Z1112⟩,⟨Z2128,(R (R Z5618 u38 38) u102 102),Z2128,Z2128⟩,⟨Z2882,(R Z7151 u58 58),Z2882,Z2882⟩⟩,⟨⟨Z511,Z3980,Z511,Z511⟩,⟨Z1316,Z4920,Z1316,Z1316⟩,⟨Z2295,Z5846,Z2295,Z2295⟩,⟨(R u127 Z3063 127),Z7276,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4188,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1505,Z5099,Z1505,Z1505⟩,⟨(R u108 Z2493 108),(R Z6599 u58 58),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3235 63),(R Z7488 u58 58),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3543,Z7660,(R u65 Z225 65)⟩,⟨(R u20 (R u4 Z982 4) 20),Z4680,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1989,Z5416,Z1989,Z1989⟩,⟨(R u113 Z2738 113),Z7049,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3758,(R Z7841 u58 58),(R u1 Z411 1)⟩,⟨Z1168,Z4819,Z1168,Z1168⟩,⟨(R u108 Z2165 108),(R (R Z5676 u38 38) u102 102),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2912,Z7176,Z2912,Z2912⟩⟩,⟨⟨Z562,Z4040,Z562,Z562⟩,⟨Z1362,Z4975,Z1362,Z1362⟩,⟨Z2345,(R Z6125 u94 94),Z2345,Z2345⟩,⟨Z3112,(R Z7313 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z742 79),Z4310,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),Z5137,(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2530 113),(R Z6707 u58 58),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),(R Z7509 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3318,(R Z7531 u88 88),(R u65 Z29 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4420,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u100 Z1753 100),Z5190,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2571 113),Z6929,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z276,Z3632,(R Z7712 u94 94),Z276⟩,⟨Z1070,Z4736,Z1070,Z1070⟩,⟨Z2040,Z5499,Z2040,Z2040⟩,⟨Z2801,(R Z7091 u88 88),Z2801,Z2801⟩⟩,⟨⟨Z472,Z3829,Z472,Z472⟩,⟨Z1236,(R (R Z4871 u38 38) u102 102),Z1236,Z1236⟩,⟨Z2204,(R (R Z5799 u38 38) u102 102),Z2204,Z2204⟩,⟨Z3002,(R Z7209 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z646 79),Z4108,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u20 Z1403 20),(R (R Z5027 u38 38) u102 102),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2384,(R Z6367 u88 88),Z2384,Z2384⟩,⟨(R u127 Z3166 127),Z7392,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3412,(R (R Z7556 u58 58) u88 88),(R u65 Z66 65)⟩,⟨Z889,Z4488,Z889,Z889⟩,⟨(R u100 Z1845 100),Z5339,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2624 113),(R Z6956 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3680,Z7750,(R u15 Z318 15)⟩,⟨Z1087,Z4762,Z1087,Z1087⟩,⟨Z2095,Z5567,Z2095,Z2095⟩,⟨(R u127 Z2850 127),(R Z7125 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z498,Z3876,Z498,Z498⟩,⟨Z1287,Z4900,Z1287,Z1287⟩,⟨(R u108 Z2275 108),(R (R Z5815 u38 38) u102 102),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3018,(R Z7242 u94 94),Z3018,Z3018⟩⟩,⟨⟨Z691,(R (R Z4156 u38 38) u102 102),Z691,Z691⟩,⟨Z1452,Z5055,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6535,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3215,(R Z7441 u94 94),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3493,(R Z7617 u58 58),(R u4 Z146 4)⟩,⟨(R Z966 u84 84),(R (R Z4616 u38 38) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1912,(R (R Z5389 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u100 Z2690 100),Z7023,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u4 Z366 4),Z3716,(R Z7807 u58 58),(R u4 Z366 4)⟩,⟨(R Z1125 u88 88),Z4798,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2134,(R (R Z5623 u38 38) u102 102),Z2134,Z2134⟩,⟨Z2886,Z7156,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z525 15),Z3996,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1323,Z4945,Z1323,Z1323⟩,⟨Z2318,Z5853,Z2318,Z2318⟩,⟨(R (R Z3094 u44 44) u58 58),Z7288,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R Z722 u94 94),Z4260,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1509,Z5108,Z1509,Z1509⟩,⟨(R u49 Z2509 49),Z6631,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),(R Z7495 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3560,Z7671,(R u65 Z233 65)⟩,⟨(R u20 (R u4 Z986 4) 20),Z4694,(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨Z2004,Z5428,Z2004,Z2004⟩,⟨(R u113 Z2745 113),(R Z7054 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3762,(R Z7851 u58 58),(R u1 Z423 1)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4825,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2169,Z5683,Z2169,Z2169⟩,⟨(R u49 Z2932 49),Z7184,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u4 Z576 4),Z4052,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1369,Z4985,Z1369,Z1369⟩,⟨Z2351,Z6153,Z2351,Z2351⟩,⟨(R u108 Z3116 108),(R (R Z7319 u58 58) u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4334 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R Z5160 u38 38) u102 102),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2534 113),Z6898,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R (R Z7513 u88 88) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3291 127),(R (R Z7519 u88 88) u94 94),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),Z4364,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5166,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2539 113),(R Z6903 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z247,Z3577,(R Z7686 u58 58),Z247⟩,⟨(R u20 Z992 20),Z4710,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2016,Z5450,Z2016,Z2016⟩,⟨(R Z2777 u38 38),(R Z7068 u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3774,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1185,Z4836,Z1185,Z1185⟩,⟨(R u108 Z2175 108),Z5707,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2952 113),(R Z7191 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u108 Z601 108),Z4072,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1382,(R (R Z4993 u38 38) u102 102),Z1382,Z1382⟩,⟨Z2360,Z6195,Z2360,Z2360⟩,⟨(R u63 Z3127 63),(R Z7350 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨Z35,Z3326,(R Z7542 u88 88),Z35⟩,⟨(R u49 (R u1 Z821 1) 49),Z4448,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1787 u36 36),(R (R Z5318 u38 38) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2576 113),Z6943,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z290,Z3641,(R Z7719 u94 94),Z290⟩,⟨Z1076,Z4745,Z1076,Z1076⟩,⟨(R (R Z2056 u36 36) u38 38),Z5507,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2806,Z7105,Z2806,Z2806⟩⟩,⟨⟨Z482,Z3858,Z482,Z482⟩,⟨Z1267,Z4879,Z1267,Z1267⟩,⟨(R u108 Z2219 108),(R (R Z5804 u38 38) u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3007,(R Z7216 u94 94),Z3007,Z3007⟩⟩,⟨⟨(R u79 Z658 79),Z4120,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u20 Z1414 20),Z5038,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2395 u102 102),(R (R Z6399 u58 58) u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3192,(R Z7399 u88 88),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3437,(R (R Z7565 u58 58) u88 88),(R u65 Z71 65)⟩,⟨(R Z912 u84 84),Z4504,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5350,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u113 Z2636 113),Z6975,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3691,(R Z7765 u58 58),(R u79 Z335 79)⟩,⟨Z1092,Z4784,Z1092,Z1092⟩,⟨Z2108,Z5577,Z2108,Z2108⟩,⟨Z2870,Z7139,Z2870,Z2870⟩⟩,⟨⟨Z504,Z3883,Z504,Z504⟩,⟨Z1296,Z4907,Z1296,Z1296⟩,⟨(R u108 Z2280 108),Z5824,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3049 127),Z7255,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z702,Z4174,Z702,Z702⟩,⟨Z1490,Z5081,Z1490,Z1490⟩,⟨(R Z2475 u44 44),(R Z6567 u58 58),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R Z3226 u94 94),Z7470,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨Z194,Z3517,(R Z7632 u58 58),Z194⟩,⟨(R u20 Z974 20),Z4640,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1922 u102 102),Z5400,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2706 49),Z7034,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z394,Z3733,(R Z7822 u58 58),Z394⟩,⟨Z1130,Z4806,Z1130,Z1130⟩,⟨Z2145,Z5648,Z2145,Z2145⟩,⟨Z2899,Z7167,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4016 u38 38) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1334,(R (R Z4957 u38 38) u102 102),Z1334,Z1334⟩,⟨Z2329,Z5869,Z2329,Z2329⟩,⟨Z3101,(R Z7293 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4278 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1520,(R (R Z5118 u38 38) u102 102),Z1520,Z1520⟩,⟨(R u49 Z2518 49),(R Z6651 u58 58),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3248 127),(R (R Z7501 u88 88) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3295 127),(R Z7523 u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),Z4376,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5176,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2545 49),Z6913,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z268,Z3593,(R (R Z7696 u58 58) u94 94),Z268⟩,⟨Z1048,Z4720,Z1048,Z1048⟩,⟨Z2025,(R (R Z5478 u38 38) u102 102),Z2025,Z2025⟩,⟨Z2783,(R Z7081 u58 58),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z450 65),Z3813,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1192,Z4843,Z1192,Z1192⟩,⟨Z2179,(R (R Z5792 u38 38) u102 102),Z2179,Z2179⟩,⟨(R u113 Z2958 113),(R Z7202 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4088 u38 38) u102 102),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1390 u95 95),Z5001,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2370 u38 38),Z6223,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3152 127),(R Z7361 u58 58),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3372,(R Z7546 u88 88),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4458,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1797 100),Z5324,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2597 49),(R (R Z6948 u88 88) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3647,(R (R Z7729 u58 58) u94 94),(R Z297 u102 102)⟩,⟨Z1080,Z4750,Z1080,Z1080⟩,⟨Z2064,(R (R Z5552 u38 38) u102 102),Z2064,Z2064⟩,⟨(R u127 Z2834 127),(R Z7117 u58 58),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z486,Z3863,Z486,Z486⟩,⟨Z1274,Z4891,Z1274,Z1274⟩,⟨Z2241,(R (R Z5808 u38 38) u102 102),Z2241,Z2241⟩,⟨Z3011,Z7231,Z3011,Z3011⟩⟩,⟨⟨Z671,Z4134,Z671,Z671⟩,⟨(R u96 Z1426 96),Z5047,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2399 u102 102),Z6455,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R Z3200 u58 58),(R Z7404 u88 88),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3458,(R (R Z7587 u58 58) u94 94),(R u1 Z104 1)⟩,⟨Z917,(R (R Z4592 u38 38) u102 102),Z917,Z917⟩,⟨(R u100 (R Z1867 u68 68) 100),(R (R Z5382 u38 38) u102 102),(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨(R Z2668 u36 36),(R Z6985 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u79 Z344 79),Z3701,(R Z7781 u58 58),(R u79 Z344 79)⟩,⟨Z1096,(R (R Z4790 u38 38) u102 102),Z1096,Z1096⟩,⟨Z2116,Z5594,Z2116,Z2116⟩,⟨Z2878,Z7146,Z2878,Z2878⟩⟩,⟨⟨Z508,(R (R Z3938 u38 38) u102 102),Z508,Z508⟩,⟨Z1305,Z4917,Z1305,Z1305⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5833,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3057 127),Z7272,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z710,Z4182,Z710,Z710⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5093 u38 38) u102 102),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2479 u44 44),Z6587,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3232 63),(R Z7485 u58 58),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3539,(R (R Z7642 u58 58) u94 94),(R u1 Z201 1)⟩,⟨(R u20 (R u4 Z978 4) 20),Z4660,(R u20 (R u4 Z978 4) 20),(R u20 (R u4 Z978 4) 20)⟩,⟨Z1980,Z5412,Z1980,Z1980⟩,⟨(R u113 Z2731 113),(R Z7039 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3745,(R Z7831 u58 58),(R (R Z404 u68 68) u88 88)⟩,⟨Z1154,Z4812,Z1154,Z1154⟩,⟨(R (R Z2162 u44 44) u58 58),(R (R Z5672 u38 38) u102 102),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R Z2909 u88 88),(R Z7172 u58 58),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z555 79),Z4034,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1339 u94 94),Z4964,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2342,(R Z6047 u88 88),Z2342,Z2342⟩,⟨(R u108 Z3109 108),(R (R Z7309 u88 88) u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z737 15),Z4298,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5129 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6669 u58 58),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),(R Z7505 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R u96 Z3299 96) 127),(R Z7528 u88 88),(R u65 Z25 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4406,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1736 u36 36),Z5187,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2568 113),Z6917,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3604,(R Z7708 u94 94),(R Z272 u38 38)⟩,⟨Z1057,Z4732,Z1057,Z1057⟩,⟨Z2030,Z5491,Z2030,Z2030⟩,⟨Z2794,(R Z7085 u88 88),Z2794,Z2794⟩⟩,⟨⟨Z460,Z3826,Z460,Z460⟩,⟨(R u20 Z1201 20),(R (R Z4868 u38 38) u102 102),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2187,(R (R Z5796 u38 38) u102 102),Z2187,Z2187⟩,⟨Z2997,(R Z7206 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z622 15),Z4102,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u20 Z1396 20),(R (R Z5024 u38 38) u102 102),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2378,(R Z6353 u88 88),Z2378,Z2378⟩,⟨(R u127 Z3163 127),(R Z7382 u58 58),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3395,(R (R Z7551 u58 58) u88 88),(R u1 Z43 1)⟩,⟨Z864,Z4468,Z864,Z864⟩,⟨Z1808,Z5333,Z1808,Z1808⟩,⟨(R u113 Z2621 113),(R Z6952 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3665,Z7733,(R u15 Z308 15)⟩,⟨Z1084,Z4755,Z1084,Z1084⟩,⟨(R Z2080 u102 102),(R (R Z5557 u38 38) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2846 127),(R Z7121 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z495,Z3873,Z495,Z495⟩,⟨Z1283,Z4895,Z1283,Z1283⟩,⟨(R u108 Z2272 108),(R (R Z5812 u38 38) u102 102),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3015,(R Z7239 u94 94),Z3015,Z3015⟩⟩,⟨⟨Z688,Z4142,Z688,Z688⟩,⟨(R u96 Z1439 96),Z5052,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6495 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3209,(R (R Z7410 u58 58) u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3467,(R Z7611 u58 58),(R u65 Z129 65)⟩,⟨Z962,(R (R Z4606 u38 38) u102 102),Z962,Z962⟩,⟨(R Z1894 u38 38),(R (R Z5386 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2684,Z7018,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z354 4),Z3710,(R Z7796 u58 58),(R u4 Z354 4)⟩,⟨Z1121,Z4795,Z1121,Z1121⟩,⟨Z2130,(R (R Z5619 u38 38) u102 102),Z2130,Z2130⟩,⟨Z2883,Z7152,Z2883,Z2883⟩⟩,⟨⟨Z512,Z3986,Z512,Z512⟩,⟨Z1317,Z4937,Z1317,Z1317⟩,⟨Z2300,Z5847,Z2300,Z2300⟩,⟨Z3068,(R Z7277 u58 58),Z3068,Z3068⟩⟩,⟨⟨Z719,Z4254,Z719,Z719⟩,⟨Z1506,Z5101,Z1506,Z1506⟩,⟨Z2494,Z6603,Z2494,Z2494⟩,⟨(R u63 Z3237 63),(R (R Z7490 u88 88) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3551,Z7667,(R u65 Z226 65)⟩,⟨(R u20 Z983 20),Z4684,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1990,(R (R Z5422 u38 38) u102 102),Z1990,Z1990⟩,⟨(R u113 Z2739 113),Z7050,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3759,(R Z7842 u58 58),(R u1 Z414 1)⟩,⟨Z1171,Z4820,Z1171,Z1171⟩,⟨(R u108 Z2166 108),(R (R Z5677 u38 38) u102 102),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u49 Z2927 49),(R Z7177 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z565,Z4044,Z565,Z565⟩,⟨Z1363,Z4976,Z1363,Z1363⟩,⟨Z2347,Z6131,Z2347,Z2347⟩,⟨(R u108 Z3113 108),(R Z7314 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z743 79),Z4316,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R (R Z5157 u38 38) u102 102),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2531 113),(R Z6711 u58 58),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7510 u88 88),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3320,(R Z7535 u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z791 79),Z4424,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1763 u102 102),Z5191,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2572 113),Z6930,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z281,Z3633,(R Z7714 u94 94),Z281⟩,⟨Z1071,Z4737,Z1071,Z1071⟩,⟨Z2050,Z5503,Z2050,Z2050⟩,⟨(R Z2802 u102 102),(R Z7092 u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨Z1259,(R (R Z4872 u38 38) u102 102),Z1259,Z1259⟩,⟨(R Z2212 u44 44),(R (R Z5800 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3003,(R Z7211 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z647 79),Z4110,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1404,(R (R Z5028 u38 38) u102 102),Z1404,Z1404⟩,⟨Z2386,(R Z6375 u88 88),Z2386,Z2386⟩,⟨Z3175,(R Z7394 u58 58),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3417,(R Z7561 u88 88),(R u65 Z67 65)⟩,⟨Z907,Z4492,Z907,Z907⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5343 u38 38) u102 102),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2632 113),(R Z6957 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3684,Z7751,(R u15 Z320 15)⟩,⟨Z1088,Z4764,Z1088,Z1088⟩,⟨Z2096,Z5568,Z2096,Z2096⟩,⟨(R u127 Z2852 127),(R Z7126 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z499,Z3879,Z499,Z499⟩,⟨Z1288,Z4901,Z1288,Z1288⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z5816 u38 38) u102 102),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3024 63),(R Z7245 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z693,Z4160,Z693,Z693⟩,⟨Z1456,Z5056,Z1456,Z1456⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6543,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3217,(R Z7442 u94 94),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z147 4) 20),Z3495,(R Z7622 u58 58),(R u20 (R u4 Z147 4) 20)⟩,⟨(R Z967 u84 84),(R (R Z4620 u38 38) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1913,Z5390,Z1913,Z1913⟩,⟨(R Z2695 u84 84),(R Z7026 u58 58),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z369,Z3718,(R Z7814 u58 58),Z369⟩,⟨(R (R Z1126 u88 88) u94 94),Z4799,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2135,(R (R Z5624 u38 38) u102 102),Z2135,Z2135⟩,⟨Z2888,(R Z7157 u58 58),Z2888,Z2888⟩⟩,⟨⟨(R u15 Z530 15),Z4000,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1324,Z4948,Z1324,Z1324⟩,⟨Z2319,Z5855,Z2319,Z2319⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z7289 u58 58),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R Z723 u94 94),Z4262,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1510,Z5109,Z1510,Z1510⟩,⟨(R u49 Z2510 49),Z6639,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3242 63),(R Z7497 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3561,(R Z7672 u58 58),(R u65 Z237 65)⟩,⟨(R u20 (R u4 Z987 4) 20),Z4696,(R u20 (R u4 Z987 4) 20),(R u20 (R u4 Z987 4) 20)⟩,⟨Z2006,(R (R Z5434 u38 38) u102 102),Z2006,Z2006⟩,⟨Z2753,(R Z7057 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z426 1),Z3763,(R Z7852 u58 58),(R u1 Z426 1)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4826,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2170,Z5701,Z2170,Z2170⟩,⟨(R u113 Z2940 113),Z7185,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u4 Z579 4),Z4058,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1370,Z4987,Z1370,Z1370⟩,⟨Z2352,Z6155,Z2352,Z2352⟩,⟨(R u108 Z3117 108),(R Z7321 u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4336 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1659,(R (R Z5161 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2535 113),Z6899,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),(R (R Z7514 u88 88) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37240 ok37240)
