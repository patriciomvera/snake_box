import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s37561 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212048072720) (lf 134152364376076) (lf 57349)) (node (lf 126456052433063) (lf 1134992876326518812) (lf 972878681830260792) (lf 126456052433063)) (node (lf 12396716465226540220432) (lf 102262635135034) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16577880247) (lf 122606687453222) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624369291) (lf 1135020368882270286) (lf 828743699055067156) (lf 13624369291)) (node (lf 134702322573461) (lf 927853678659469352) (lf 134154914824260) (lf 134702322573461)) (node (lf 138003542139091) (lf 113263120416846) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023663) (lf 7248535612) (lf 2023663) (lf 2023663))) (node (node (lf 10537312403) (lf 819734305072136208) (lf 91264028999718) (lf 10537312403)) (node (lf 532543) (lf 900819993112264756) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 981902372551442516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424553) (lf 118760074477656) (lf 3424553) (lf 3424553))) (node (node (lf 85837127663781805736280084) (lf 7084360458003596869660) (lf 8117396152626348228658) (lf 85837127663781805736280084)) (node (lf 99739700883462732043010058) (lf 1135006070466347060) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429788193594314408012) (lf 105015306240012) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3424597) (lf 828737105475076104) (lf 3424597) (lf 3424597)))) (node (node (node (lf 873778601320824964) (lf 15033983016) (lf 118753161871372) (lf 873778601320824964)) (node (lf 1433647) (lf 95663149137960) (lf 1044943972181000252) (lf 1433647)) (node (lf 51133264076883) (lf 1135017070146060352) (lf 51133264076883) (lf 51133264076883)) (node (lf 8389615707) (lf 127556167467050) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301985295) (lf 15033983096) (lf 8117396136133673811988) (lf 5301985295)) (node (lf 135802102669479) (lf 123159664312360) (lf 972888576092667978) (lf 135802102669479)) (node (lf 51133398294557) (lf 1135026966287581274) (lf 51133398294557) (lf 51133398294557)) (node (lf 17248952545) (lf 127558314950724) (lf 17248952545) (lf 17248952545))) (node (node (lf 12282159251) (lf 109960827142160) (lf 7969903258232626429990) (lf 12282159251)) (node (lf 12953526433) (lf 8043645206227906461748) (lf 12953526433) (lf 12953526433)) (node (lf 1908965) (lf 8855419057754612645974) (lf 1908965) (lf 1908965)) (node (lf 3162419) (lf 134155988697183) (lf 3162419) (lf 3162419))) (node (node (lf 221207) (lf 1008906382558543900) (lf 8560199075189475590194) (lf 221207)) (node (lf 8634058123378647646346) (lf 109963377279030) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911023) (lf 127556167467020) (lf 16040911023) (lf 16040911023)) (node (lf 3162467) (lf 74774039003144) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2617434119) (lf 981891933633462330) (lf 108858899480588) (lf 2617434119)) (node (lf 131954281660560) (lf 109963377033256) (lf 1044953867785797692) (lf 131954281660560)) (node (lf 103366625961301253300994070) (lf 981890277923520576) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68726792364093) (lf 1044957721042681906) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10035389081661512728588) (lf 864770297587630096) (lf 7969903248337021779988) (lf 10035389081661512728588)) (node (lf 35737953542185) (lf 1008906383766503470) (lf 115455969345616) (lf 35737953542185)) (node (lf 123709890863261) (lf 123158993207372) (lf 123709890863261) (lf 123709890863261)) (node (lf 3260681) (lf 111057050402890) (lf 3260681) (lf 3260681))) (node (node (lf 14564139157) (lf 123154966675472) (lf 134152364376106) (lf 14564139157)) (node (lf 97926681115943859833552900) (lf 7896125296833490157620) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 12818571306) (lf 16577781927) (lf 16577781927)) (node (lf 3277117) (lf 6789068426640514777096) (lf 3277117) (lf 3277117))) (node (node (lf 1564823) (lf 8043645193033766928412) (lf 101159633649720) (lf 1564823)) (node (lf 51132727140365) (lf 1135007169977679926) (lf 51132727140365) (lf 51132727140365)) (node (lf 140753663541480) (lf 105013293121556) (lf 140753663541480) (lf 140753663541480)) (node (lf 3457393) (lf 1099005861554880520) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740061023700435124228) (lf 13423370360) (lf 115455969345548) (lf 9740061023700435124228)) (node (lf 1089971177462849682) (lf 105558753935400) (lf 990902974870536260) (lf 1089971177462849682)) (node (lf 1777753) (lf 1080969471739166784) (lf 1777753) (lf 1777753)) (node (lf 1056863) (lf 105015709368376) (lf 1056863) (lf 1056863))) (node (node (lf 14161191059) (lf 7084360451406527102992) (lf 134150351585300) (lf 14161191059)) (node (lf 1126004372998078618) (lf 1008918478394589230) (lf 134154512334930) (lf 1126004372998078618)) (node (lf 1827023) (lf 1135019264605880396) (lf 1827023) (lf 1827023)) (node (lf 3293461) (lf 127558314950736) (lf 3293461) (lf 3293461))) (node (node (lf 10537361547) (lf 109961632088092) (lf 16375119914) (lf 10537361547)) (node (lf 8486466154191170060422) (lf 98964100251700) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957033582792) (lf 122604673859592) (lf 131957033582792) (lf 131957033582792)) (node (lf 3162439) (lf 74771354435592) (lf 3162439) (lf 3162439))) (node (node (lf 15101075617) (lf 7896125283639350624284) (lf 134152767176760) (lf 15101075617)) (node (lf 100949364644899552838074382) (lf 109963645714490) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224480056519836713138) (lf 105014500868134) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3416479) (lf 990883183660941324) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155655) (lf 878301993364799516) (lf 101160438923276) (lf 155655)) (node (lf 31338833174537) (lf 1008926173768138780) (lf 1099005864776106040) (lf 31338833174537)) (node (lf 63228026216531) (lf 123157785542714) (lf 63228026216531) (lf 63228026216531)) (node (lf 1112522164304265398) (lf 122607492284458) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 42332338626565) (lf 8053751843) (lf 1044916484390076436) (lf 42332338626565)) (node (lf 16443154581) (lf 1080976068271767592) (lf 127550597431364) (lf 16443154581)) (node (lf 138003542139035) (lf 15034024020) (lf 138003542139035) (lf 138003542139035)) (node (lf 1958079) (lf 122608834625604) (lf 1958079) (lf 1958079))) (node (node (lf 12147990677) (lf 900825488254566416) (lf 1044926379994873894) (lf 12147990677)) (node (lf 1581247) (lf 7084387492795500675124) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 1135024762163740756) (lf 1876163) (lf 1876163)) (node (lf 3162411) (lf 134154915668056) (lf 3162411) (lf 3162411))) (node (node (lf 121506572230805) (lf 810733700471226396) (lf 945853783786160178) (lf 121506572230805)) (node (lf 129206509478091) (lf 8855274924974350483510) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211051) (lf 12818284556) (lf 7584211051) (lf 7584211051)) (node (lf 3424599) (lf 945830694041911304) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630585349) (lf 1135014320159031342) (lf 16375054348) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 1135002771930857512) (lf 111057922768956) (lf 11142328850567594819598)) (node (lf 51132995624981) (lf 1008918479602548800) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 16375341098) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892722831) (lf 6641530507245635469328) (lf 81368424349716) (lf 13892722831)) (node (lf 7010591510958326464662) (lf 119854821228584) (lf 945866979670638666) (lf 7010591510958326464662)) (node (lf 68725718556749) (lf 131954818089072) (lf 68725718556749) (lf 68725718556749)) (node (lf 3162371) (lf 16376127556) (lf 3162371) (lf 3162371))) (node (node (lf 14429905047) (lf 1080973871396290576) (lf 134151559315494) (lf 14429905047)) (node (lf 1597507) (lf 9298023803242437673012) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 123159664590934) (lf 7047274567) (lf 7047274567)) (node (lf 3375413) (lf 666607512983797768) (lf 3375413) (lf 3375413))) (node (node (lf 516111) (lf 900822190524940316) (lf 97863783284786) (lf 516111)) (node (lf 59928820162635) (lf 1135017069474971702) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129856946281) (lf 16376127500) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424615) (lf 1044909887320621064) (lf 3424615) (lf 3424615)))) (node (node (node (lf 11208302727) (lf 918841539252813888) (lf 972888576092618764) (lf 11208302727)) (node (lf 92487031319406406334308386) (lf 100063611633704) (lf 120953527566396) (lf 92487031319406406334308386)) (node (lf 119311441748167) (lf 1135012667535818816) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020088513050138345532) (lf 134155385323570) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 87970662170760) (lf 123154966315024) (lf 990873288056635412) (lf 87970662170760)) (node (lf 106115288719541) (lf 900825490267832366) (lf 134154914824272) (lf 106115288719541)) (node (lf 1008927827197264028) (lf 1008923977966075980) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3244301) (lf 111057922941002) (lf 3244301) (lf 3244301))) (node (node (lf 14564139145) (lf 1008923973939544080) (lf 972878680487821354) (lf 14564139145)) (node (lf 12027664488512300269574) (lf 9298077846437966217268) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642343) (lf 122608834625599) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408193) (lf 8559955857719852957704) (lf 3408193) (lf 3408193))) (node (node (lf 8191210140627507527822) (lf 9298023790048298139676) (lf 972878680487854136) (lf 8191210140627507527822)) (node (lf 59928551661581) (lf 123157517107254) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255332435) (lf 81370236452884) (lf 8255332435) (lf 8255332435)) (node (lf 3252619) (lf 81367887151116) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110510650499207) (lf 112163272949836) (lf 118754504278028) (lf 110510650499207)) (node (lf 33538930286643) (lf 1080969471201902632) (lf 115454224498756) (lf 33538930286643)) (node (lf 123709622509769) (lf 112163608494156) (lf 123709622509769) (lf 123709622509769)) (node (lf 974959) (lf 12818350140) (lf 974959) (lf 974959))) (node (node (lf 14161240211) (lf 810727103401459728) (lf 7453286337776762372134) (lf 14161240211)) (node (lf 68723839311931) (lf 123156979941422) (lf 1099005866923589720) (lf 68723839311931)) (node (lf 1153045214564942040) (lf 113257751412814) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391773) (lf 16375341136) (lf 3391773) (lf 3391773))) (node (node (lf 14698111123) (lf 1080949679992406044) (lf 118753162035242) (lf 14698111123)) (node (lf 128106595147913) (lf 8855401024664405458996) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742763) (lf 1044940126038065160) (lf 7315742763) (lf 7315742763)) (node (lf 3195211) (lf 74774038790152) (lf 3195211) (lf 3195211))) (node (node (lf 1482885) (lf 9298077833243826683932) (lf 945857082321141816) (lf 1482885)) (node (lf 131405532684431) (lf 109963646009402) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135041812513980596) (lf 860288695038050342) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3359103) (lf 101158828195852) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 927848736091652124) (lf 1044936275599491084) (lf 1138821)) (node (lf 1333096278779019272) (lf 1135030261869674524) (lf 5369266236) (lf 1333096278779019272)) (node (lf 102158438020455122562727954) (lf 918844288031883328) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259417144) (lf 12818350122) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9887797112474236461066) (lf 981902379597906006) (lf 7453286327881157722132) (lf 9887797112474236461066)) (node (lf 65424767508519) (lf 123159127375912) (lf 972886377069412422) (lf 65424767508519)) (node (lf 9224371956933029675210) (lf 981902379933450326) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067569) (lf 14965932100) (lf 8658067569) (lf 8658067569))) (node (node (lf 5838659603) (lf 7896071233846752313360) (lf 91264834371622) (lf 5838659603)) (node (lf 1581121) (lf 1008908583192444980) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1135026961187029076) (lf 1990891) (lf 1990891)) (node (lf 3309867) (lf 122610311331932) (lf 3309867) (lf 3309867))) (node (node (lf 990879889489084564) (lf 8855247889082935050268) (lf 134152364523570) (lf 990879889489084564)) (node (lf 129206375243915) (lf 7600923349557583544374) (lf 129206375243915) (lf 129206375243915)) (node (lf 7449731119) (lf 122608834625548) (lf 7449731119) (lf 7449731119)) (node (lf 3391835) (lf 74774038937608) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000343173) (lf 107214464286772) (lf 115454224400396) (lf 10000343173)) (node (lf 1581231) (lf 918833285130780712) (lf 120952453726268) (lf 1581231)) (node (lf 48933972254741) (lf 927847081992372288) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980598971) (lf 122607492366386) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706439) (lf 702640712344371216) (lf 972858889278554132) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 131949449314344) (lf 1098997069890912330) (lf 9076653868811560468630)) (node (lf 12839352759550854397980) (lf 7896134317226884448332) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3227907) (lf 122608834707526) (lf 3227907) (lf 3227907))) (node (node (lf 12416376969) (lf 7896125277042280857616) (lf 1098997067474993190) (lf 12416376969)) (node (lf 680003) (lf 963880283500363828) (lf 680003) (lf 680003)) (node (lf 108203214782563847118569510) (lf 1135024762164019286) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3473719) (lf 74771354189832) (lf 3473719) (lf 3473719))) (node (node (lf 1319055) (lf 8855274910680699322396) (lf 1098993769745367090) (lf 1319055)) (node (lf 42336231399437) (lf 8855355989767643299894) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722695761) (lf 1004393986301149204) (lf 62129722695761) (lf 62129722695761)) (node (lf 3178861) (lf 1098993766926794760) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11208417415) (lf 123158390112320) (lf 134153975185420) (lf 11208417415)) (node (lf 100617462112403) (lf 102260219002920) (lf 16375447612) (lf 100617462112403)) (node (lf 119311441649815) (lf 9298122889031309770816) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606975708) (lf 122607895085112) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5570207763) (lf 6641611572038928285712) (lf 8560235087493820203028) (lf 5570207763)) (node (lf 105565532897460) (lf 8855301942174068244526) (lf 127550597431376) (lf 105565532897460)) (node (lf 1135030266232406172) (lf 1008926176989364300) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3375377) (lf 122609640030288) (lf 3375377) (lf 3375377))) (node (node (lf 972878684649324680) (lf 1080987065535823888) (lf 111055640952874) (lf 972878684649324680)) (node (lf 127007486189767) (lf 1008919578308886580) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282160193960349040680) (lf 1004384089891045384) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522881) (lf 6789149491433807593480) (lf 3522881) (lf 3522881))) (node (node (lf 1319069) (lf 963880281889751068) (lf 134152767111224) (lf 1319069)) (node (lf 1679562) (lf 7600923351756606799930) (lf 1679562) (lf 1679562)) (node (lf 16846332147) (lf 1004421474092253204) (lf 16846332147) (lf 16846332147)) (node (lf 3449251) (lf 972858889278226444) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13490004101) (lf 1080976073842098252) (lf 134155183292428) (lf 13490004101)) (node (lf 1387141674337476658) (lf 113263120072744) (lf 7248412740) (lf 1387141674337476658)) (node (lf 123159866687688) (lf 1080976074177642572) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105591) (lf 12818448444) (lf 2105591) (lf 2105591))) (node (node (lf 46731190509587) (lf 8855247882485865283600) (lf 801732000385220646) (lf 46731190509587)) (node (lf 35738221977629) (lf 1008926174976098350) (lf 134155183423580) (lf 35738221977629)) (node (lf 1153045214564909216) (lf 963883578008715342) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3359007) (lf 1044950569250971730) (lf 3359007) (lf 3359007))) (node (node (lf 8043618171440365453450) (lf 6862972507520915324956) (lf 134154512121898) (lf 8043618171440365453450)) (node (lf 127556839325832) (lf 8855419039062914973748) (lf 127556839325832) (lf 127556839325832)) (node (lf 137454927306954) (lf 134149546172424) (lf 137454927306954) (lf 137454927306954)) (node (lf 3408207) (lf 7748434226463977652232) (lf 3408207) (lf 3408207))) (node (node (lf 30239724216359) (lf 1008919576698273820) (lf 101162318168120) (lf 30239724216359)) (node (lf 1071978770998018190) (lf 8855355991966666555450) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 138554908639412) (lf 122606687125542) (lf 138554908639412) (lf 138554908639412)) (node (lf 3473791) (lf 16374906892) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204359) (lf 1135014318951071772) (lf 108856349261836) (lf 1204359)) (node (lf 1333122668064743432) (lf 864786790262095912) (lf 127550328700988) (lf 1333122668064743432)) (node (lf 981902380672499858) (lf 981894682815184960) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070709319761976) (lf 14965932074) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 1140973575) (lf 123159933640794) (lf 828743699860488212) (lf 1140973575)) (node (lf 101717107957927) (lf 131948912214056) (lf 8560262136579375169606) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 1135024767264325718) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969217) (lf 122610042732612) (lf 8657969217) (lf 8657969217))) (node (node (lf 1237139) (lf 864770301345923088) (lf 134151559217190) (lf 1237139)) (node (lf 11806492703664705601592) (lf 7527136372163099492404) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315726437) (lf 131949449314388) (lf 7315726437) (lf 7315726437)) (node (lf 3440943) (lf 127556167499880) (lf 3440943) (lf 3440943))) (node (node (lf 270363) (lf 7084369465202851627036) (lf 8560181060790966075442) (lf 270363)) (node (lf 129207314768011) (lf 8855301946572114755638) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194287) (lf 122609640030220) (lf 16175194287) (lf 16175194287)) (node (lf 3539291) (lf 945830694041976840) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1006706695) (lf 1135014320695902262) (lf 7248314380) (lf 1006706695)) (node (lf 1581201) (lf 98964099989544) (lf 972892974139195452) (lf 1581201)) (node (lf 1761367) (lf 8855365002464456196160) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 1004418177570586674) (lf 16846250171) (lf 16846250171))) (node (node (lf 44531361898509) (lf 783705503087001616) (lf 909808493555908628) (lf 44531361898509)) (node (lf 66524279136309) (lf 1008905284254859310) (lf 1099005865984065610) (lf 66524279136309)) (node (lf 139103053766861) (lf 927853681478058060) (lf 139103053766861) (lf 139103053766861)) (node (lf 3326211) (lf 1044957722384859206) (lf 3326211) (lf 3326211))) (node (node (lf 12416458901) (lf 927820693713305616) (lf 1099005863568146470) (lf 12416458901)) (node (lf 11953940565911115702338) (lf 109963243356212) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15638257831) (lf 1135039062526099568) (lf 15638257831) (lf 15638257831)) (node (lf 3440955) (lf 1044909887320064008) (lf 3440955) (lf 3440955))) (node (node (lf 1269903) (lf 7527136358968959959068) (lf 8560280139982768406578) (lf 1269903)) (node (lf 51132727140421) (lf 927841586850152502) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577380161132323209296) (lf 1004400583371014164) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3285391) (lf 8560280116893024223240) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 13423370324) (lf 127550328799244) (lf 1122313)) (node (lf 133602810945683) (lf 1135009369000722472) (lf 134153706717252) (lf 133602810945683)) (node (lf 8191327264458147414166) (lf 9298140903429819285568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140754468896988) (lf 1004418177973239864) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 5570453523) (lf 8855220860888101011472) (lf 972858890620960788) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 123158725509166) (lf 1098997070427783250) (lf 94905178124558541550600218)) (node (lf 778319) (lf 123158993502284) (lf 778319) (lf 778319)) (node (lf 3522833) (lf 120959097602128) (lf 3522833) (lf 3522833))) (node (node (lf 3959660571) (lf 810733698323644444) (lf 16375054378) (lf 3959660571)) (node (lf 127008023109831) (lf 963869282075836468) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110461640) (lf 1004400582565707784) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227973) (lf 747672312182259720) (lf 3227973) (lf 3227973))) (node (node (lf 1319057) (lf 109961632743452) (lf 972878680487919672) (lf 1319057)) (node (lf 1695823) (lf 8855301948771138011194) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 81371108990996) (lf 16577880243) (lf 16577880243)) (node (lf 3187075) (lf 828753594659684364) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2885787659) (lf 113262784577614) (lf 6567788569145960087572) (lf 2885787659)) (node (lf 101716973740181) (lf 15034023976) (lf 134154512121924) (lf 101716973740181)) (node (lf 104575551798932480008470554) (lf 963883583377424462) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056439) (lf 120952655151164) (lf 2056439) (lf 2056439))) (node (node (lf 10182981059645553156114) (lf 7084369458605781860368) (lf 8117396146029278461990) (lf 10182981059645553156114)) (node (lf 11658900736126696767540) (lf 1080959576134516782) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 827427) (lf 9298140911126400680014) (lf 827427) (lf 827427)) (node (lf 3211559) (lf 134154512121919) (lf 3211559) (lf 3211559))) (node (node (lf 51131384569877) (lf 8855220867485170778140) (lf 134155988697130) (lf 51131384569877)) (node (lf 1663051) (lf 123157382889524) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 105014500835340) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342673) (lf 828737102790721544) (lf 3342673) (lf 3342673))) (node (node (lf 127005875364007) (lf 981870486714220572) (lf 8560235107285029503032) (lf 127005875364007)) (node (lf 62127843434513) (lf 1008919578711539770) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147479) (lf 972868785353195558) (lf 8121147479) (lf 8121147479)) (node (lf 864770297587589136) (lf 97861903990796) (lf 864770297587589136) (lf 864770297587589136)))))) (node (node (node (node (node (lf 90117) (lf 963877532305375248) (lf 101159096745996) (lf 90117)) (node (lf 126455515504774) (lf 8043744272225569259548) (lf 1098997068682952760) (lf 126455515504774)) (node (lf 1728595) (lf 1135009369000935482) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 134153237741606) (lf 16577781975) (lf 16577781975))) (node (node (lf 111061010333835) (lf 117660831105108) (lf 81367887331348) (lf 111061010333835)) (node (lf 12416622741) (lf 112155823800360) (lf 1044956066809086020) (lf 12416622741)) (node (lf 121510733439131) (lf 1135020369217814606) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023647) (lf 14966161468) (lf 2023647) (lf 2023647))) (node (node (lf 12147925139) (lf 7084387473004291375120) (lf 91264834306086) (lf 12147925139)) (node (lf 516155) (lf 7527091336166825705524) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 123159664312404) (lf 1892581) (lf 1892581)) (node (lf 3457321) (lf 118754504335448) (lf 3457321) (lf 3457321))) (node (node (lf 85837127663781805736280076) (lf 900818891990007836) (lf 1098979476093993010) (lf 85837127663781805736280076)) (node (lf 99740291179273090748661770) (lf 7084387493895012302902) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788191944845590604) (lf 122607492284428) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3490133) (lf 1098979473275420680) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1089541) (lf 918841538044854318) (lf 120952453562380) (lf 1089541)) (node (lf 25841409253391) (lf 963865983540641832) (lf 972888576092618812) (lf 25841409253391)) (node (lf 48933972369477) (lf 7600977398250670227520) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389615675) (lf 127558314950698) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956875) (lf 138553499082876) (lf 8560117993903508357140) (lf 9731956875)) (node (lf 100617327796375) (lf 1080981565829988392) (lf 1044946171204337738) (lf 100617327796375)) (node (lf 68725718605901) (lf 131956429357168) (lf 68725718605901) (lf 68725718605901)) (node (lf 17248952513) (lf 12818677828) (lf 17248952513) (lf 17248952513))) (node (node (lf 14429642899) (lf 963880281084444688) (lf 909818391442309158) (lf 14429642899)) (node (lf 17248559289) (lf 1008911881727377460) (lf 17248559289) (lf 17248559289)) (node (lf 2007269) (lf 981902374564741206) (lf 2007269) (lf 2007269)) (node (lf 3227955) (lf 134155989672040) (lf 3227955) (lf 3227955))) (node (node (lf 221199) (lf 819740902141902876) (lf 945853783786258482) (lf 221199)) (node (lf 8634058124478159274122) (lf 123158725574710) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 127558314950668) (lf 16040714415) (lf 16040714415)) (node (lf 3228003) (lf 134149545951240) (lf 3228003) (lf 3228003)))) (node (node (node (lf 4765048839) (lf 123158390063162) (lf 134153706717196) (lf 4765048839)) (node (lf 1466419) (lf 918834384642424872) (lf 118754504278076) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 123158187900992) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025499227553884) (lf 105015306715186) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10035389081661512728584) (lf 109960826781712) (lf 909808495837659156) (lf 10035389081661512728584)) (node (lf 66524816023605) (lf 7084387489496965791790) (lf 134154512121936) (lf 66524816023605)) (node (lf 139103322218653) (lf 1080976068271833164) (lf 139103322218653) (lf 139103322218653)) (node (lf 3293449) (lf 1004418179181199434) (lf 3293449) (lf 3293449))) (node (node (lf 12416458889) (lf 1080943082922999824) (lf 101159096746026) (lf 12416458889)) (node (lf 1630279) (lf 1008918478797242420) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 105015306608690) (lf 15503777959) (lf 15503777959)) (node (lf 3326269) (lf 666607515668217864) (lf 3326269) (lf 3326269))) (node (node (lf 1826967) (lf 1008911880116764700) (lf 891813885987225656) (lf 1826967)) (node (lf 59928820162573) (lf 8043744286519220420662) (lf 59928820162573) (lf 59928820162573)) (node (lf 1990771) (lf 122605479165972) (lf 1990771) (lf 1990771)) (node (lf 3482023) (lf 134149546278920) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188972292462395396) (lf 138551888470140) (lf 134154512121868) (lf 1188972292462395396)) (node (lf 1089973376486105234) (lf 963875879145439272) (lf 1044946171204288580) (lf 1089973376486105234)) (node (lf 66526426882133) (lf 9298239982621621616704) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007735) (lf 122607895412792) (lf 1007735) (lf 1007735))) (node (node (lf 12013723795) (lf 900818891184701456) (lf 828753594659717158) (lf 12013723795)) (node (lf 137451705688218) (lf 927837186387722286) (lf 990910672525819992) (lf 137451705688218)) (node (lf 141302345474265) (lf 963883575726997582) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326229) (lf 7248535632) (lf 3326229) (lf 3326229))) (node (node (lf 12550643867) (lf 918820090991149084) (lf 108857020432426) (lf 12550643867)) (node (lf 8486466157489704943750) (lf 1135006070466052148) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957033566408) (lf 1004411577682149384) (lf 131957033566408) (lf 131957033566408)) (node (lf 3211591) (lf 909801896485928968) (lf 3211591) (lf 3211591))) (node (node (lf 319523) (lf 1008918477186629660) (lf 1098987173078155320) (lf 319523)) (node (lf 131405532717255) (lf 981894682412531770) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104664576181) (lf 122606686912550) (lf 139104664576181) (lf 139104664576181)) (node (lf 3441021) (lf 1044926379994693644) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 155659) (lf 878304192388087836) (lf 945857082320945164) (lf 155659)) (node (lf 57728185999399) (lf 9298140883638609985564) (lf 134152767504440) (lf 57728185999399)) (node (lf 50033618214931) (lf 1135030263882940474) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528440295481) (lf 105015708942378) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 42333143965709) (lf 138546787287075) (lf 81371108556820) (lf 42333143965709)) (node (lf 1098979476296319124) (lf 112158239719464) (lf 134155988697156) (lf 1098979476296319124)) (node (lf 138003407855819) (lf 131954818023508) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445859000902036996286) (lf 111057050353732) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12147925125) (lf 7527136352371890192400) (lf 91266713354278) (lf 12147925125)) (node (lf 1564859) (lf 900822192135553076) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 123159932780628) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 134154914881624) (lf 3195179) (lf 3195179))) (node (node (lf 121506840682645) (lf 7896017197248293535772) (lf 972875381953036338) (lf 121506840682645)) (node (lf 113813212455051) (lf 9297996782744185028662) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584211047) (lf 12818350092) (lf 7584211047) (lf 7584211047)) (node (lf 3490135) (lf 972852292208787464) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409392645) (lf 918833285130780707) (lf 108856349327372) (lf 1409392645)) (node (lf 11745419407) (lf 819754091852234792) (lf 134153975185468) (lf 11745419407)) (node (lf 46734814781461) (lf 8855355995265201438784) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599027) (lf 16376389674) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745222795) (lf 7084252365015470014480) (lf 891794094777925652) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 131956428636200) (lf 1098993771355979850) (lf 9076653869361651925158)) (node (lf 51132995575837) (lf 1135039060915486832) (lf 51132995575837) (lf 51132995575837)) (node (lf 3187075) (lf 16375341124) (lf 3187075) (lf 3187075))) (node (node (lf 10134659209) (lf 109960827437072) (lf 1098993768940060710) (lf 10134659209)) (node (lf 565315) (lf 918844287226576948) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1135030265761988694) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 747672307484426248) (lf 3424565) (lf 3424565))) (node (node (lf 86441664369572614215221262) (lf 7527109337371195686940) (lf 134152364621874) (lf 86441664369572614215221262)) (node (lf 44535388921869) (lf 918834385179476022) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856946257) (lf 16375341068) (lf 62129856946257) (lf 62129856946257)) (node (lf 3178857) (lf 74774039101448) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13355786375) (lf 105558753935395) (lf 990902974870536204) (lf 13355786375)) (node (lf 92487031301390908245950482) (lf 864793387331960872) (lf 134155183292476) (lf 92487031301390908245950482)) (node (lf 135804250415315) (lf 8043744292016778559552) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020102025498287898684) (lf 105015708975160) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1204243) (lf 1080943082922639376) (lf 1044916484390387732) (lf 1204243)) (node (lf 12416639157) (lf 864786791604420654) (lf 1044956066809086032) (lf 12416639157)) (node (lf 1135030266232520860) (lf 8855401037858544992332) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3260685) (lf 122609103372362) (lf 3260685) (lf 3260685))) (node (node (lf 828750302433935496) (lf 8855401004873196158992) (lf 1044936275599491114) (lf 828750302433935496)) (node (lf 12027736546106338197510) (lf 927840484922605620) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454243881) (lf 12818677855) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440961) (lf 666607518889443336) (lf 3440961) (lf 3440961))) (node (node (lf 2214830097) (lf 918844285615964188) (lf 990893079265771576) (lf 2214830097)) (node (lf 59929625468941) (lf 1135030263614505014) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255332403) (lf 122605479264276) (lf 8255332403) (lf 8255332403)) (node (lf 3375481) (lf 81368424022028) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13490004103) (lf 963882483530252364) (lf 134154914824204) (lf 13490004103)) (node (lf 31339638579221) (lf 105561169854504) (lf 118753162035268) (lf 31339638579221)) (node (lf 15101272279) (lf 963882483865796684) (lf 15101272279) (lf 15101272279)) (node (lf 974943) (lf 6375899196) (lf 974943) (lf 974943))) (node (node (lf 14161436819) (lf 7896017190651223769104) (lf 801731998506172454) (lf 14161436819)) (node (lf 33539064504349) (lf 95665565368366) (lf 134154914988120) (lf 33539064504349)) (node (lf 1013431976714764448) (lf 1135020364117213262) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440925) (lf 16376389712) (lf 3440925) (lf 3440925))) (node (node (lf 12550627467) (lf 85769960357916) (lf 127550328799274) (lf 12550627467)) (node (lf 128107668906121) (lf 963869284357554228) (lf 128107668906121) (lf 128107668906121)) (node (lf 7181262891) (lf 1044957718224109576) (lf 7181262891) (lf 7181262891)) (node (lf 3244363) (lf 134149545738248) (lf 3244363) (lf 3244363))) (node (node (lf 1876149) (lf 927827290783072284) (lf 972878680488017976) (lf 1876149)) (node (lf 1071978770998051014) (lf 1135017069743407162) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138554908754100) (lf 1004403883113906214) (lf 138554908754100) (lf 138554908754100)) (node (lf 3383707) (lf 4026875916) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 963877533110681628) (lf 101162317971468) (lf 1204357)) (node (lf 1333122668064743462) (lf 9298239962830412316700) (lf 115454224400444) (lf 1333122668064743462)) (node (lf 120410953375891) (lf 927851487286640704) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259286072) (lf 14965833770) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 9887797112474035109892) (lf 123159665205334) (lf 801722104780570644) (lf 9887797112474035109892)) (node (lf 93696104730989123407855654) (lf 113257751363624) (lf 1044943972181082182) (lf 93696104730989123407855654)) (node (lf 8191345281055680184474) (lf 123159665246294) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067521) (lf 115455096930372) (lf 8658067521) (lf 8658067521))) (node (node (lf 5838659591) (lf 8043645186436697161744) (lf 972868784883269670) (lf 5838659591)) (node (lf 35738222010401) (lf 837768494790950964) (lf 35738222010401) (lf 35738222010401)) (node (lf 1990851) (lf 131956428636244) (lf 1990851) (lf 1990851)) (node (lf 3326251) (lf 134155183292479) (lf 3326251) (lf 3326251))) (node (node (lf 120957017759898) (lf 810733702887145500) (lf 7453376416366379712562) (lf 120957017759898)) (node (lf 129207314800843) (lf 864791189650931766) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 12818448396) (lf 16175194347) (lf 16175194347)) (node (lf 3440987) (lf 134149545885704) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122437) (lf 918841538581725238) (lf 118753161936908) (lf 1122437)) (node (lf 1433745) (lf 98961684070440) (lf 127550328799292) (lf 1433745)) (node (lf 51132995510293) (lf 7896134310629814681664) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315739) (lf 105015306387506) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892968591) (lf 1008892088101863440) (lf 1044916484390223892) (lf 13892968591)) (node (lf 1515577) (lf 1135039055815114792) (lf 990902975944425546) (lf 1515577)) (node (lf 123709890977997) (lf 8043708269816829296716) (lf 123709890977997) (lf 123709890977997)) (node (lf 3285391) (lf 1004418178912763974) (lf 3285391) (lf 3285391))) (node (node (lf 14563860617) (lf 8043699229632225706000) (lf 8560280133385698639910) (lf 14563860617)) (node (lf 1630403) (lf 981894682009878580) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 123159933026394) (lf 16040927463) (lf 16040927463)) (node (lf 3506487) (lf 909801896485683208) (lf 3506487) (lf 3506487))) (node (node (lf 1564833) (lf 837755300651417628) (lf 8117540267814424346674) (lf 1564833)) (node (lf 59929625469003) (lf 918834387595395126) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323242088) (lf 105013292908564) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3244397) (lf 8560262102494514708488) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355901063) (lf 112163609403468) (lf 115454224498700) (lf 13355901063)) (node (lf 133602945179827) (lf 123157785034792) (lf 909835981346619460) (lf 133602945179827)) (node (lf 135804116164807) (lf 1008926176184057920) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754468946164) (lf 1004411580903374904) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 3422740499) (lf 900815592649768976) (lf 945837292856688660) (lf 3422740499)) (node (lf 1531963) (lf 918844286823923758) (lf 134155988697168) (lf 1531963)) (node (lf 1826911) (lf 8855419052257054507084) (lf 1826911) (lf 1826911)) (node (lf 3440913) (lf 118753162035263) (lf 3440913) (lf 3440913))) (node (node (lf 972878685320429704) (lf 123154966970384) (lf 5369200682) (lf 972878685320429704)) (node (lf 113812943986823) (lf 8855364995867386429492) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196222757368004648) (lf 1004393985495842824) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3547567) (lf 747672308961034248) (lf 3547567) (lf 3547567))) (node (node (lf 10805813393) (lf 981894680399265820) (lf 909828284765208632) (lf 10805813393)) (node (lf 14765629642) (lf 864793388674187322) (lf 14765629642) (lf 14765629642)) (node (lf 16443662547) (lf 1004423673115541524) (lf 16443662547) (lf 16443662547)) (node (lf 3473785) (lf 1044916484389896204) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13490069641) (lf 112163273244748) (lf 127550597431308) (lf 13490069641)) (node (lf 11363464596172608782356) (lf 13422460968) (lf 16375218244) (lf 11363464596172608782356)) (node (lf 1794139) (lf 112163608789068) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 6375997500) (lf 2105583) (lf 2105583))) (node (node (lf 46732801187861) (lf 810727105817378832) (lf 828753594928267302) (lf 46732801187861)) (node (lf 68723839311925) (lf 1080987067549089838) (lf 134155988729960) (lf 68723839311925)) (node (lf 843877) (lf 9298122896727891165262) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 1044957723190165586) (lf 3440927) (lf 3440927))) (node (node (lf 1286173) (lf 900815593455075356) (lf 1044953867785797674) (lf 1286173)) (node (lf 1044953874296258696) (lf 981883682867068980) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68727060930667) (lf 134155384979464) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457359) (lf 8117369107938839773192) (lf 3457359) (lf 3457359))) (node (node (lf 25841275035655) (lf 8855364982673246896156) (lf 134152767275064) (lf 25841275035655)) (node (lf 8781650092016033906830) (lf 918836586618650682) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 1004411579695415334) (lf 2023543) (lf 2023543)) (node (lf 3506559) (lf 828760191729549324) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597575) (lf 13423370280) (lf 111055640952844) (lf 1597575)) (node (lf 10994736881380318601250) (lf 109962840096808) (lf 7248314428) (lf 10994736881380318601250)) (node (lf 1089988771729391762) (lf 123158725656640) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2056315) (lf 122609640030250) (lf 2056315) (lf 2056315))) (node (node (lf 3154255887) (lf 119859854639194) (lf 828743700665794580) (lf 3154255887)) (node (lf 101717107957911) (lf 8053751848) (lf 972886378411655238) (lf 101717107957911)) (node (lf 1810525) (lf 123159933681754) (lf 1810525) (lf 1810525)) (node (lf 17249050865) (lf 120952655151172) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237127) (lf 9298023783451228373008) (lf 7969885243834116915238) (lf 1237127)) (node (lf 96718788228421268288241696) (lf 7600923348458071916596) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258181) (lf 1135039055815114836) (lf 7047258181) (lf 7047258181)) (node (lf 3457327) (lf 127550597431391) (lf 3457327) (lf 3457327))) (node (node (lf 270359) (lf 900819991501651996) (lf 891810590002561074) (lf 270359)) (node (lf 8634058124478226456770) (lf 864791192066850870) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943823) (lf 118760074313740) (lf 16040943823) (lf 16040943823)) (node (lf 3277149) (lf 972852292208853000) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1543577607) (lf 109964250529850) (lf 16375119884) (lf 1543577607)) (node (lf 1974465) (lf 1135006070465789992) (lf 990907372917112892) (lf 1974465)) (node (lf 48934106587207) (lf 927847084408291392) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846119099) (lf 972882534818578482) (lf 16846119099) (lf 16846119099))) (node (node (lf 44531361882121) (lf 810727101253877776) (lf 81369229721620) (lf 44531361882121)) (node (lf 35737953558569) (lf 810743598491795502) (lf 134153975464010) (lf 35737953558569)) (node (lf 121510733389981) (lf 9298086866831360507980) (lf 121510733389981) (lf 121510733389981)) (node (lf 3350935) (lf 122608834936902) (lf 3350935) (lf 3350935))) (node (node (lf 14563942549) (lf 1008919575892967440) (lf 134151559544870) (lf 14563942549)) (node (lf 11953868503918561476612) (lf 1135017069340753972) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911047) (lf 138553498501240) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 74774038544392) (lf 3506491) (lf 3506491))) (node (node (lf 1564827) (lf 7600923335263932383260) (lf 990889781804892210) (lf 1564827)) (node (lf 59928820162629) (lf 981884780365381686) (lf 59928820162629) (lf 59928820162629)) (node (lf 13577380161132188991568) (lf 860288693830090772) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3375473) (lf 990866692060708872) (lf 3375473) (lf 3375473)))) (node (node (node (lf 22541129293831) (lf 117661167542358) (lf 7248412684) (lf 22541129293831)) (node (lf 133602945163411) (lf 109964048203816) (lf 111056043720772) (lf 133602945163411)) (node (lf 9076798002144061571222) (lf 1080987068757049408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056891) (lf 972882535221231672) (lf 1056891) (lf 1056891))) (node (node (lf 10134659219) (lf 783705508053106704) (lf 1098997066267033620) (lf 10134659219)) (node (lf 138001260109979) (lf 1080973873409556526) (lf 1098999269451071570) (lf 138001260109979)) (node (lf 1843423) (lf 1135030265090900044) (lf 1843423) (lf 1843423)) (node (lf 3178773) (lf 120952655151184) (lf 3178773) (lf 3178773))) (node (node (lf 6107144219) (lf 819740897712603164) (lf 5369266218) (lf 6107144219)) (node (lf 8486466157489772093634) (lf 981883680853753908) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131957033582820) (lf 860288693024784392) (lf 131957033582820) (lf 131957033582820)) (node (lf 3260741) (lf 1098969577670623240) (lf 3260741) (lf 3260741))) (node (node (lf 1581217) (lf 1135017067730141212) (lf 990893079265837112) (lf 1581217)) (node (lf 44535523139655) (lf 864793391090106426) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315731) (lf 122605479493652) (lf 16846315731) (lf 16846315731)) (node (lf 3219847) (lf 91264028819468) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033271307) (lf 963883583041880142) (lf 747678906030800916) (lf 5033271307)) (node (lf 134702591025331) (lf 131954818023464) (lf 990910671452045380) (lf 134702591025331)) (node (lf 104576584825608357357961242) (lf 981897981886939214) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 127556167467068) (lf 2056431) (lf 2056431))) (node (node (lf 10182981059645083369476) (lf 900819990696345616) (lf 8560118003799113007142) (lf 10182981059645083369476)) (node (lf 11658900734477227950108) (lf 1135002771931463726) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 876647) (lf 1080987069696573518) (lf 876647) (lf 876647)) (node (lf 3309863) (lf 134154512228434) (lf 3309863) (lf 3309863))) (node (node (lf 51131384569869) (lf 783712105122873372) (lf 16375447594) (lf 51131384569869)) (node (lf 50033081294923) (lf 1135030263480287284) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824881924623630630988) (lf 122606686879756) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3162451) (lf 828737103596027912) (lf 3162451) (lf 3162451))) (node (node (lf 127005338427527) (lf 123155771981852) (lf 945857084065988664) (lf 127005338427527)) (node (lf 62127843418129) (lf 981886979388637242) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147447) (lf 1004421475300212774) (lf 8121147447) (lf 8121147447)) (node (lf 864770297789153296) (lf 945853783786012684) (lf 864770297789153296) (lf 864770297789153296)))))) (node (node (node (node (node (lf 155653) (lf 123158389719056) (lf 101159633616908) (lf 155653)) (node (lf 126456052375686) (lf 1008923974744850460) (lf 1098999267706241080) (lf 126456052375686)) (node (lf 50033618231379) (lf 8043744288718243676218) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 134155385225254) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944059559947) (lf 15033983060) (lf 81369229508628) (lf 15944059559947)) (node (lf 16443187381) (lf 963882476215304232) (lf 120953527566404) (lf 16443187381)) (node (lf 138003542139083) (lf 117661166649428) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023615) (lf 16375341116) (lf 2023615) (lf 2023615))) (node (node (lf 99516339626131) (lf 7527109330774125920272) (lf 972868784883204134) (lf 99516339626131)) (node (lf 516151) (lf 1008906384169156660) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 1080981565829988436) (lf 1925349) (lf 1925349)) (node (lf 3506473) (lf 122610042896472) (lf 3506473) (lf 3506473))) (node (node (lf 85837127663780156267462668) (lf 7527082315773431414812) (lf 134152364458034) (lf 85837127663780156267462668)) (node (lf 99740291233316286277107722) (lf 7527109351664846848054) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788193594314358860) (lf 105015708942348) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3359063) (lf 74771354583048) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 107214061338670) (lf 127550328635404) (lf 872488965)) (node (lf 61026049810471) (lf 981880382318559272) (lf 990902974870536252) (lf 61026049810471)) (node (lf 48933972369429) (lf 918839882737614912) (lf 48933972369429) (lf 48933972369429)) (node (lf 8255332443) (lf 12818677802) (lf 8255332443) (lf 8255332443))) (node (node (lf 9731956871) (lf 1135039060579942512) (lf 828743702544842772) (lf 9731956871)) (node (lf 135801968418983) (lf 123159932780584) (lf 111057922818122) (lf 135801968418983)) (node (lf 51133398229021) (lf 15034024056) (lf 51133398229021) (lf 51133398229021)) (node (lf 17248821441) (lf 7248535620) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282159239) (lf 981894679593959440) (lf 1044926379995037734) (lf 12282159239)) (node (lf 17248559265) (lf 8855301945472603127860) (lf 17248559265) (lf 17248559265)) (node (lf 1892455) (lf 9298140915524447191126) (lf 1892455) (lf 1892455)) (node (lf 3277107) (lf 16375447647) (lf 3277107) (lf 3277107))) (node (node (lf 778267) (lf 9297978754052024352796) (lf 990889780731052082) (lf 778267)) (node (lf 1679437) (lf 1080973873946427446) (lf 1679437) (lf 1679437)) (node (lf 8855513644349823500462) (lf 7248535564) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3309923) (lf 909801898767892488) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9597689991) (lf 1135014320964337722) (lf 111056043720716) (lf 9597689991)) (node (lf 32439284441139) (lf 123157516566568) (lf 134154914824252) (lf 32439284441139)) (node (lf 103367511432038939215052822) (lf 1080969471202066496) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020102025499227422780) (lf 122607492759602) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10035389081661512712200) (lf 918813493921382416) (lf 945837291111841812) (lf 10035389081661512712200)) (node (lf 66524279119913) (lf 900822191732899886) (lf 1044953867785797712) (lf 66524279119913)) (node (lf 139103053652125) (lf 112158239785036) (lf 139103053652125) (lf 139103053652125)) (node (lf 3326217) (lf 1004423676739420234) (lf 3326217) (lf 3326217))) (node (node (lf 14563942537) (lf 79172890951696) (lf 101159633616938) (lf 14563942537)) (node (lf 47834057990151) (lf 8855355988668131672116) (lf 47834057990151) (lf 47834057990151)) (node (lf 9076870068535266164902) (lf 12818571324) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 666607517010395144) (lf 3350935) (lf 3350935))) (node (node (lf 1564815) (lf 8855301932278463594524) (lf 909828284765143096) (lf 1564815)) (node (lf 59929625468997) (lf 1008923976489680950) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986896979) (lf 1004411578487455764) (lf 7986896979) (lf 7986896979)) (node (lf 3506545) (lf 801722100888010764) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1188972292932182020) (lf 927853686511222860) (lf 990910671452045324) (lf 1188972292932182020)) (node (lf 1089973376620322962) (lf 981890277923356712) (lf 111057922768964) (lf 1089973376620322962)) (node (lf 189121973370964) (lf 1135012667536113728) (lf 189121973370964) (lf 189121973370964)) (node (lf 1007727) (lf 134153237889080) (lf 1007727) (lf 1007727))) (node (node (lf 14161207443) (lf 7527082309176361648144) (lf 91264834158630) (lf 14161207443)) (node (lf 35738222026805) (lf 963865983540953134) (lf 1098999269853724760) (lf 35738222026805)) (node (lf 123709890961569) (lf 981897974504915022) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227927) (lf 14966161488) (lf 3227927) (lf 3227927))) (node (node (lf 14698127515) (lf 85767544438812) (lf 945866977925742634) (lf 14698127515)) (node (lf 128107668906183) (lf 8043744285419708792884) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925227) (lf 1004413776705437704) (lf 1925227) (lf 1925227)) (node (lf 3293511) (lf 74772159741960) (lf 3293511) (lf 3293511))) (node (node (lf 352291) (lf 8855355975473992138780) (lf 7969903268128231079992) (lf 352291)) (node (lf 113813078204559) (lf 123158725607482) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664461493) (lf 860285396503117862) (lf 139104664461493) (lf 139104664461493)) (node (lf 3506557) (lf 91266713174028) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 77978150488493595035746308) (lf 109964250284060) (lf 972878680487821324) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 1080987066341130268) (lf 108856349327420) (lf 57727112241161)) (node (lf 102157552558725185994768402) (lf 9298239979323086733370) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66527500640313) (lf 12818284586) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9887580933094851559428) (lf 138546787287107) (lf 134150351044628) (lf 9887580933094851559428)) (node (lf 1499191) (lf 1135019264605519912) (lf 16375447620) (lf 1499191)) (node (lf 120410684874907) (lf 13422755924) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105473) (lf 122609103093828) (lf 2105473) (lf 2105473))) (node (node (lf 810733704834072708) (lf 7600923328666862616592) (lf 134151559151654) (lf 810733704834072708)) (node (lf 1564855) (lf 7527109350565335220276) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 1080983764853276756) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 1044957723861254236) (lf 3244331) (lf 3244331))) (node (node (lf 87971467575444) (lf 8043591149838238384156) (lf 1044932977064706098) (lf 87971467575444)) (node (lf 129207314784459) (lf 900825490804703286) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211023) (lf 6375899148) (lf 7584211023) (lf 7584211023)) (node (lf 3211609) (lf 990866690986704904) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4630618117) (lf 918833285130903604) (lf 111055641018380) (lf 4630618117)) (node (lf 16040452263) (lf 864790088797028392) (lf 115454224498748) (lf 16040452263)) (node (lf 51133264076869) (lf 918839885153534016) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980599019) (lf 860288695843356722) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706443) (lf 900805697044971536) (lf 909808493555843092) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 15033368616) (lf 8117540281008563880010) (lf 9076653869361651925142)) (node (lf 68725718556701) (lf 138551887888504) (lf 68725718556701) (lf 68725718556701)) (node (lf 3195139) (lf 16376389700) (lf 3195139) (lf 3195139))) (node (node (lf 12416376981) (lf 1135017066924834832) (lf 8560262118987189125158) (lf 12416376981)) (node (lf 581699) (lf 927851486481334324) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 1080981566367072342) (lf 7986798631) (lf 7986798631)) (node (lf 3359031) (lf 828737101985054728) (lf 3359031) (lf 3359031))) (node (node (lf 1319067) (lf 837755298235498524) (lf 8117513246216660074546) (lf 1319067)) (node (lf 51132458688581) (lf 7896125297933001785398) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129856913489) (lf 16376389644) (lf 62129856913489) (lf 62129856913489)) (node (lf 3211625) (lf 134149546049544) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208351879) (lf 105558753960000) (lf 1044946171204288524) (lf 11208351879)) (node (lf 92487031319405306755432466) (lf 109963645501480) (lf 127550597431356) (lf 92487031319405306755432466)) (node (lf 119311441748119) (lf 1008923977160769600) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067245789) (lf 122607895019576) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1543675923) (lf 79172890591248) (lf 81371108868116) (lf 1543675923)) (node (lf 12953526455) (lf 8043645202929371578414) (lf 120953527566416) (lf 12953526455)) (node (lf 9298167940976811278492) (lf 963882478497087564) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3293453) (lf 134155385520202) (lf 3293453) (lf 3293453))) (node (node (lf 972865490509791368) (lf 963849493148254224) (lf 134152767078442) (lf 972865490509791368)) (node (lf 12027736550504384708614) (lf 7896134304032744914996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642281) (lf 16376127583) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473729) (lf 1098959682065825800) (lf 3473729) (lf 3473729))) (node (node (lf 4362346525) (lf 927851484870721564) (lf 1044936275599523896) (lf 4362346525)) (node (lf 14765629642) (lf 900825491073138746) (lf 14765629642) (lf 14765629642)) (node (lf 7718199347) (lf 1004418175557320724) (lf 7718199347) (lf 7718199347)) (node (lf 3408249) (lf 909808493555515404) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9731907717) (lf 981896882039767116) (lf 1044956066809085964) (lf 9731907717)) (node (lf 33538661834773) (lf 1135012667535654952) (lf 120952453726276) (lf 33538661834773)) (node (lf 14564384969) (lf 981896882375311436) (lf 14564384969) (lf 14564384969)) (node (lf 115457138689183988937637950) (lf 14965833788) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 7748434236364146507923) (lf 8043591143241168617488) (lf 8117369124431514189862) (lf 7748434236364146507923)) (node (lf 68723570860085) (lf 1135002771931168814) (lf 1044956067077619804) (lf 68723570860085)) (node (lf 9445746397716005191840) (lf 8043744299713359953998) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3490077) (lf 1004421478253002834) (lf 3490077) (lf 3490077))) (node (node (lf 14698111115) (lf 1134992876326158364) (lf 7248412714) (lf 14698111115)) (node (lf 127557845983430) (lf 9298122882434240004148) (lf 127557845983430) (lf 127557845983430)) (node (lf 16040943819) (lf 105012488142856) (lf 16040943819) (lf 16040943819)) (node (lf 3293515) (lf 801715505026449416) (lf 3293515) (lf 3293515))) (node (node (lf 15302295684) (lf 7896134290838605381660) (lf 990893079265935416) (lf 15302295684)) (node (lf 999912930287337614) (lf 918836584202731578) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 134706416615604) (lf 105014501015590) (lf 134706416615604) (lf 134706416615604)) (node (lf 3408255) (lf 5369053196) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 981891931620196380) (lf 134152767078412) (lf 1597573)) (node (lf 1333122667058085896) (lf 1134992876326813724) (lf 118753161936956) (lf 1333122667058085896)) (node (lf 133605361344659) (lf 109964048367680) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872496543862660726840) (lf 122608834625578) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 9887797112474236461060) (lf 1080981571400237142) (lf 1098976175545794580) (lf 9887797112474236461060)) (node (lf 93696104730989123407855638) (lf 117653516222504) (lf 7969939304621831503942) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 1080981571735781462) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034801) (lf 122609640030276) (lf 8658034801) (lf 8658034801))) (node (node (lf 5838921751) (lf 1008911879311458320) (lf 990883183661187110) (lf 5838921751)) (node (lf 70922862567481) (lf 9297996781644673400884) (lf 70922862567481) (lf 70922862567481)) (node (lf 1089999768121016514) (lf 15033368660) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3359023) (lf 134155183317084) (lf 3359023) (lf 3359023))) (node (node (lf 120956816408724) (lf 9297969746852769595420) (lf 891810588123512882) (lf 120956816408724)) (node (lf 120410416439435) (lf 8043645207327418089526) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 6375997452) (lf 16175194343) (lf 16175194343)) (node (lf 3473755) (lf 909801896486141960) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1220741) (lf 107214598209590) (lf 120952453627916) (lf 1220741)) (node (lf 1974447) (lf 123157382332456) (lf 7248412732) (lf 1974447)) (node (lf 12544200349672429731860) (lf 8043708263219759530048) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16846315707) (lf 122607492431922) (lf 16846315707) (lf 16846315707))) (node (node (lf 7600842263877932630150) (lf 8855139796094808195088) (lf 81371108704276) (lf 7600842263877932630150)) (node (lf 35737953558581) (lf 138546787581992) (lf 1098999268914200650) (lf 35737953558581)) (node (lf 139103322218715) (lf 1008919579919499340) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293443) (lf 1004421477447696454) (lf 3293443) (lf 3293443))) (node (node (lf 14564139159) (lf 1008918476381323280) (lf 1098999266498281510) (lf 14564139159)) (node (lf 1663171) (lf 123158725558324) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 1135030266030424154) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 74772159496200) (lf 3359035) (lf 3359035))) (node (node (lf 1826977) (lf 9297996768450533867548) (lf 972875383295377458) (lf 1826977)) (node (lf 51132458688525) (lf 7896134305132256542774) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577312605488510992464) (lf 122605478952980) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3309933) (lf 972852293551194120) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13356032135) (lf 113263121031246) (lf 118753162035212) (lf 13356032135)) (node (lf 102816485367955) (lf 1080966172666970152) (lf 972886377069330500) (lf 102816485367955)) (node (lf 135804116066455) (lf 8855419045659984740416) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754468946140) (lf 105015709139000) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 5570224147) (lf 783705505637187600) (lf 1098993767732101140) (lf 5570224147)) (node (lf 33539064487979) (lf 109962840408110) (lf 16375447632) (lf 33539064487979)) (node (lf 778331) (lf 981896877006602316) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 118753631862864) (lf 3457297) (lf 3457297))) (node (node (lf 972878685320413320) (lf 1135030261064368144) (lf 120952453562410) (lf 972878685320413320)) (node (lf 127008023060679) (lf 927840487338524724) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 105012487602184) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178821) (lf 747672310303211528) (lf 3178821) (lf 3178821))) (node (node (lf 12953329821) (lf 123158725361692) (lf 101160439021624) (lf 12953329821)) (node (lf 14765629642) (lf 8043645209526441345082) (lf 14765629642) (lf 14765629642)) (node (lf 16443662515) (lf 1044940126843371540) (lf 16443662515) (lf 16443662515)) (node (lf 3506553) (lf 81371108376588) (lf 3506553) (lf 3506553)))) (node (node (node (lf 900799099506311300) (lf 1135019269370642508) (lf 134155988697100) (lf 900799099506311300)) (node (lf 1387141674337476628) (lf 117661166649384) (lf 972892974139195460) (lf 1387141674337476628)) (node (lf 51133398278219) (lf 1135019269706186828) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105567) (lf 122609640030268) (lf 2105567) (lf 2105567))) (node (node (lf 10182836931262867980292) (lf 9297969740255699828752) (lf 828753595465138214) (lf 10182836931262867980292)) (node (lf 68723839311901) (lf 123156980236334) (lf 68723839311901) (lf 68723839311901)) (node (lf 876645) (lf 1008926177123582030) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 115455969452114) (lf 3490079) (lf 3490079))) (node (node (lf 33537050976269) (lf 783712102706954268) (lf 134154914824234) (lf 33537050976269)) (node (lf 1044953874296258696) (lf 9298140896832749518900) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68727060930661) (lf 81370235961356) (lf 68727060930661) (lf 68727060930661)) (node (lf 3490127) (lf 801715507710803976) (lf 3490127) (lf 3490127))) (node (node (lf 88859811120682653817520134) (lf 9298086840443081441308) (lf 7969939296925250109496) (lf 88859811120682653817520134)) (node (lf 62127843434573) (lf 9298077849736501100602) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147507) (lf 122606687223846) (lf 8121147507) (lf 8121147507)) (node (lf 3539327) (lf 97861098684428) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204363) (lf 112163272884264) (lf 5369200652) (lf 1204363)) (node (lf 10994736874783047434250) (lf 918829986595848232) (lf 16375119932) (lf 10994736874783047434250)) (node (lf 1089990970752647314) (lf 1080973874617516096) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615731) (lf 118760074313770) (lf 8389615731) (lf 8389615731))) (node (node (lf 5301739535) (lf 1135026965952036954) (lf 7748461254658811691028) (lf 5301739535)) (node (lf 135802102669491) (lf 138546787287080) (lf 1098999268645765190) (lf 135802102669491)) (node (lf 51133398294605) (lf 1080983770759037018) (lf 51133398294605) (lf 51133398294605)) (node (lf 17249050849) (lf 122610311200836) (lf 17249050849) (lf 17249050849))) (node (node (lf 1499287) (lf 918844284810657808) (lf 891803992932794406) (lf 1499287)) (node (lf 11806492703664705601568) (lf 864790090139303988) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693637) (lf 138546787582036) (lf 7315693637) (lf 7315693637)) (node (lf 3506479) (lf 127558314983528) (lf 3506479) (lf 3506479))) (node (node (lf 270351) (lf 7527091322972686172188) (lf 7748542335944778924082) (lf 270351)) (node (lf 8043708269824413548682) (lf 9298023804341949300790) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943791) (lf 120959097602060) (lf 16040943791) (lf 16040943791)) (node (lf 3318163) (lf 990866690986770440) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 918841538850160698) (lf 909835981346619404) (lf 2617319431)) (node (lf 1974417) (lf 837769590141796392) (lf 134154512121916) (lf 1974417)) (node (lf 48934106587159) (lf 9298086860234290741312) (lf 48934106587159) (lf 48934106587159)) (node (lf 9298289549712696230074) (lf 1004421476105519154) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10035172900632860393480) (lf 819734300642836496) (lf 81371108769812) (lf 10035172900632860393480)) (node (lf 66524816023607) (lf 6863008546213539004462) (lf 972892974139195472) (lf 66524816023607)) (node (lf 139103053766813) (lf 963882476215369804) (lf 139103053766813) (lf 139103053766813)) (node (lf 3211529) (lf 134153706922054) (lf 3211529) (lf 3211529))) (node (node (lf 12416360585) (lf 963849490866536464) (lf 97860561813546) (lf 12416360585)) (node (lf 11953940561512599404548) (lf 7600977391653600460852) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911015) (lf 1135039055815180400) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 134149545492488) (lf 3522875) (lf 3522875))) (node (node (lf 1826971) (lf 864776895999770652) (lf 1044932977333436466) (lf 1826971)) (node (lf 44535388872717) (lf 123157516812342) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194345) (lf 1004403881905946644) (lf 16175194345) (lf 16175194345)) (node (lf 3408241) (lf 1098999264485015560) (lf 3408241) (lf 3408241)))) (node (node (node (lf 22541129293829) (lf 119860190797914) (lf 16375218188) (lf 22541129293829)) (node (lf 837769598330101906) (lf 918839882200645672) (lf 945866977925742660) (lf 837769598330101906)) (node (lf 9076798002144061472918) (lf 123158188195904) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056887) (lf 1004421476508172344) (lf 1056887) (lf 1056887))) (node (node (lf 10403094675) (lf 6715425569931664982032) (lf 1098999265290321940) (lf 10403094675)) (node (lf 104466155454618) (lf 109962840703022) (lf 1044950569519480914) (lf 104466155454618)) (node (lf 1827035) (lf 1080976068808933452) (lf 1827035) (lf 1827035)) (node (lf 3227925) (lf 122610311200848) (lf 3227925) (lf 3227925))) (node (node (lf 6107389979) (lf 837755296490520604) (lf 118753161936938) (lf 6107389979)) (node (lf 7896134315035445444742) (lf 123157382594612) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080992019110461640) (lf 105012487749640) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3293509) (lf 828737101985300488) (lf 3293509) (lf 3293509))) (node (node (lf 1843361) (lf 7600977378459460927516) (lf 1044936275599589432) (lf 1843361)) (node (lf 100949364644900102929465358) (lf 9298023806540972556346) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315699) (lf 134150351478804) (lf 16846315699) (lf 16846315699)) (node (lf 3375485) (lf 909818389160312844) (lf 3375485) (lf 3375485)))) (node (node (node (lf 5033517067) (lf 981897981551394894) (lf 747678909252026388) (lf 5033517067)) (node (lf 12148170901) (lf 13422755880) (lf 1044953867785797700) (lf 12148170901)) (node (lf 104576584825608357357895706) (lf 123159128375374) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056415) (lf 127558314950716) (lf 2056415) (lf 2056415))) (node (node (lf 83418980840616371454885892) (lf 7527091316375616405520) (lf 828753598149492774) (lf 83418980840616371454885892)) (node (lf 11658900736126696718364) (lf 6863008549512073887796) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 942183) (lf 123159127720014) (lf 942183) (lf 942183)) (node (lf 3326247) (lf 134155385585746) (lf 3326247) (lf 3326247))) (node (node (lf 85835946946058649289785356) (lf 9297942725255005323292) (lf 828760191998033970) (lf 85835946946058649289785356)) (node (lf 58829979639883) (lf 1080962874669400116) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314408036) (lf 12818137100) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277139) (lf 7969822176946659196936) (lf 3277139) (lf 3277139))) (node (node (lf 127005875298439) (lf 1080949679992766492) (lf 1098993770148020280) (lf 127005875298439)) (node (lf 1513271052884099148) (lf 123157785247802) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 7986667575) (lf 1004423674323501094) (lf 7986667575) (lf 7986667575)) (node (lf 918841536031588368) (lf 972875381952888844) (lf 918841536031588368) (lf 918841536031588368)))))) (node (node (node (node (node (lf 90119) (lf 810733699330375708) (lf 909828284765110284) (lf 90119)) (node (lf 1035927981531652230) (lf 8855401011470265925660) (lf 1044936275868319800) (lf 1035927981531652230)) (node (lf 63227757764691) (lf 1008923976758116410) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577650871) (lf 105015306240042) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944059559941) (lf 131954482479188) (lf 972858889278406676) (lf 15944059559941)) (node (lf 134702591025301) (lf 123158993141800) (lf 134155183292484) (lf 134702591025301)) (node (lf 121510733373595) (lf 119860189937748) (lf 121510733373595) (lf 121510733373595)) (node (lf 1958111) (lf 16376389692) (lf 1958111) (lf 1958111))) (node (node (lf 10537312389) (lf 837748701165731856) (lf 990883183661121574) (lf 10537312389)) (node (lf 516143) (lf 819754096281436212) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 117655797940308) (lf 1990885) (lf 1990885)) (node (lf 3522857) (lf 134154914824255) (lf 3522857) (lf 3522857))) (node (node (lf 85837127663781805736230924) (lf 7600869292068403839004) (lf 97861904138290) (lf 85837127663781805736230924)) (node (lf 120410416455883) (lf 1008908583326662710) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 122607894986764) (lf 1957999) (lf 1957999)) (node (lf 3408215) (lf 74772159889416) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409359877) (lf 123158389964846) (lf 7248248844) (lf 1409359877)) (node (lf 11142328850567594852366) (lf 123156979630120) (lf 1044946171204288572) (lf 11142328850567594852366)) (node (lf 51132995625029) (lf 7896125303430559924288) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255266907) (lf 16376127530) (lf 8255266907) (lf 8255266907))) (node (node (lf 11745239183) (lf 138551552344184) (lf 1098979474080727060) (lf 11745239183)) (node (lf 135801968320663) (lf 1080983764853276712) (lf 7969939306820854759498) (lf 135801968320663)) (node (lf 68725718605853) (lf 138553499123836) (lf 68725718605853) (lf 68725718605853)) (node (lf 1157563658807279808) (lf 14966161476) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 14429642887) (lf 123158725263376) (lf 91266713518118) (lf 14429642887)) (node (lf 1153027620231119008) (lf 864790092555223092) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7986815079) (lf 1080987070233444438) (lf 7986815079) (lf 7986815079)) (node (lf 3309875) (lf 16376389740) (lf 3309875) (lf 3309875))) (node (node (lf 188431) (lf 7084387479601361141788) (lf 1044932977064804402) (lf 188431)) (node (lf 44535388921925) (lf 109963377573942) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 14966161420) (lf 1974385) (lf 1974385)) (node (lf 3342691) (lf 990866690986868744) (lf 3342691) (lf 3342691)))) (node (node (node (lf 10134560903) (lf 109964250579008) (lf 945866977925742604) (lf 10134560903)) (node (lf 92484965266054652776169490) (lf 1080963973643681832) (lf 1044956066809086012) (lf 92484965266054652776169490)) (node (lf 103367511432038389123694614) (lf 105561170018368) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 114852675792889672121417788) (lf 134152364744754) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9731956873) (lf 79170474672144) (lf 972858889278717972) (lf 9731956873)) (node (lf 66524816023593) (lf 1008908582789791790) (lf 118754504278096) (lf 66524816023593)) (node (lf 1135030266232520908) (lf 1135019264605585484) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3178765) (lf 1044957722653294666) (lf 3178765) (lf 3178765))) (node (node (lf 14564139169) (lf 1134986279256752144) (lf 101160438923306) (lf 14564139169)) (node (lf 12027736550504854511682) (lf 918833288083767348) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 12818571332) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 8117233999950018412552) (lf 3375425) (lf 3375425))) (node (node (lf 1826959) (lf 864776898415689756) (lf 101160438956088) (lf 1826959)) (node (lf 51132458639373) (lf 1008926175512969270) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986896947) (lf 1004413777510744084) (lf 7986896947) (lf 7986896947)) (node (lf 3539313) (lf 828743699054886924) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9731907719) (lf 112155823800355) (lf 1044953867785797644) (lf 9731907719)) (node (lf 1482805) (lf 123158187737128) (lf 134153975185476) (lf 1482805)) (node (lf 189124053770324) (lf 927853686846767180) (lf 189124053770324) (lf 189124053770324)) (node (lf 1007711) (lf 134155385372728) (lf 1007711) (lf 1007711))) (node (node (lf 12013756563) (lf 7600869285471334072336) (lf 1044926379994726438) (lf 12013756563)) (node (lf 35738222026781) (lf 981880382318870574) (lf 1044953868054364248) (lf 35738222026781)) (node (lf 141302345474209) (lf 123159127425102) (lf 141302345474209) (lf 141302345474209)) (node (lf 3375389) (lf 16376127568) (lf 3375389) (lf 3375389))) (node (node (lf 12550627475) (lf 123155771621404) (lf 115454224498730) (lf 12550627475)) (node (lf 119310502125705) (lf 1008923976355463220) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742795) (lf 1004418174752014344) (lf 7315742795) (lf 7315742795)) (node (lf 3162443) (lf 1044909887320309768) (lf 3162443) (lf 3162443))) (node (node (lf 417827) (lf 918820093944234012) (lf 909828287046959160) (lf 417827)) (node (lf 131405532717199) (lf 1080973874214862906) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554908754148) (lf 1004400584578973734) (lf 138554908754148) (lf 138554908754148)) (node (lf 3539325) (lf 134151558971404) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1106053) (lf 918841536836894748) (lf 990893079265738764) (lf 1106053)) (node (lf 57728185999369) (lf 123155772276764) (lf 111055641018428) (lf 57728185999369)) (node (lf 102158438002440724053245970) (lf 1135009369001230394) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259417176) (lf 14965768234) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 9887797105876965343236) (lf 138551552344148) (lf 801722102096216084) (lf 9887797105876965343236)) (node (lf 31339772796967) (lf 113255335444520) (lf 909835983628353606) (lf 31339772796967)) (node (lf 138003407855771) (lf 138551887888468) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067577) (lf 6375997508) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237015) (lf 864770298930003984) (lf 909818389160558630) (lf 1237015)) (node (lf 1564847) (lf 837768492375031860) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 119854821228628) (lf 1892547) (lf 1892547)) (node (lf 3260715) (lf 120953527591004) (lf 3260715) (lf 3260715))) (node (node (lf 990879889489084564) (lf 1008905283046899740) (lf 97863783186482) (lf 990879889489084564)) (node (lf 120410282221707) (lf 7527136373262611120182) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584210991) (lf 14965833740) (lf 7584210991) (lf 7584210991)) (node (lf 3359067) (lf 1044909887320457224) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 123158390014004) (lf 5369266188) (lf 4630683653)) (node (lf 1071961176664227982) (lf 109963242799144) (lf 118753162035260) (lf 1071961176664227982)) (node (lf 51133264076821) (lf 9298077853035035983936) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980599003) (lf 1004403883919212594) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222791) (lf 7526974222785304559632) (lf 81369229656084) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 138553498501160) (lf 972888577434910794) (lf 9076653869361651826838)) (node (lf 68725718491165) (lf 927853679062138956) (lf 68725718491165) (lf 68725718491165)) (node (lf 3219847) (lf 108858027147334) (lf 3219847) (lf 3219847))) (node (node (lf 14563860629) (lf 918813494458548240) (lf 972868786225610790) (lf 14563860629)) (node (lf 614467) (lf 109963243061300) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 9298239994716249522262) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 74770817318920) (lf 3424567) (lf 3424567))) (node (node (lf 1319063) (lf 1008908581581832220) (lf 945853785531105330) (lf 1319063)) (node (lf 59928551710789) (lf 1008918478931460150) (lf 59928551710789) (lf 59928551710789)) (node (lf 70926084186217) (lf 860278798225293332) (lf 70926084186217) (lf 70926084186217)) (node (lf 3309929) (lf 8560235080896750436360) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355835527) (lf 123158187737123) (lf 111057922768908) (lf 13355835527)) (node (lf 102816619602099) (lf 918836583665713192) (lf 134155988697148) (lf 102816619602099)) (node (lf 135804250415303) (lf 8855401031261475225664) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224719069) (lf 105015709040696) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3422724115) (lf 1134986279256391696) (lf 134150351355924) (lf 3422724115)) (node (lf 12953526453) (lf 1008911881324724270) (lf 134155183292496) (lf 12953526453)) (node (lf 1135028616763637916) (lf 9298122895628379537484) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3326221) (lf 115455096930384) (lf 3326221) (lf 3326221))) (node (node (lf 972878685320429716) (lf 9298122862643030704144) (lf 4563894314) (lf 972878685320429716)) (node (lf 118211393167559) (lf 8043708256622689763380) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196226605860044900) (lf 122604673400840) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506497) (lf 747672307753074696) (lf 3506497) (lf 3506497))) (node (node (lf 4362346513) (lf 109961632448540) (lf 101162318004280) (lf 4362346513)) (node (lf 14765629642) (lf 7527136375461634375738) (lf 14765629642) (lf 14765629642)) (node (lf 16577896691) (lf 972882532805312532) (lf 16577896691) (lf 16577896691)) (node (lf 3424633) (lf 81369229328396) (lf 3424633) (lf 3424633)))) (node (node (node (lf 110510650499205) (lf 123158994116684) (lf 120953527566348) (lf 110510650499205)) (node (lf 33538930286613) (lf 112163608428584) (lf 127550328799300) (lf 33538930286613)) (node (lf 15101272265) (lf 123158994157644) (lf 15101272265) (lf 15101272265)) (node (lf 2105595) (lf 122608834625596) (lf 2105595) (lf 2105595))) (node (node (lf 1220629) (lf 1008905282241593360) (lf 8560090982201348735014) (lf 1220629)) (node (lf 68723570860061) (lf 1008923975952810030) (lf 1099005867192025180) (lf 68723570860061)) (node (lf 1153045214564941984) (lf 1008923978100293710) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522845) (lf 1004423677276291154) (lf 3522845) (lf 3522845))) (node (node (lf 14698373275) (lf 6715398554930970476572) (lf 16375218218) (lf 14698373275)) (node (lf 118760746303624) (lf 1008926175378751540) (lf 118760746303624) (lf 118760746303624)) (node (lf 16846250187) (lf 122604674187272) (lf 16846250187) (lf 16846250187)) (node (lf 3359055) (lf 801715505831755784) (lf 3359055) (lf 3359055))) (node (node (lf 1368103) (lf 8043708243428550230044) (lf 1044936275599687736) (lf 1368103)) (node (lf 1071978770998050958) (lf 1008918479199895610) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135041812513980596) (lf 122606687060006) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3441023) (lf 7248101388) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138823) (lf 123158389817372) (lf 4563894284) (lf 1138823)) (node (lf 10920940896786378440712) (lf 837765192095219752) (lf 120952453627964) (lf 10920940896786378440712)) (node (lf 1089990970954113218) (lf 963880284305670208) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955258445145505848) (lf 6375997482) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1171471) (lf 1135024766928781398) (lf 828743699323617300) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 15033073704) (lf 1098993771087544390) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 117661166927958) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034753) (lf 118753631862852) (lf 8658034753) (lf 8658034753))) (node (node (lf 10256777044238822162438) (lf 8855301925681393827856) (lf 91266713419814) (lf 10256777044238822162438)) (node (lf 11806208975238779568160) (lf 900825490670485556) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876069) (lf 138553498501204) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 134155385667676) (lf 3408175) (lf 3408175))) (node (node (lf 120957017759892) (lf 6863008536317934354460) (lf 8117459203021131530290) (lf 120957017759892)) (node (lf 129206509461643) (lf 1008911881861595190) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194319) (lf 14965932044) (lf 16175194319) (lf 16175194319)) (node (lf 3490139) (lf 74772159954952) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1105927) (lf 123158390030390) (lf 127550328700940) (lf 1105927)) (node (lf 16174817455) (lf 1080962874132037672) (lf 16375218236) (lf 16174817455)) (node (lf 12544200349672429617172) (lf 1008919579114192960) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16846250203) (lf 1004411580500721714) (lf 16846250203) (lf 16846250203))) (node (node (lf 1187857) (lf 9297861653864642740240) (lf 134150351192084) (lf 1187857)) (node (lf 31339772813353) (lf 7527082325669036064814) (lf 1044946171472969802) (lf 31339772813353)) (node (lf 123709890977949) (lf 8855365009061525962828) (lf 123709890977949) (lf 123709890977949)) (node (lf 3318163) (lf 1004423676470984774) (lf 3318163) (lf 3318163))) (node (node (lf 10805747849) (lf 8855355968876922372112) (lf 1044926380263669798) (lf 10805747849)) (node (lf 1728707) (lf 1080973873812209716) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 131956428701808) (lf 15638257863) (lf 15638257863)) (node (lf 3391803) (lf 990866690986311688) (lf 3391803) (lf 3391803))) (node (node (lf 1269911) (lf 900825489059872796) (lf 1098997068280299570) (lf 1269911)) (node (lf 59928551710733) (lf 1008919578443104310) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242064) (lf 860285395295158292) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3342701) (lf 1098997065461727240) (lf 3342701) (lf 3342701)))) (node (node (node (lf 7305658333200028598407) (lf 13422460963) (lf 120952453726220) (lf 7305658333200028598407)) (node (lf 133603213615283) (lf 102262634922024) (lf 108858899480644) (lf 133603213615283)) (node (lf 9076798002144061571270) (lf 981890279936835648) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105000128732) (lf 122607895183416) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 3422773267) (lf 1008901983706660880) (lf 8117540251321749930004) (lf 3422773267)) (node (lf 94905178124558541550665754) (lf 963880283097710638) (lf 972892975481421906) (lf 94905178124558541550665754)) (node (lf 778327) (lf 1080987069562355788) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 122610042732624) (lf 3490065) (lf 3490065))) (node (node (lf 1269787) (lf 783712100156768284) (lf 127550328635434) (lf 1269787)) (node (lf 118210990497927) (lf 9298086853637220974644) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789388489) (lf 860285394489851912) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195205) (lf 8117315064743311228936) (lf 3195205) (lf 3195205))) (node (node (lf 15100813469) (lf 1080973872201596956) (lf 945857082321043512) (lf 15100813469)) (node (lf 1802445) (lf 1008911882130030650) (lf 1802445) (lf 1802445)) (node (lf 16577880275) (lf 1044957719029415956) (lf 16577880275) (lf 16577880275)) (node (lf 3539321) (lf 134150350864396) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1138699) (lf 113255335444515) (lf 16375447564) (lf 1138699)) (node (lf 12416622771) (lf 119860189937704) (lf 115455969345604) (lf 12416622771)) (node (lf 104576584825608357357961290) (lf 113263120121934) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105535) (lf 118760074313788) (lf 2105535) (lf 2105535))) (node (node (lf 10182981046450943836164) (lf 6863008529720864587792) (lf 828753596270444582) (lf 10182981046450943836164)) (node (lf 68723570810909) (lf 1135030263077634094) (lf 68723570810909) (lf 68723570810909)) (node (lf 942181) (lf 981897976518230094) (lf 942181) (lf 942181)) (node (lf 3162407) (lf 122609640243282) (lf 3162407) (lf 3162407))) (node (node (lf 51129237020685) (lf 1008901984511967260) (lf 134155183292458) (lf 51129237020685)) (node (lf 127557845983368) (lf 1080987067951743028) (lf 127557845983368) (lf 127557845983368)) (node (lf 62129722662989) (lf 122605478772748) (lf 62129722662989) (lf 62129722662989)) (node (lf 3211601) (lf 828737102253850632) (lf 3211601) (lf 3211601))) (node (node (lf 100617059360903) (lf 963856087936303132) (lf 8117513249515194957880) (lf 100617059360903)) (node (lf 44535523155985) (lf 927843783457488954) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121147495) (lf 1004418176765280294) (lf 8121147495) (lf 8121147495)) (node (lf 112163272884259) (lf 909824986230177804) (lf 112163272884259) (lf 112163272884259))))) (node (node (node (node (lf 1597587) (lf 5637693480) (lf 115454224334860) (lf 1597587)) (node (lf 10994736881380117200906) (lf 927837185984806952) (lf 990900775847247932) (lf 10994736881380117200906)) (node (lf 8929206034056095482002) (lf 109964048662592) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615723) (lf 122610311200810) (lf 8389615723) (lf 8389615723))) (node (node (lf 5301723147) (lf 131956429316208) (lf 7969822183543728963604) (lf 5301723147)) (node (lf 101717107859607) (lf 981902372551442472) (lf 134153707028550) (lf 101717107859607)) (node (lf 68725718605909) (lf 119860190183514) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050817) (lf 127550328922180) (lf 17249050817) (lf 17249050817))) (node (node (lf 1761431) (lf 927851484065415184) (lf 1098987171870195750) (lf 1761431)) (node (lf 11806492703664705568800) (lf 7896071253637961613364) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443580645) (lf 1008926177660452950) (lf 16443580645) (lf 16443580645)) (node (lf 3522863) (lf 134155989409896) (lf 3522863) (lf 3522863))) (node (node (lf 778273) (lf 819740899725983772) (lf 7969903264829696196658) (lf 778273)) (node (lf 8634004080183119200394) (lf 918844287360794678) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911055) (lf 122610311200780) (lf 16040911055) (lf 16040911055)) (node (lf 3514795) (lf 1044909887320522760) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764803079) (lf 927848738104918074) (lf 972886377069330444) (lf 4764803079)) (node (lf 16174817425) (lf 864791188308672552) (lf 990910671452045372) (lf 16174817425)) (node (lf 103367511432038939215151174) (lf 963875879145603136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072701) (lf 1044940128856637490) (lf 2072701) (lf 2072701))) (node (node (lf 10035389073414974177288) (lf 837748699420753936) (lf 134150351257620) (lf 10035389073414974177288)) (node (lf 66524279136297) (lf 900819992709611566) (lf 1044950569250865232) (lf 66524279136297)) (node (lf 139103322218701) (lf 981896874993287244) (lf 139103322218701) (lf 139103322218701)) (node (lf 3227913) (lf 134155385487430) (lf 3227913) (lf 3227913))) (node (node (lf 14563844233) (lf 981863889644453904) (lf 97861098684458) (lf 14563844233)) (node (lf 11953940565910645915652) (lf 918833285667848244) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 122606687084582) (lf 16577781959) (lf 16577781959)) (node (lf 3244349) (lf 6567707497755597504520) (lf 3244349) (lf 3244349))) (node (node (lf 1237135) (lf 7896071240443822080028) (lf 134152364851250) (lf 1237135)) (node (lf 59929625501773) (lf 1080963973643927606) (lf 59929625501773) (lf 59929625501773)) (node (lf 17248952553) (lf 122605479100436) (lf 17248952553) (lf 17248952553)) (node (lf 3441009) (lf 1044909887589253128) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1188959098322862084) (lf 15034024131) (lf 972892974139195404) (lf 1188959098322862084)) (node (lf 1089973376620331187) (lf 927847081589604392) (lf 972888576092618820) (lf 1089973376620331187)) (node (lf 9076798001593970114710) (lf 1135030264285593664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 1044940129259290680) (lf 1056879) (lf 1056879))) (node (node (lf 12013707411) (lf 6862999522521609830416) (lf 1099005862360186900) (lf 12013707411)) (node (lf 137451705688242) (lf 1135017068938100782) (lf 1099005866520936530) (lf 137451705688242)) (node (lf 1827031) (lf 9298239989218691383372) (lf 1827031) (lf 1827031)) (node (lf 3277077) (lf 127550328922192) (lf 3277077) (lf 3277077))) (node (node (lf 10537361555) (lf 864776894657396764) (lf 7248314410) (lf 10537361555)) (node (lf 8486430125394151096454) (lf 1080962874132299828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108541542600) (lf 122604673794056) (lf 128108541542600) (lf 128108541542600)) (node (lf 3342661) (lf 74770817564680) (lf 3342661) (lf 3342661))) (node (node (lf 15100813457) (lf 918820091528314908) (lf 101162318069816) (lf 15100813457)) (node (lf 100949364644900102929432590) (lf 918844287629230138) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16309182643) (lf 134155385077780) (lf 16309182643) (lf 16309182643)) (node (lf 3391869) (lf 91264834125836) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13624270987) (lf 123159128334414) (lf 1098969578475929620) (lf 13624270987)) (node (lf 16443154611) (lf 138551887888424) (lf 118754504278084) (lf 16443154611)) (node (lf 121510733439179) (lf 1080977173689270350) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056383) (lf 12818677820) (lf 2056383) (lf 2056383))) (node (node (lf 10182981059645553156100) (lf 1008906381753237520) (lf 1098979475288686630) (lf 10182981059645553156100)) (node (lf 1564735) (lf 7084369478396991160372) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 1135030265225117774) (lf 942187) (lf 942187)) (node (lf 3375401) (lf 1044953867785855064) (lf 3375401) (lf 3375401))) (node (node (lf 85837127537679366701088780) (lf 6862999529118679597084) (lf 828760192534904882) (lf 85837127537679366701088780)) (node (lf 50033081278475) (lf 9298239976024551850036) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429734148749317144652) (lf 14965620748) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3293523) (lf 8560117987306438590472) (lf 3293523) (lf 3293523))) (node (node (lf 100067236438150) (lf 85769960718364) (lf 8560262128882793775160) (lf 100067236438150)) (node (lf 1513254010252525584) (lf 1080966172667183162) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16577880279) (lf 1044957720237375526) (lf 16577880279) (lf 16577880279)) (node (lf 79170474893328) (lf 97863783038988) (lf 79170474893328) (lf 79170474893328)))))))
set_option maxRecDepth 524288 in
private def p37561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x56426b944f080a1e3c3c887eb0fc21b9c3c381810336110a377c7530ddd513e0ae8629080a11eaa26c1d90295512e31882dea893118c626544788c62a82a22c4df09b611c2a21c5390abd50fe2ca85930a293d1e186811d05511f3e3e887ce9e5350fc7a3817902f63ca27a3cf4702ea3cdaa20c5390ab550fe7a18f2f02ee3e32a1ec5150ab64e149b5543b875e0f248285439a17e4a042129278a86f4374943842b25b550d6195802f01f64f3c19f441b8bbe106aa19c161031950c634d8652a85f137c301835508b950b683f912b08564462a15cddf1dfa10ac7565429a16e48f4215921ca84f0774237814e883703ac20d542589563362a11d01f1f9210ac80b542182b6101423c541f8a1e006c102541d89b611bc0ee869d09d90b8618582e08f4f06b40db814a8e2715a403c8501043a1e9c3a28712a83706d40e1814aa833038420e5417a81a5042a0ac16b05c5504e3398654a8230124102540f89ba137c20b540d8a8214f4345424b83ce092aa05c1d10295502619b80e10835501e215923aa80b18c41705403985a279c1738bf2a80315a40f29354a6d71a6c9b553ff8d3e0c9a3d7c33708351b0e3d7879d0d854ff60ec8152a7f704741575259a4b2499c1ed9272a7f314e410053298612076c1934715a6521c529fbc09b04510b8e18582e2a7eb0c2c31882e2a7e7058c0c953f18d1e19122d0c5a10b3a145219dc32b06754fb60f28079043d13c635084f0a77b2df45b993bd1701412e82593ed206a0ebc83753eda0964fb41d69038a7df146c19f53ed8766412e827904b078a40b29f5c56903ca01e49da821f27d34c9436353e78d2219129f2c11f08b54c86197856b26424f6a9f1c3b507624a129f0c02d27b14f7e0d681b702994f7618585d10baa0b7a9edc1e500fa087a9ecc51d06814f5e1e4851d0ad20cac0f28079005a087c38483408ebb1e743ae53d5835a06dc0a953d38a4617a2370c79d0dc14f462df85bd0d154f3e3af86e38e8a1b8a9e6c1d70cfa19bc26084eea7970f141e38f3aa793142c286863ca627150c98953c781e606020fdc67f0cf607ec11743ef89b602a41f753c586121a940f08326a7871a9427753c18d3e19529dfc58f060e026c11353bd8d2218842bc84a30c8e16dc3ef87e10f794eee349831aa7730a249d653b786560eec28e833ca76b01e49ad53b38666138426f8362a7571a949d553b1845e01fc059839e8e431f6439053af85064eb601a81eca757136c0f084f0a75307649d3c0a90191055696a851d24e505460a881af02a94e96075841e852b0c1414a53a380520cf402f86bd8d7a1d5a9d0c02906794e7e199804f01660d8a9cec055045a080a9cdc29926254e6693583c920a94e5e0b2816107394e562098ce4a7271fac38a539183664e3e0e280c88dd31f84374538d83b64e2e08f8152a6e717ec9b953898b724e1e994876ea70b18b43158514a54b15b42d2525ba54a49c49bd925aa54b4a941d883af20b54a9695283c920894e0e28f855aa703068c060537f8c5e12f432a537d82b611f29bdc3b7075e40ba9bcc58f0b714dde2c781f104514cc627080b326613eae7cb8fab07923cd29bad37524e20f1c82d5375878a0f2c817526da0ae4b341e4926ca6e70c140f8858f0452069c14b5371823a076c1668152a6df18a40ae82d6a6db0c2c31c936b8b261a2a9b4c4dd061618ec34553678bbe03ac13041978b9e17b20cac195035a065a9aac50126aa160a9b2c0cf01f94d8e297804306991af63ed86bca6c300fc031535f8c621a2a9aec69b0ca14d6e01283c30176023a9acc6ab0ea94d5e28093558f621f643d053538ace15fa9a8c5690afd4d3e0e8814ea69b0cf42c193478eb21ece3e487b28e134d1c384534b879240329a4c60702520ab23b3c767268f1f643aa5345802e004403a5343826e4d0609581c8a67f177431d8262a67b181c094845a8dbf1ee436f533b8c2e1cb43f587caa67318bc24a533789b613c22c2c051040916062c284f50b014cd609c812d03914cce2b383b30b051eae31c82de81b7037406d81c88def1eac37b53318b460fba32cc4e10b460fca32bc6570cde1962997c11d0596052a996c4e107dd1bf6290852325151aee35d86fca6571bec3b2c79d0ec91db63b68708a6531fac3dd53278fb21d9a3b0c52303d91aae35587608f571f643d553258fb21c223d6c01d02191da63b187688efb047c0e446b38d661df2357c6af0f591c963598724a6470094014902e8ec71abc3b1532187061adc388476d8fb21ec2385c0df02191ade35b876c8df31be43ed870a8e471c8c386c7c90e194c7e070810c8dab1f0c36a531d8246049c010531b824a048401053198236046401053178c5e059424a53158136030a989c05504092e6e26e838707dd0c76180831c949309e42f8c0df04c117ae2f885070bd528fe51f82c3056a0b045244a3f947e2e6c15b8a6a947f0ae41628a3ea6231754130530f83a204740a951e782c205941d051d3a61e479c1e491d2a61f0edc1d891dea61b0f24907530ba46e47cc13491aaa61306c40dc8192a60f109c8fe5305a60a409c1e39248a60b0f241e29022a60719dc33782e2a60321b4202886aa5ff19dc337816305c14bf68e685b1239d4bee1fa8c7ca5f3013402881c8a5ef0cac218833aa5eb4bd483483c725c54bd61e483c520c9) (ReplayFast.packedGroup 6 0x53f634e84bf293d53ee0d194eea9f306fc0a554f78c520dec23e54f5a6360abaa79c63b093153c608e82aca94f1634a5354ef863a52b406054ed8b1e52cc3e385b6a98715e434884af02b618841bd8647298611f2a75c3a307a153a632386ef8dde1f9aa73c15d08f953960808020a6fb0de41c3937d16e5538e0d881bf0299538629c94df8092080a9c0d381030553762cc85c0a9b714e410154d98d260c72a6bc49b09662dcc3108644a9ab1a84a2854d38b1a0f72a68c54306c1533e0dc80c8a99b077427554c793262c9ca5987490f72531ca37c1df09d651bc59c54cb82b6129ca64c62108f9531e24d84b316e618849f354c588de13aaa61c7450fc953061c38496a97f01cc9d454bd83ba13baa5dc387266152e60eb84c109dd52de1a783f1296b1a0422e45bb80e64e9a2dac5bb0cbe16d2a59c1cd29631a6418e54af8c8e19942db54ad8dae1d3aa4dc4c3293552ae01981eca953054408e82d0a94f02741ee54a58a3e157aa51c7c10b711f1e3a887c6a9431aa43aa549f83be13baa4ec03327ed526e0eb84eea9334f8403a5497847a23caa4ac15b0c42524e202847aa92316342dc548f8ede1b42a46c4ad16c1522e2c88228a91314e4a0854878a6e157aa42c0c30db216e2a41c6b30eb55206310847aa8a706fc0a9545188de513e0ee9336a843075c99b53fb806a4fde29081eca7df0f5c1e8838709954f8e0b28b72a7c3011402381c8a7b306ac3d153c3818216dc36cc6d90f8d4eee2cb83f0a76314841bb53a38b2e17029d0c34f08b94df6310879ea6f70274061537581d6177c1315373801e0064086536b89425142389c1e50e254d36195934ca6430c349fd531586564e8a97bc335276149b615f93728feb1354a1047f3a6ea49b23f8c4dd28a51fbe26a944e8fdb0edc9f147eb87924f823f4c02927dd1f86316936a8fbf01f499047db860e4fda16fc30f05bd1f6626d93c28fa30c049dd47c986564f623e1c32b27411e7e26a937c8f3b0ea49bd424783ce091a18fc301063d089e18382268437079410d421f83ca087a10ec1e504391e5e0e79314868f0cb41a3434d865a0d3214bc305052d07d60f181f484530c1c1144383865e0e0a149c305052509360f3824c8493079c124431b86020c6a18cc30106310c5e1808316867b0cac19e4753805e4bda19cc32b06710d061958340881f0cc42074349865a0d221a5c32d06951036198840c88f3135423c447d89aa11f21eec4d907b911de26a84768ea31d4c3a8473d8ea61cf238fc7530e3d1c1e3a987068db31d4c36c41ab8f3e06aa3c1c79f0f051bb63cf86ec8eeb1e7c3ba47458f3e1e5a36bc79f0dad00363a2800c8e871d143a146cf8e8a1b3a362c7450d891ad63ce86b48d9b1e74366477f8f3a1dfa3e0c7c30f811dce3e187728e371f0c38d47038f861c0a298c7d10a611e063e887808e571f4439547898fa21e223dcc7e10fbd1e463f087908e6f1f8439b46f58fd61bd235cc7eb0d711e3e3f5878e8f0b1fac3c2476f8fd61dba39ac7eb0e691cb63f5872c8f371ee43cd47418f721d023b5c7c90ed51cfe3e4873e8d931f24364478d8fb61e323bbc7db0eed1bce3ec86f28d531f64354477b8fb21dea336c7f10cd91ea63fa866c8f4b1fb433647a38fe619b23d0c7ef0cd91bd63f4866c8a631ea429845018f461402379c7a10a011bc63d2850083571bd40d546e58de606aa35cc6f10355045e3728116801b1ae400646b58d6a0032358c6b100191ab6356800c8d531aa4006547f87ae0e8216bc30305ad0b6618182d888f7135423d443f89ae10fa221c4d70885111e26b84468883135c220444589ae11121f0c4d907c10f7e26c83de87030cbc1c04385865e0e12208c3310821512e185944aa673137499c44f189b613c29ffc30927fd504e33d9412a7cb137c9f2540586165012a0cc337283151f61679328a737150c9cd53db8ad64f6a0fdc0af03f54e5e19a9396a74b177c9d2536f86064dba9b1c32d26c51eae18587aaa62f12f498b422f861e08ba1f9c4e107e5124626e849087470cd41d1439d866a0e721cdc33507350fb627083ec87d713841f543f189c20fc2155c30d05550abe18682ae85630c341584417866e105aa3dc30b05bd0b7618582dc883f0cdc20f4419866e10621b0c33306c1117e26f845e88bb137c22e445b89be116a154c30d05510ab618682ac86c70ccc1b1435f86660d7a1adc33306b50d76199835c873f0cd41cf43a1866a0e8220ec3370839115e26f845688b3137c22c432786120c9a276c4db09d92e6e2cb8b9a8933137424c449589ba1252249c4dd0925125e26e8496a3cf0cd48f344eb89b613aa274c4db09d113be26d84eea8bb0ccca2e542f88da50baa07c337281d4ee629193b8a67b137c99e5349861a4d229cec543273941fe83f913108624462a3cc02f067d51de9e7833ea8eb0344a1a54738a3e156c28685e88e031f443805471893e2d82399c7330f171e7c3c5472f8fa21cbaa37c46f16f151b60ff8201001e140c0f6546b827a05041bb546983a2519e0b1818ca8cb033ca1a5463809a5164101546183ba11bc0a9545f809201541b9545d80aa150c1b1545b8c6218ac1325459815e02ac010433f86560cfaa2bc50f0036080a981c16b2605106e19b841aa85f047ca175455839a0b9c0ac8180a8a705b405181c8a8a3)) (q (ReplayFast.packedGroup 6 0xb446f482bd057e28b2acfce032b3b56646f2830d06124ee46d7826b05a237a2acdc0330ec15666185830d04be09742839597802607b2acac30d061e564e02481feab23163c2db558f85e61f42ac6c3030c461bd2ac5c1b103720632ac4d589162e0ba4585558985da0bcc5e654ef839e53baac3c7510f5156166518c7d07f2249aac1c98316760bbc58555158bba5452323c6230c8d560604581cb030555fe0db8498aa330284a8c557d823e0532abdc07f07a155e60b7863b092955de05180a5004155d60368067004154f634e953ca95b52b418f557382b2188c16b47d983c21f62ab8c605056155be0eb84ecaadb077c99b556b8bfa045414b55698e5e1ce25aac4af05de2d52ab3d31b004209441565565894e128468b5563a5e61834905556182f205ec7e854918a9a5242aafc12908bd55762fc8612a567057c0c65261a0961fb493083c92565556e07480e5039155669579069076249fa97ad2f524f5555e167814aaaab188424f93e6aaa7254c1fb8cfcaa9f0c2c0b181c8aa9b02c42cb954caa6f058c171552b925632a41fc8c80aa4b34dc4a983f919f9545e2d180b307e12e0608a8b80aa1f18a4a7354d7a9ae254aa74c1632809535e69b83fb19b1531e15a8900a98317542f65497839e4efc34c93930e8e0c7a9e3c15b09424f1a2b1c1cb0d22022ca8745618ac2140c2b1538183961b5c3769380a91f00f40fa548d8c42191a090c121055151c612182b0a8df0aa43008262a79b09149b753bd825211729a0c11f08b948ee19b833509252e062fe829496d70e1c5b54b7d822a17f49ec4b7982d207225b9d48f01852dae3378673092e06e49964b618dde060a39dc6ed0e751c5e39b871696ab056431194e903052d1e08f93a096730c0c39a86b905ae043c12182ac964f056c23d4b138372125a35bc3df07ba14a435b838493271b8438848f3811e20c6367875e8b771abc3ab4097932616ec04b8b7903a7075ca854097812e16ec4c98b7903ae526c2778b810d4a2c9c17493f31625025e5be809711e6264c0e985bb167253145bc40978b76264c04b883107f60fe45a38b7916722d540eb949b279a13bc2758b810d1a1a942348b2716d62d840e7831d0e9e1d14a808b730c42101424f923b08f61fbc9d2815705c22c4a2ddc5bb277a525a2ddc09726822d1c5be93bd11e60fd45aa8b391326074c2dd53bda6822d1c4c9809707f654aa9a0c99309822de2583c30b2a2d2aee01893e10041264e55d899328de2de24c9d553160e4d045a389932a6e2c9c0e68b810d260bd424d85792a0e186c311862116262dcc9bec16f05c54d064c99537164e07345c082f52a9e2de2583cb7d047a2aee5838abb16f2507459c53098c5e530255dcb07012e23cc9848b4715762de2984c4bf16f12c1e479809717022de458388f326122de49a08b7d0d4252f29a0c993291a025c1fc8b552612264ca9b8b27039a53643a7874526fa0f4a984cb79132654dc59381cd29b21d243dc869305ea025ca6b8b07968e2aee1fd8b7d29aa2ce2251c11d029d025ea638b070946025c063823d16fa08cc55d858f04722c9ca6381d317022de426d9309168e51c49de82e916260c2c0b19341031951c60b284b703254c265bc84a304722c9ca3894c6812f2de425194c703a64e9c5aa80c92612025c11c8b27047a2df434c84c12a4a2d1aa63d4c72aa72ce45bc95518d3a5142a76c5050a2217b2a63c9931702531c5a38b81094608e4119823d164e2aec5be82f50d2615e4a7654c7a98e2de2aa7d4d90d261d243dc94d6a98f264c25194c705ea08e459354c7894608e411e94c716f955361a983f0aa970d3c1b655498a3e17b2a9ec4bf09dd54e63e085b4894754e458395391702128ca95cb7d16f2075c350933708de2ce2a94c1d70982542a51cc1d10325128e51c8b270d2623cc0e7953916f2136c0eb9471168e128c2bc8b130616058c9f9818d096e2dcca9e82dd05c6037c33d863504c254ac04b80b32a522d52a38c1d70982064c9f9816516262dcc1749471246154be16693c4947354e451c8b81160f526c5bc4a3984762df41188abb11e6026c1838a392a7207543488b79278a1a9427784c1168e15e4a978b06aa8f0c74aa2c1832a871bb43a7553f813a0302a9cd539170254dc59388f3132654fc5a3808b203a0b9c5898b790d3a18c432993dd2a83148c2f6553faa722e04a9d8b78aa7b169c120553b897e0f5aa9cd537164e264c47981cb29b22de43a487b90d260bd480e808b168e535ca469230960f0b34583553796722de4a9ac6a528a1543e2bc950ea9371a74a4d5533823e117aa98c5210abd549698480a72a4a2aea16cc15905b154be2c793770e2a16daa96c15f02c2008216cc2ef05b154ae0e482a3045d54a62c6837b0b6e4e1c1ee55278f221dc2a92c58f096e130c5b98b812a3615e43b787bb0b6d548e0b193f4aa4319c433c8654aa3f1b3c3db53e3832a4ee432b44a38d3215e431182e92a0e126c25193e2aa3b17fc345551b86f654662c883dcaa2f18d417095158bb21a2a35bc6b70de1544e01680928c7318e417153e3a7c6064aa88c62f096a1952a87c09b0b1e4f0aa6cc2f529b15436340822e85b3188c16c550b8d4213ba3bec4df0ef954263499507863a191ca82c7b90e91539608394e4aa0711ac9c5550182ca5302a7fc37907b9) (q (ReplayFast.packedGroup 6 0xed47568ec31d9a0dfc28d96331dfa0f1c01684272b9a1d9c1a04ec3ac663bbc76185671ded3bbe43383b51e1a3ab2770c40b068a1aa2762c4df09c2592a75bc4df09c214ac2948eb59be251747444e8d89be13846fd945d1d6937f626f84e11c0a517475f4cd381be098a433cec507a658cc777837f0d0e19d426f84dd1e220edc76e85c10b62334c66584051985102626f84e10a5614a46fe945d1d6d0ed61bf8e8d076a3a741e783b1005a0dfc28d962f1dde01ec19784df09ba13847918cbd197e32bc43383410812102c1be87550d521bcc01b83451dc13c8e1d8802d06fe58bc777807b0d0e19d426f8f111e46101499985c119954cce2d88edc9e47159c28d83851e3b4c9c750c75506790ed6746807b0cfa0ed41e78f1d0a3600b47918ea1067a1d7c367809309b613742508cd09d4358bc7508ef69e47109cb114f1d876a58bc26d84dd1d2a11d46684e8dac5e3b0c7628e8d1e1b109c1e384db07aa3302779c6411b7d3a861e5802d06821d543af8759264e1b3c3d98ea09dc314949d98eb69d8f0b549ed4eb98baa037c14082629d4301ec2b3838500f64cca6ffd5a910621f223d0c7cf0f41375e021852f069535ae358876b2c1d1b963c486e49417012c9d9437f9dc2375c779837f2c8a3c74750851d14163b1c1d7963d081610247868d6b1bfe1d5419c4dff9e3a3a8428e8a0b1d8e0ebc2b3832f09be1384993838307b63ae4a2e804b1bfe4ecc0f185250de53c3678e8ea10a3a282c76383af0ace0cbc26f84e100521f0c3aa932707060f6c75c945d1bfe078c01e86a886ff375c5058ec709b613841bf8ce69baf3a84b238dd727723c8a779c4dd09b6342a6d1c3b10681282e26f84dd14163bcc2708da30746007420c4e7dac121d7a6d1ca0b1de61444a074a0b9416368a711c4db1a2d282e0da81bd1c46064c78e8e231e1a5954b1e84dd141639f2b2dc50503d9282e320817b1402101450556559c46390633e86750ca9388eb2a8dd71e3a19f40de8e7d05c6596c71184db09ba131c26583a502e604240808ea1005a571c72082630baa3c8ab2dc67d0cea4ee432956598baa098ab2acf1d2caa3a84b2bc02b01a20cc421596490fd559560ba8e7caca718fc265565189be13746c8564f8baa17bab26c1b5037a064ab1ec6870cea1704b1e564b86ce551ab1ed63d1dc159269e780f688cb11943c6c78d0ead591e21596459e4658bc77956438d921afab20c6990b1a073c1fc963fa9460c7ab1ec1c709b6137c0da84e119de349c1fc8c93129201cc064563b8d320c62a51d4a30e9958e6a828644ac6f1d7c3629360ac6b137c26e80cb01a2033c6cc8d830bbe107ab19c4df09ba55bab18c42b1b5a3664b17c5d3281d55be07084189b230cdc9d24d7b9b2251746bd554780960d72261c69d098655baa7dc4af07f6022c0e5869105ea53ecaa3537d8c764df2a83c6930c42541aae8c51d2ba1534602a94d0a6bf1a6c9af45bb8b7615422a9c51b0c1a082c2a9562daab61ebaa67c1ad299d573603d83b52b9958ae12687232b4958a627f84108eff14dc1af46cb8dbe1b2a393c77f0e4d589e34085c0a6af4d5cb1056238806126cb1156258c5e1242b11c49108ea0ed465f5621878616c42bf561f81764b52b0ec3c301760252b0dc147026a0722b0cc4c702ca1342b0bc165093156be2b385b12b5d583e03d85672c1d585614c8204ac2718c432956118a56523ab07c3b70705583614c8260ac1715e464556098dc603eab03c11f08b158161e4833cac0719e433896018bca194aaffc08105c5557e303955eabfb0d6c1b1804b06ed57ee0b582dca9830a04a604d938772364aafcc47f283157de34b95f58636579c30955f3a9b21ae43a355f1839a551aaf7c0d90b9a1042af6c3af0ace160aaf5c0cf01e957a6005824cabcf1d443eb55e58d2e184c3eb95e38ea20c7aaf0c697063d577e1e287c8abbb1414aedc5110bcd2676185830d061226745c782e717091aee35d875eabb30bbc5e955d586160c34aea55d784ee5662aeac5d504fe097aae9c50d0a0e157aae8c341268e15faae7c2ef17054f0e2bc93c2ab9b11d41c253338126129c99946c380c21b0c2a855cb8ed20e0aae4c5c10481571ead38e038e221b34ad449979c061a2433b85c1132e5654ae2c30f06124e4412055c38ba61ebaae0c0d101f51d9616a8e108de31d9437855bd841e00a4ade55bf80520cf4adec75f0d8a018aaddc709067956e623f8416ab6f14442f455b58d8e0232ad9c30d06120b42ad8c079011d56be1d4857eab5b15a43794e039c06265aad5c56b07051d8e285839e8d5b1d8c356559d98fa0fdc4934e03861a0c3c9fc4dedaa8606026f4c529068d37962248de180960d826d7c2e705ea300a6bcc5d30bcd1ea607585df04c91c7e38f87a8932f56ac6d78d792b3a06cc0dd8ded031a37840ba8de5132e37a41428e029bcb37b4ace830b0612269c16a8de504fe380a4cbcded2b3a19fc1858677132e0aec4ae82d505d23794ad6896c932f37b4ace867f061619dc186899705aa0ba46f289a52b5b09fc32955abab3a0a247014b1585ce2c52ad4c0790125569e16a95a58ad24fb2399c7332ad526564c0897f05d22652ad1c4492811567e2e680d9081d5676acf830b061a56646f28e032b3a2bf46f682d51bc156862e99418ab3f567c1868309012e) (ReplayFast.packedGroup 6 0x35fc6f1803b0a360cb42a38ef3141600bc0688dfd067e1d543af86e30d9e38049ab80389c03357c6a7826f1bdd37f6014803b0a36282c6fe4d8781a209aca1a4d7f8a8e361c779802f0076146c505833f0ebe1b3c37187551bc635241968deb00731c8401c8d7f1c623a0c70785cd1b6935fe068802f1c021734136824d01fa0b540ba8d7e9c0300bc6c18e451c1205d41e495a89b0f378c28d867d037a151c6c383b50056282c068833f0ebe1b8c2918e4d02ea03f4133826d03da38bc00985d505c6098a6fed637067d37be0ba80fc9bc7146cb178d490a8e36641da802b14160cfc3aa93251bde378c72c4df78f0a1f2a6f1d62f050a378c71c8ef71be739d4ad38e1a9bdf151c1da802b0076146c505833f0ebe1b143718df3041e37ba6f9c02b26c237be6b3959b26ae099c73a8e3902ea4d922a5c5230a9537ae13d8de38cfa06f42ea82991aa70b8c12f4d498a8e3bcc5058d531be2146c7028d490b8650d413395409a93282c6f885471a92146c19f875500760cb401c8de31b6a38026bdc4752c5257326a9c4df09ba03440678df71b22379a6a4c02f1de534fe2a3836c9417282c07784df09ba34fca158e050832503c00980190a1a141ca3a81ec9a7f03bc0e184df0d061374a158e05066e4e94a07941b055a1434a084a0b941658bc74a8e1b2c623bdc2b48e90941703bc0da81bd085603446f88ead0a46153cad682850e6607b428685d51cda003c1018e3504da363c0c68235012e05d44ac854d13211cce29186e5850a17b22a7d3572b3639b471a82670b9a384c6c793331d4d149e013936089fb194c2654411803a0e8a01dc5471de600ec72984fc807713f419584111aa61fa43af86e30a8e3bcc01d802701ee151c7798d7b02ea149a2a5c28503d913f626f84e11d69110639984408077034406784fd1d66177c01d452789be13846f7441188223ac42088e6f082237f42a38d7b076a00ac0ba935700763aec1e195c71c2913f626f84dd0196034420f8eb28823137c270945d1bea10442d88e008823138426f945d1be23b1474685471de610c428d802f067e1d5c3578dfd0822140c01c854f0c1a37ac14294aa882310449d9803a89e710ac6d14411941637cc02481c30d06090c20882ad040910466fe840f850a566a01cc52b0a5200e46a98d4904ce566c6fe40398072118402c81c3036a5824077814c80cb0a6413080192c2900e6294852b007237f201dc4df09c2588201cc5290a563a34b1e81411d863adc0148d4904ce34fc29384f309fa13ec269962f0bd63acc31f842b01a20cfc3aa875f0eb21dec37186c50f66103c20880f702b600e42a5857d1e1900e60328063039600ec01c86e5088958f62a38ef300b256b2a3ac2cb0409352675b85290a5658246a48e53885658f46fe4d49ac1214a429584f309be13846a4945d28ca379cb2894751d653526b04802f09e6394c294852b1bfa0cfc3aa872109fa14946f98d4928ca38dc2ea827b04c200641024d49851a0a6471b80cf049534fe26f84e11a92517469f563dac5e3aca6f7ce6f28ba37bab11c7590f6615ea729c5290a56151c72983b51af5588671b945d1bcd394e0e181b51ca603bc0a74eb389be13846fb945d1d6558262a38ef29ca7151c7798e532b5b03bca0d4e539ca614a429593b39bfa4d5e291827f2955394e72981c30d060ab4294852b0a4a506c76294111be5394e2a38d6381de3bca6a9c4df09c2358ca2e8d529bd7137c2708e5328ba37aa6bdc4df09c235ea78bcdcd1b2236e2779c3b51ba735dc9dc8dac9b6b079428c95ac9adf037c13e82630a0e07b2343c17b01250ed61bf93b3076a35bc6da85191b8600b41e486869adf0dfc9d983b51b6a374c6e183cb0ad214640168ef3269910262538d0a876b0dfc1da93b31ade1022748c519005a0f2419e87590f6658847684d6f9d2235bcb19867d037a3a542e68ead1c6a3ae61718eb89d2358cc28c8d6f1c263adc74a81e50ad20cc49ab8e909adf35bc1e4802d0a321a1e19e856900f20f240168686881310246b7d3b91c5510266b7837f2c6658242b48519065600b41e484091e2e170cb118efd084e17349eb8e4905a6037c13e8262ac47148c1448e410bdd58261bf852b0a524ee46fe4f17879200b4195856903ca140437993550d921d54ad484ad0fd510260f2803506fe137427084091e2e148c1448e410bde170c288850107461b2400e9608a7674ecc6ed5609ab5205cc08653b3a7723c9a786c4df09c214ac29493b29e0b1d7c36795b09cc70f6c6eb43418682219e41880928d0f136c26e9608876b219c9dc8f05076a219c343856700f635bc1e48e6306fe146426d84dd1e1a58263af87590d9e1ecc049858302e6594a999c2d52c553c169dc8ecc9cc700b46b7d3b91d591a1e343802d1d4d1a1e3438d6f2c123b2c999807b065e398c3aa875f0d9e00d4782810d02e6024c1d88ea69e0b032c06f86a903ce3912731d333006a4ee40f685171e1a3a9a343c37f027a398c09f8f050c1a3b94343867509b613842e0952500e63292b04c4df09c200fc01e93b39d7651747005333851219f433a84db09ba3c8e329810909953c367668eef87620cf26e3c8310679219e6e18ddb1b8e0dfc1d886870cea136c2e08dcb07a216c466b43b5876a219c6ef4ec389be138429585291b6251746e2486790ce)))) (q (q (ReplayFast.packedGroup 6 0x3aab00c67b0ce6194cb0085e31c29528e34c94a329655cee236938aae730564af857378296054408f847097c7056c0ac8be28c2b1a5c30a831eae6b556c20c5733a5f6328ab98c699063d0a4e2fd82928b6f1a642db572f8f8e52c2b96c1af037e0322b95c5f9087d5ca6199836eae4f5c9c17482f5135d5c9e60582e7142151c6310815b094e11ea607d47104e5285633d86730ca658042f185a09367285417482f51365285650a82e7181d58760ee8673278f11ac99b536f85c65874a3d473b85d64dbc39d93c69ca71cac72953a5836e06fc0419318a4c34e9416bc1a105ad412e83583b725611fb682592610fda0f2c1e39264ae4b0bb45e74615abce1852b91c91b05ee238239bc7372ae507d602181f4ae4319ec33984c50ca95c7e17582ed13915c7624e96b4ae370fdc67d558f8d1e073c161958f2e33579caae571788d6053ab32c67b2de25804a1f4b4788da2d1a075c0eb0839531ea6396651231531ea6382c3057a2372a63d4c7012d5c56b6a845eae270424a0557118cf61a04b65c24f2d960b8245bc8b705e60bd445448b7916e0bc447a570f85da26a2082c10503195a2e33d86812d155c361758bccae17481c80883c923b95c2634b831aae0f270c5eb82ef18bd5c1617489aaae070ba44d457018a760d8ab7fc3b121795bf605483ecadf71a5c62d56f987ea27c2b2fc6972cbd5bde2bc8c2cadeb14ec1ad518384da460ab79cc63138a0bbc5ec56f18bc650c24dac2e505e20bcc4da511b8a56446ab77c2c3174d5bb634b869919515bae60b8c1f08c63052b74cc5b186e0fd461456e7a616025ab72c2f105e62852b71c1cd05e25514b5d56e18bf21f42b6fc2f105e6284ab6ec56d073d5b6e2ea93d2adb3003c00880b4adaf003c08656d5809e0d7ab69c37106ee11b41b156d188da4d02b5cd3192d720082b67c5f92d595b36121936ead9706dc15656c9866a0f3ab63c3372af22272b62c1af055959560ac80f31ca659540be56c38bd64baab23c2572c8d5b0617893c6ad7f57f41b6551baa365af63ba874ead770734178831aad73040c0a54619859618623e8c1cd05ea1f44af39636ad6f055c17045a58a1a14442d256b589b253dc31496a6ad6756343a356b1855a0aac09282028ddf12b437756af849e0b82b56d58d0c460bbcb55c7dd0c895aa626b94950c425a9e3c887a4ad4b14cc2ad56a38a66156270ac59f1c2958de3478612a45348a4b1b921aad43434c21190bcad3f03cc0458fd6ad3b592cb109502a69748049a591d8ad370cdc19984568cbb094c156461984a653c20aec62902ba11ea30ac6190cba1852b4cc16508395a5e17496958c461912b49c0f308695a461e59032acef1174b3b8456ad1f1ebc24c568da9ee549ca8d568b893206dc22f56898c42056c377c6450dde0602b43c52325195a1600e801901695a0e23484f0ad03093c9a4567f82520ac20f0c1e12a7959f608a8442acf7012c1f6567988d24ef2b3bc123083959d6a0c93e4ace751741b856718e5e0a5a803d1d3202640141d79006acdf19049024de38a12378ab36c16f02ce1072b35c129055d59a623f839aaccf1f3c307533ba67655aaa46c1cd05ea1f420ccc7910e91061e0ad8b61291906160c28199030d580633d86732c01599647c82b911c1291e53482bd148d598e9ba82b0acc3011c22f46518972194237bc0550405154637b8550acbf0c6cb2ed5e70c2d595639586eaaca70ebc3e143dd876e0f72b25c46b26811dfe3aa86ab06990256aad841e812317ec30b4003812a000c04840618052018235ec36900961dfa030c0610d7a1f0ab23c16305c159163e787beac7b406c1d79016ac6f0ec4813562da51a4aec1d89076ac53038c130562180960d7ab0ec0e704c116ee2dd833cac2358bcb16534d8a3a4d32220c11508811a1e03c868689e700bc2794eef805a3bbab04c02d2c0957b6012961c8ac70fec2b15417ab2a505a97bc30f25ed3a9e0738ea69b4700b46d1535f86164d7a2a9c52b0aa5573628e95ecab5f1464ad7555783b6555aa8dc0a12a3553de0ae94f6a92b1284a4a47f589421fd29bbc30726ed56ce14195b2ab5b0834b08557385de55caa6cc1cd29b14c2625c9308aa070774a815501897654023f5c32b0fd51fa619587e8a8fb1a7ca3e531789ba4c5aa3ac51b0f85504603c85690439503e06d810ca77b181c9de53cf8a6614d434553b38baa09ec2f653a58bf60a529b2c4b703a53c360b284949d87075c2754ebb80a60d7275bc56d07453ad602781c89d6702842c883e09d4f06f40dd8e91aa2a098a746c4e101520722741c3330a864e12737c4d71a51396617282e7131d394e12282729c2b166c28a4e0f89660e1c5b584ef035a06c424b867b2659381604e83f90b1a0f7a700c1e10d4a13b26fec5d50bcd2de6040848707411fc60ec87f12aea13745bc4deb83aa0c9a6f1d3190295153e21284310a9e3ab26c3c43b2b3d35fe13d82609a930b340a7454fac5e3a5201cc5471de6282c2a780391de6363c07781b5037a39b40c6817512c9153e01c962f1a9219f40da81bd0a8e3bcc9dc8e9501a2153c6b0820f1ca20a146f5818d1b1e38d41708e6d02ea09b470982d512fd00e66f18d7f1b0e00e26f7d3cf01f9361e107851b0a8e3bcc505802f01a20cfc3af86e31b0e3804acd935704ce38c46f78d828073) (q (ReplayFast.packedGroup 6 0x3a6e74d83bb1e1d15661dc85589df7135c64b4ebd81520fc2755c4d509ae3242714c46b1bd3135464d4de58d020f8c22f445188a20f940e44da58a6a17fc28a479b877a36921ffc3bb07fd12c63cd84b09bbb52fc4a44dab805a3c741c04d8d86ce37926a6c69d2ad92a16005808c8eef1364714455d87ca5b522acc3bf1d49119623493aa8703136426a838087ff0f0c6c64347868e3c941e18daa868f0d1c75543fd89b2135c5378a81069e2a121a4c4d909ae37a21a3c3ff1bba135c1a384651e150d1e1ff8ddd005e5fcc1a384d909ae1d543ab86ab0eee0ff42ae8f2106ca0dac1a443478ab23c2c1a38d4d0a423c826a6c4d907fe377401785591e160d1c28b833d0eae1ddc1fe855d8b623c922acc3ff1bba135c232c43108ca1d4a1a3c3ff1bba00bc26a83471e2a10cc19d875b0f3612c40bb8daa868f0ffc6ee94831df6353426c84d509ae5fd43aa87570d561ddc1fe85a71e4a16c47908559068e3af42248c93096632421a3c4d909ae0d1c292855c8ab313542698c6d18de12042718558870301ec1c057f587fe377401797f2a90700bc215833b2906103626a84d701a210321ffc3ff1d553a1607080209c8f11ac6764e2998e2319c6378d718d424e8a1a4cd711d7a00fc1a443ff9b560ffc6b8802d077a136479293b70eaa1d5c992877707fa16c4790949d04fa3a1471495a71c8d0ffe01683bd09b202ec1ff87770eae5fce9db8f248497173412557f1898a195abf7c483083a10642ff9340afdb04dc55d57eb8ace0e12adec03d2b7903fe05080feafd352ac28194deafcf0fe45a857e58066012403a57e3ab3a31ba383c4b50fb102460f8809104261c1c3eb52f980aa5f8a103d2f9040d5f8e2a1835eafc3180c22e57df8a1614142af57ddaa2a097aac0c15b2b01175e2ed85d70d155f6e2ff868b0bb6117a39dc2450e755f662e885cf0d155c660e786972e320c7abebc621093e190aa45cd2b05d2301a72ec0a12915396e72e8e5b03915f562c881f10fb55f4e0ee869d269211ac99e84ed096a03aabe8c6e90e920c5abe4c1cf2f915f3e0e7809d0d3216341fc9484af9b181c235964b02521bdc165966aaf970d3c9d081bf07e15f26a5680c2af8f0d3ca8b47158a9a1a5404d93790e2a4ddabe2c6690b71395672a8d85077a393abe1c415093137fe1e48dfeaf830d6cb7a97bf8a7e1a2a2acd3cf0ab15466ac49518831f4f7c0c757bd884e4b7abddc10702020c3ca2c81c902c25392bdcc4c107ad5ede1fc8b2caa1b5434158579faf3e29fabdac4c11d85595e86d906b25d64b64b2b9280af67013c1ae57b185da0bcc5e957af839e0c72a8ccc2105ca2faa95cd2b925de11d496f40ff8b22546407f8228af5b127c20292da8e3f136418385910e3e08a2bd5d4ad01815ea608e814aaf4f073c30a57a58ba6105abb5d76b25155e8e63b8c8d1242322c60a8a730a9a5902bcfd79f145d5e8603a804500960fc2bcfca7514fa230cac78a5aaf3b0d84027932caf37012c03a574d858e5d32b2ed65d063d5e662b7839aaf2f0b3c6f542d78e961d1c397873505ae0a52bcac67b0cde1702b31c5550aae4e12094c129277a4cf437b9662af27076c9ff5791823a0ac207fc7750e3900e601c837e81f303fc00280f8af1f14dc1b4855ca3130344067918892bb0ba44ae525b8666496abc6ca4d12c20b9c52d572792be29b41778a4a94270ba45095707ae4e5c1ab7dcaa5155e129c4b35645ac8a183a777c51b1ddd582628e9608adb709fcb6d56f18d2a5bea315c62b2de11976300865c8c33180430c56478c6a591ab35c6072cd51bde2a186f69dc30cb477053e3898a4f8abc5c67b0ce614ccbc28652acc3012cb305749ae9232927dfcfbf2f1a5e2c616578d85760b1c5d9578b857e2e3abc4c3d109915e1e9909136af0b17942af5137a26e2e9e5d382bf058e2e325d3cba70576307abc1cca5058e306a92dc53b0a29413e92d902da05a413abc0d7812f060eec1e19004af0740241e491d4af0347c48ef83bd20255dfe9a383389e0b3c1419e577d878e0ee48045749ae923222bbdc2172ef31c043a54a4f949e258a932cc2b17e20b9c4f24a4f949e0b9c52e504fa09e0eac1de9264a09f40e41d3904eaeef0d3c9de5775a87210c421190d4aee7153468a577180925d4abb7c4a51a155db6040848d02e1267e4cf81f112e95dae96f842b21bd077e0ef93a6aeb75d6cbb4c2bb058e2f22bb3c2e717dd14f629e8200ae9705d4ae3513794b629f415e8a408b6f16dcb984f67849e512a7a7d74b14d13ce67b3820b1e9d3cae79c820b1e553efe5458a5d057a290a7acd1371f7e082c7ac5137841e082489b57658a425a92bb1c569004a5d861e4934ca05b1e741e183bb20594fa69da93e928215d7e879820d23995d762db94b0aeb7317415f8b968f8f299c52282bd155916de3e385b6ab5701f4ad55759884a10bc96d4f6380f201ec7b15757884e3ec2baac0d1085650d2ba9c53d04055d468f0842b23f95d3e01f93149e9b3d347d1842b1f615d362a68614ae9729541738968ae93118c6495533aa6611c2b9cc2e72e715cceb998c6e948f291c5585747ae8e083c1049124ae8f47bc10690f6ae8b47bc87b820d1ef55d0e28c851d24f94a961f192a4ae834c640a9573f88463ec2b9ed28d25d6108c970511d807e00f488e40eb8bbe) (ReplayFast.packedGroup 6 0x69433084d70d421a9470784b709ce0fac1f880a9129e350c6278ccb140e5ffc4a54d438cce067c33084d71a82278461382f5063a54149f34d4189ae0fec2bc8f0f1279253e4a78d2f07f6333a273c069068e193c2f584e708a2174c289850d0cee19cc33784d3300e4cb424383950392014c1b09319021601c4142815088a301a41a385d30ce619bc33884d307ce601c9968487070e4f94037c64f0cee138c03784d087cf5fec1f8406f83a21142034c34707ce37e471480690ba601bcbfe834f191101be6fc83e709aa342c1a380690ba638a46fc83e700de047c6f2406f8b9e175426997d926d235046a18bfd05aa3512034ce291bf23a047558e8b00d23854a418393070e145430193092afd01a66fc83e7068e3a04714851f2746344c77a838719820fec4a08c8901520d3c1b883f100d201bcc0f4ef587525a2a745ce291bf20f9c1a38e8b0a3e552c6444e8b9c523a0475584d31d153aae19b833506663c92745ce153026602c790851507264cb40e2981d0d153a066fc83e72fe538a66fc83e7297d37e626b83e71bf251446424df988d64cdc0d781b1296e50849d58df9297a126c1f384d5139e321c60a8e0f096a31a47458c8e9bf352f41f384d508d655b449f8e0f125e0ea423f8921069e115a6eccc4b058e2a7a2e8c2cf2789156615e87d087cf15641f384d70ba2383ca28982318d517462ac83e728a23aaa2acc3e709aa135c68f85591e1638a22acc3e709ae156469584d51a3e0d1c2e8851f2746349c603879b1991301e1c383d08ba3126c6fc83470ab217ac1f384d71a56135468f86670bce17442e98dd919920e1ca5d84bb093253cc5778a050372301c5cd82ef1a4e4f9c3f187dd0c321cbc9c98bc524da2a826ecc4d707ce15646958d4b3036165c693879b8af21e6a2acc4d509ae0f9c68f8efb0972332482784d707ce135468f83471df612e466485590a3e4e8c77a8d268ab3135426b83e71a3e0d1c77d84870972332425e8a050c5e37646ba94c105c2301c2ac8b6705d639ac1dd8e808ab3135426b8d1f072618bc4498559068d376626a84d707ce347c1c983471df612e466484bd140a18bc44980f316ce15662f196010a2a135426b8d1f09a6352c2ac93cf0a7e17041f88d2701520fec4a44d759bb20f0c6ba4efb89aa135c68f862f0ca939be0b78efa9bf337e41f38e6e9d3f3a7c9d0c7e71dff1d4418e4ef589ae37761fd8ddd19253a9677a842b1d493bee31d82e09d3f191424d84a91c5333241c383d29bf351441f38efa978f135426b8d2287cf135471481b107ce2f1c6fc933708d2327a6fcc4d51a652f1e1f38e29037e06c41a3866b09aa067c3308e9f19360d3c7788bc708c24e8422b85cf06da56842f385ed0a8e053ca3e82b3305a314a5e3c4d51c520f9c74f8c9b069e02cc57881c5036206e4269846d285e4ef41038bc71bf207c45524ef18a3e11b41b64e9f9c5206c49e343e79c5206c49e38eff1c520714269834707ce5f64984981d07d60cd4c14844b1de23a7cc054ef19c520f9c77f93093052112cc0e83eb0726180c1a38ef10a3e0db2c16c31f3057579c308582987ce38a477f9309303a0fac1c983350c06071426983472fb202a422b846d068e145428f85c1304f31bc49383fb1945607633c8453300d4c260e281bf09a61a2c98483e5069e0ea4637530988be122c1f54eff9c520714269834707ce5f640dc930930320d1a1f4c7b126a10f9e71483e707a21a0471481bf07d211741f3846b075211b46374e299dfe11b4c13981d1c5260acc14932cb05738a4c0e9827305631bc1f183d0b0570fb4c14c38718dd609e714811f304e0fb41f88de508fe3c2ac13ce291dfe113cc1383e30751609e2ac932cb04b06bc0c6582387fe1e6ac10c8c907f62aaac0fc395066a4c7401084131bc9156626985591a961a2c2428e9ab03b11ac77f4d4b9a8e0eec6a5479b8f363a92c0dc34709a65f64c0cc5230bcd38a677f846d1c523bfac0bc51f0bcd55fe2cf835907e13bfe1a38eff0d0255fcc04c5d327c955fe340969b068e148c70a4eff9dfe13541f8834f289e326a781cea51e0610c42118dd928323bd277fd57f265a0e1c1f8834f1d3e0fc41ac932d07260cd41a384d31de21454c0485cf0382116a778c3350ba6145274fc3470a3e17047878ef11d3e16c4a278ca29de30d1c787851f07761ddc63785b109d23bfc23f84231de13c3e7528f03084610b477a847f1e1d55fe764957eb02b0eec2d88e9eaaff0d1cabf85d30d025a6c70a4ec98a460d1a1d4c3a91d920e9c752557f8d0255fc22b58099e421a2c99685ff30113a2e0d286612ffd0ea61d483bb1d155f2e33986712f95604e28683593015582e647960b18d1604633983eab01f0d3c5a3868107d560360b48020a7fb1364269815327fa06cc49d87e107f633eabfbc38d2fed602e70a83eb07e20e4c0df97e10a2955fe33d83e32afe116ac04c3930a29601e0dc83e50931115e22c8457037e1a041f8580583ba13c2aa1d5430635600e34e944eb0030d442cf83f0afff0bd404595f0affb0fac1f686812ff706fc22f57f983721262bfbc4b907995fd6317849896270fac1f6867b162553ce0b794f2afe71354685568b87a23302a5fc4d71a05520e1f5932d08920d640dc8f2109313c96b4583ea9e4318cc31b85149e2b165c9964f0b8ab2))) (q (ReplayFast.packedGroup 6 0x1ddc335835507fe0d9435e811f10fe135467a84d30ba6114c28a95490bce5fdc65a93fd050e05340d9943c87ff19ac26b84d900d233bc3bb83571d9221fc26a8cf5068e0ffc0d681b702da104c27385ed00e2042cabe44138ba6173c236845a87ff13640348ec909aa33d443f84d719de19ac3bb83551e420d1c209849507fe12e42f385cf0f3711b49f243ff9d9201a426c84d519ea21fc26b8cef0cd61ddc1aa8f210826126424a83ff0022339c1d4834709a2193c3cd441389b201a46738ec909aa33d443f84d719de19ac3bb83551e420ea44f883470ba614542098497071a32d42558e9a88270d1c76485d30bce136403484d519ea11fc25c902d19690ffe26c806909ae33bc3358777082611241ff837688270d1c03484d909aa33d426b8cef10fe3b24335877706ae0d5479083a913e2199c0d2819f0cc2104cc118cb48f3713640348cb50eee135467a96dd0b82139c54f8cfa8827126424a8ce710fe12e41c78cff1bfa4c7401080ed01de1bbc17082ef17f10ffe764806909b2135467a887f09ae33bc335877706aa3c841ab834709a601cc49d83ff0ba6104c22985e70bda145401097f7073232d424b83fb0c9e33ec6a596650d150ffe3bb866b09ae13640348cef08da339c76484d519ea21fc1aa8f21068e125424c93e50b9e179c25c8f0f07fe32d20b6c16d30191dde26c806918f919ae03484d918fa01a426c84d719de0d1c33585cf2da1139e26b84d909cd19ae03484d909ae33bc236806909b23b2426b8cef068e19ac0cf866106da4ef42a38bb7152233f42f385ed057e1844a3e87d72bc630da1d4c3a90a1a1e6a1d4c3a90eee13640348ec910fe135c67783470a2a25362e985cf27c90ea603484d909aa33d41d484bd1d92576c1a3479b89b201a41a384d519ea0ea425e8ec90bcd1dde26c806909aa33d41d484bb196a1ddcace92fb047a33ea3bbc4d900d2135c273c46d19dd114608f83e783a205321d4c06909b20f5c7858cb480df2d84322406980d2253403783e72f960ea41a384510a3e1e6c037806907ce5f2c2d384e70ce20e1c3bb8f0b08fe4f923cdc06f08a20d1c28f806907ce5f2c4a684e719461e6c1c38c6f302a3c3c644479b80de253403483e72f960ea61d483d118dd114603780690ce20f9cb4d97cb129a139c2288673302628143cd851507264cb405498268f3701a4228879b068d281603484e708a20d1c5b5894f8c9e179a3cdc69b0bcd0f9e4a684d709ce01bc6038cc90752340c1ff8f0e80df2534273845100d219cc33783470cd6135c230806f16d60e1ca80864f0bd60fac996894b0bce06c40df80ad0892568c2818a051a5234ac3d78d8d0026378caab82b30fa23132037c94d00de01a433884d719922d1c637406f868e01a44a684e709a6135c1f3869b0bd60ea4785847f090e134403781091a0635d41ff8ea487cf0d1c034894d09ce134c26b8f0b0c9e58641d4847f00de349c3cd8d2a80df19cc338806f07cd2536034894d09c63c2c273894d08d6383c26b846f18d525362738e0f00d21a9434e8451068e199c0cf866109ae253c4a68a07184e333ca66849b096e179c4f0851f05ea31ac1fecbad06da0b1c1fe4a07929e139c03486a50d3a1a84228834709ae179c28f83a91e1612dc5038d091a5e2a7ec0a8f0e940f3c2c23f8667034a067c33084d7153e3c3c2bc83bb140e313c7498e9705ea10943774a9f89ae3214682837700e635024a6c94f09ce383c034869d0d4219cc26b8d2d1a6233341fd8579129a0fbc7878d06929f139c70780690d3a1a84be5894f191a32a46398cad140715e478783a8929f253c034869d09ce19c4be58e0f0d4a199c0cf8661299a4f9424d84b708fe0ea44e58c1118ea0bd45d6494f80d2139c338969b0cee134c159811f03ba5334a8193e5029e104c24197ed015a1df2273c069153e1a9450184e708a2135426b8dd90566253a54fc4d500d2326c26a84d71a3e19c45a34a0389ce114403483470cd613540cf866109ae280c68f8c9b069e5f2c23086131de21f5c2f38751063e1a7c6294a0389ce135c03486a109aa2f1c69086a518962f0c1a38a030a3e3c6c2a68a9e978f01a435084d5178e327423497ca978f11ac03486a509ce114426a97cb18322f0c7818c86978719ac0cf86610b6260b2501c0690d3a11442f38346929f19c4235811f03ba59d40a744e780d22f1c33884d5168e327a228c069068e175422884e70d3a1a944a7846108d619c433584d5033e198426b8d251896348c50195f509ae13545e18c4a929f01a427386a50d3a11441a385d50ce2199c26a819f0cc2135c4a78d251896348ca66849b14062eb45e1c2b3057a53c45e14a0389aa135c17a82e914064bfc6024bad8c8a5414b84494f80d20d1c2e9867127c9139e22884d500d219c433983470ba6135c68f83e7069e37a2228c4e708a23c2a273c4e700d219bc33983470ba6252c1c38451092a06e41f884d719920d3c63744e780d219bc33983470ba6252c1c384511e1a12540d6869d0d4a13ac2f584611e1611ac33584d7199e33344f08c270ab218645d6445180d20d1c327866f0ce6174c4a583870cce067c33084d708a2139c66484d1129e3774693494f9a56253c68144e780d2138c273494f8d4617ac626964729163a7a4a5c3eb300e4cb2273c45100d20d1c327849b0ce6) (q (ReplayFast.packedGroup 6 0x214600d801500ea214423783331deb1d941b64ef18b460ccc19a80b307e53b761e6886e9d930f344364eab82ca48ea754c4a9093a2272753c3352d921fb44344ea58b2e0faa32cc0b30cb120d641a955f11053a8e31094950d1e1e3cb554e9f8bb6105a74ec1d12a9d2c5617a8994936b26544da8b149d3712b44f1448b8d16122c6954e97a146477421591f889e311ac2784e9383e243ea745c16b01053a16526827114fd3a0623593aa9cf3433c21592c2981b3c641e48da0942711fc26549b1ade6284c4d882f51819284e1738a129cef1414adb4e6b89724ce2734c5d30839367e0568d9e9cb7491485b84312439394e18780ab010207225eec2f717b9048e091845a9c9f1a7cb094e47a1c210c49754a03940641aa71dc3bd005a0cf2719c3c31fb5285e50b9073142e416450b83bb206d38a61b1850b0745387e27f824c9c3b5dfc2c04e119c22387414291ff0862428a70ed0df08624ba2708c28305124822701c727049937f61fb8c369bf30fdc5484de9805e0cf26f2c0a901460e7a6f1c02d1bb3146c29585ba9b9f37646e74ddd91820af445e4dd9874e0ec482a4dcfa5420ef48244dc185aa57a410f4d9f872e4cb26cdc5972e01363629c858495ff0afc57f4d8b87f656426bac40327c9161608e85849a9751dc07c4d478c0e59fa6a2c47f01d5350e70195a49a83076cbd44b8185da09149e6956917011c96392945c9a6314849d74d2f87920f0c8c34d2d8ade12141d04d2b8bae1072693c4852f31349624381890991348e2e98d2188fe107268fc619059660641454d058cf251ea67dc4630c2d33e617b864a8edb160c3b693da99ef05641778182830f129c0c349a780e622ea4cac995136a5c7c4d34cf381a63c047848cf32baa38ea67ac28f1cb533ce6cd802d079238747848cf31cee05d49dc8dce99e7571c73b4cf18a42099c0f64ced8a221072667c74f0eea0fe42c6809d29fe0f4a665c24522f932ee26f951c997354541324cb38d224f0a658c3f92eb911561158202833b11541b140c580623a1205fc0bf033a031263dc6950e961d343e787c12f8a185a602c1b3038205325e3c1b705c12f0e349815b094e57c25b9c09d16e638125dbc49b0fb12ed631893c084e30bb413847318e061cc25c1c481082d2dae852842b23bd2d86ba890a6964f167c6f04abd957a41dc81d83bb20b92bf6075955e95871a4c34b8ce0877f0f041df9038849703641254abd953e0ef41e492d4953f4a341e19272942f285c1de83c925a1285e94483c324dd281e3409771055d23ce1dd88f280070ef40014a058a3a146c9794a038846418a001cdc7000527ce8ec91f50856427a4b8d39907860eec819494d8a1614142ad47658a1e14242ad4725a67a4c4a189d3bd0dee59aa17fc2c305e609ca111d52d0319035e1348afc81a725c4719894d1a8e265c18582ff061a0c244f98e4f051e362c3b28e691d4638445c182692b4e0c4c18a822504461c3c39282470492035c06985cb0b8e4f624f9c9f3050a3aa24f9d5b31b8225c4719830b036606ec3b28e69031a362c13689ef82ea25fa4a6c9ef129a575c719494d93de39a4ad98dc1061606cc0dd830f0eca25346c549ef93de25c471987658eca39a24f7ce4f06160c341878309157a2b0c15d8a1693db00ac0ba809292e35754754494f85de2f3a4a6c18d02ea25c2479c7f3077a0ee483747878062503c0c493428eef1ddc86c927f08564b5a3bbd6a10862109493b4739823a0c34345932105620b2c16d8ea68e5315a42c14667aa3e56a2330cf111b3e3b7474e83bb005a4edc3af86cf0cc23b7474e802d276e1d643d9851d0cce387a335c1e500f21aa2273c4e70eb1199e74e8d9f1dba0ef426d84e11e220f5c9a883f919691986ad88e1e89cf1ecc9a844d391e61f0a24ad095085646c2209c16901d909c615c82450c46104c394827088271cb439a926087ff0914ab980f31ca61ce21fec6f701664be20c8c16503ae12dc0c84355893e1fba0d2c4a1164d067e3c8878680d313640d2806909aa067c1aa84d71c8d06961aa819f08d60d540d284b300d21f6426b84d91866338ca9d97b919e627b417a84ad1cf10ea629b835a868f1a74a5e41a586aa067c23584d709b201a4c118cb0833f0d549d580690cce136426a81a5033e198426b834719da30d463d83a909360ffc67c8cf719ca0ff426089ef05ea1bbc5d680ef0566047ca1343fd80d2136426a83fc87ff0d5403484d909aa12fc1fed82319650ea6a668354868f0d540ee8413068e0ea428f835507fe4eac034866709b2067c33084eb093612ccc118c231976319c65c82f507f9104e1aa84d307fe01a426c84d713da27344fa841309d65a0c25989f313d6280c4ee441383ba0d521d4c35509a60ffc9d58069068e199c26c819f0cc2135c1d48413186612544f644d3896e3b0a24accf319c612b417a85eb19e218645d682bd1769104e4a6834687530d541a381dd07510ffe34e84b509d10ea699b894f09d50d56034834709b2135426b8cf519de21fc335877706ae0ffc35e8365023e104c22d85cf2a920d540b6810b27bd0d5626c8069068e3b241d4877709ae33bc335835507fe0d944f8811f0826116c2e785e72a9251f461b887f1b4a339c26a8cf51e4212641c68f0f27ea32d41dd8bf905ce39aa209c4d709b201a467783471d92) (ReplayFast.packedGroup 6 0xfac43c480990e60ccc19b88348f3b21a431484d506060ccc19a87a30dea5ad43a287bb10f2539c77896fd104a20043ce8d8a834b21cc34a849b0036209ca4d88030c5213541818333066a0cdc0d2880f101221843d196b50e8a20443f797fd1025218619983350b0e16341f58810834b006c4018873066a413c413862909aa0c0c0d2885f8d2a0ccc19b93c30f4617e42fd909510d506963a29301034920de2c696b4904f0cd4413480380360cd44018827897e0f32401c335209e21b200dc89923ea006c437880310e61a5c8ff887f1962164411a8826900721bc442849d108e212441391ff10fe5a3445388608037227c00d88991e360c0c4398333066e1354314889b110a200c3d1874510be20dcaaf8893080a380242fc4d51e36200c439889b0f461e2c44283851966224c780885e9c0306941d28f1d2d9132ce202967c906b17e42fd8834803721bc44f8f1b060621cc1c2889909aa18a444d888510061e9424e87910fde217c449846d003532c6181887311365c744424873a3ea41bc439488386660cdc2fc8882847f08fc42448a7a3fe3c3244dc333066e17e42fd909e912353cc42248838bf64bea404c333066e17e42fd880889870b74a3d81ad0cde0c9a1c2c461070a130a430c23f1009130e2618461299a32cc44188611026130c23085130a120cd419b88931c02077427688490d1a19bc34e81cd0922225c2f3889105ea12b4bac968890c3130c2308ef511362184a66888491431634658486190c2130c2898509066e118c91d88a1283a179a44dc86109863aac2898509066e04242f68ea708c6228444d941d2f5a229a77ac4c308c2144c28483371106224c42d941d2f72535444b85e7207d2186430846310b12f0e17a8bc29bdb478421191fc868b17341a2478d83a206343b2c1b7029d17be2c383ea88cf119c3c6833a898737b4261876523ea17bc43447658986118c8fa85ef10e5130e230838510b611841c2888329aa1d9426188129bdb11846598385112532ce6f688a0912b53cc421481b8d3216e2401c58d0b1e21fc77888268eef027404d93988bdf0ccc19b87770bde200c1db881b20611dde19983370eee3bd41d890610876410240dc43b2055200e1998335066e206a2f7c3c9075e17ba3bbc333066e49dc21d92568bdf0ccc19a8337207a10ec82344c388c2130c44b84c110d60cdc44a85790eee5cf408485ee8ecb0ccc19a94d5112a1d9440191f510d632cc43d905fb0225142659c3f90396022c2c6809d1966030444b86d123f21dbc448837b29a51d961998764a0930ec4915503f912a21ac2bc973c9fa348f4211921c9e3b205c262886e9deb0ccc19a8337255210ec9474ee18666535477a4ded88c622126e7c7472e61206e92e843b24a51fde6f697ae8ecb01cc1b7450f839a056c0c044f98c421a4c322438586660cdcb034329837a1a2a00dc337003649d419a925f0a1200540f68267065209fc90a918b0b9a0d148ae4329a502006e19a832924460cd4194881b2562103c8f28337254e1d94016801b0a12143c00a81ed2772099c13f90c1279a467c068817501fa1b6c390824b051a0a3c1029120868b036416a824d0e464f6a194c76500f60ec4016881b06520ccc19b838509ea13e428e851b25d64a6c96b92e7293a4ee413f8777068a46d21c2c76507620ccc19a83d11fa20e1494d92c707b638ec43287551de21aac6eb9457225d0e163b283b1005a0e1478e960e870b0ccc6e792910ace1d941d887f700f600b419e88530eaa4c9c1c28ee11e0221aa6e7c76500f60ec40168dcf1c761d7c3ac86cf0f66023c1fc9352a0670f6c6e7cdcf1c753f460168333066e4a5496b92bd07b64edc6e7c7672c1d280e0b182dc8ecb0cdc819905f0eca4ee47e8842b066a373c1e888688ecb4f648339033066e280c19a9049066640fc3b2905523fe0f6c43c53d98a1200540f683372066417c835851b04ce4ee4baa8fd087d34c941f45301a3f2217425f9300962b08ec42449b5962a26d27cdd5591f36497c1db90328bdf144c28485ee9d934eac265438388ea3b221a2c0d906761d54993877b0d520e0c1a2959ea79b0cd419b92a7085643027cdc3af1f35444e01695b10a3a371a7cdc3c920912f1e12782ab055219e45e3481b90365ca419a83d11b9e214a40dd3cd2e523e6c40d911323b2083c9ec927ca227206c284850f0596507c2af9113041a49f29ecc5090a1e157a9e6c509002a07b29e3c51d2ca54f0e2c7858d2733208c7788864a6d314742bf93470f8507d629781f4a673436c21592d8a61319e432952fb9072557c44b52a189723c3a930c335066e5fd291dc4612ee942168b3842b21090f3e26083ce90930cd4424485d823e21728ffc333066a3a92423c233108d3c2e78588a2a3f312d478751f5866a0f42424c3d1209e21228d8c695013a0fe42c6854d290943660ed82cd27fd2176199833708d6116241dc335066e20eca79885ca13f20dcaaf8892a12b557c419506f866a413a792c1ad064d3c6e4508695113d3c460ea93fe908f08c442348099012557c4094f0f866a0cdcb124f0d87ee21fa785c817094e2262784c817095a22123cfd4d32a4e1e7a67bc08b19ed211e11a88468ddf03cc3774f03896e3aaa780c333066e214608f846d08b1211e42888468c8f0bbc3234847908e3bee199876506e1))))) (q (q (q (ReplayFast.packedGroup 6 0x50e491d9338902b1a4cb1c831890270bcc4f44811841a50b2407c02926991086216842124f1203625084ad1a69202e1778b289013103c0a64805a03a48c40bb90ae900307340e5891489271264249862f09a11ff600a81bf015a02c40a980c5029d184e30982f305e22802309cb6305ea26222f7c6992c7d144ea67818c8a1317f465943cf85c609921c2c27d2f510e0e05d817e866b0c040ad95f283af0b0cb8c401583ae0054413906f066a214a1aac5fb057258da19bc4050667110c0d09480802b00540ebd1f520de21ba00ac85d0666075c28985090bce005419b83350c264b0a199c885066a21620ebd06f03ae47d443441d7802a0ccc0eb885d0c260cd62378ee083af0d540eb8015066a0cdc2f7433386aa075c00a8335066e17bc43983830d1e0ccc28985090bce0cdc94b83cf07b63be41c292d903ae005419a885d08de20ec42a880d10b60fac2fc85872d510e0e19985130a12179c19b9297079e0f6c1aa81d7002a0cd4422886329e6132c199833520be22021aac1d706aa144c28485e710021ff419b838325b51ff600a8335066e3c2c784889087070d540eb83cf0a2614242f3838307b6200400a8385066a0cdc21392e5100a202441f94f30ff9202619b9437070a4b9409f91ff1df520161998335066e11c4bfe88549003144c28485e7002a0e1419b885d1002109c972846f10c620ecbd6885a90030e1419b92db25b211bc43184ad10190e0e19983371011075e1aa83cf0a2614242f38333066a0cdc1c1880103ae13bc33983eb100a0f6c404d297084e4a72402c01527e620fa400d06f07060cd476e47fd8ffa101443e4475ac86017a1c1c38323ea11d23fec87b1e02215223ac5130a12179c83784c710da11d4202880088eb41bc1c2833725b2138ca288852870741bc00a8335066e20121aad06f002a0cd419b8355070620141c183550a2614242f3906f06660cd419b925924f211d420287fd10ca5ff443547fd8a2614242f3833724f20d541c183350666496423a8405098221fc1998335066e5ff44494475a0de21b4260889887070d541e785130a12179c8378335066e3aac943838324f10d561e785130a12179c1aa87fd10120cdc943927908ea205425696c69013144c28485e7002a2114420849f250d1ff628985090bce00541998335066e53cc5899259107d0d5628985090bce0cdc93c8015066a0cdc1aa85ef912a132a1aac3850a2614242f39281002a21742f7840506a917be1c2928108de216a1e7c5130a12179c19a92670a2614242f3906f002a0cd419b85ef2556109c1e787fd100b12eca79883c8ffb144c28485e7066e0cd49558427079e0e1495885ef20de1ff4260886d10a61014234886a8ffb144c28485e7066a0cdc9558427079e1dde1e884c68bdf17bc28985090bce00541c28335066e4aac9588427079e132c42e846f0c27216c202883a8bdf144c28485e720de005419a833729e62114405883d095a4ad42598842879f0cd495a435588de20ea11fc5fb057a184a00fc6312861006eb16943b24ce0edc81d4015a0de21cc00f868f0c46144c28480150bce0c0c1c28333066e17bc00d8f03047e21a443684d5079e557c43585f92f5a10141aa92d90f261d1427187cf10be1e8c30788710b0e151c2e043cf847e21a400f85ef003621cc1c28f0310da20cc2fd83cf100108fe2f7823f003717bc00f877710920ba400d85130a1200542f38385248a11bc406477780361a94a28880c8bdf47d443743cf9966067c1aa401f8036005440c801f0ffa21d211fc335079d007e00a8333066e007caaf889709ae006c40c877710e6220c4478303066a2014407889d0fde228c3a2823f114a1a5440487a30bde2202407c0150036206478188a2900b126c7558ea8803f006c00a8819111e228c781880510ea3aa400a801b1032228c781889d10e60c0c44787771072007c440880510ea075c441838529ee1e4c3c48cb3112e2024452968310c520261818695106d201600a801b10321ff6bdc88a2803f1354441838506660cd419b8ef123fe20a4452801f0d2a1e8c3c58cb32ffa225a3bbc335066e186c314961711391646173831c803f16442c7888123fe229200dd1f5002a006c311906f10e9006e00a801f003508fea6a8862803f007c25784ab111d007e43a84ad10d1006e00a887306660cdc83788750d1e0bbc32287dd0fce4e4c3a894d9108e2124411823904761ff4438881d0eee4f0c9bb9095002a21cc43a886b0d1e135cb67401590e60e1400d91f9002a007c11f823d047221240e682e7058e226c44f88038a9a597a11fc01b23f2208200fc01b066e4c5c8fc8816802b006c19b931723f2205c00d92a123f221bc00d91f910e6005434b8b151e35005600d8f0f093649840ab91f9002a21240e682e7003e03bc3fb8804803f0b9c11f801b23f2201419b808b2845005611f801b002a0cdc98b91f90a26007c284947d0bda0434402947d2d3e20ba11fc01b23f222120d2c5f92d4e1fba00dc01b0d3a52f400d949b104e200c439849b034a08fc8378871101e2c540e682e70f3a200642e886a8f3b1a5c3f78eff0f3108fe0d2849b0036209c401862909aa0c0c439888710d220248ff887929ee1d1411a88250b225a343d183f70d2e08fc40041a58936006c413880310e60ccc19a8695034a20243ce85870b1a) (ReplayFast.packedGroup 6 0x3f40b997889b0700bc40484090cc219f433a84db036a06f426e818d0ca635cc26687e9074a1d7c37186cf1b0605d407e800b13d9360e01788092b8239d227ec1b5037a063427e4d519aa206d484f81bd031a0a1427ec4090cc219f433a84db09ba13f26a8c521213e19f40de81ed001e004c1718d511aef536c6acc235288135460da81bd031a1024330867d0cea136c26e84fd03861a0cb2c82b11c99218e28685ec90132024431962f2ca23922431cd511012218c7248e391c62103c6ac8d51213e20246dc80271c6a10ac6c181751c1237fc72248639aa2427c133867d037a13742708d7705c636f4a4e852103da448400780110026443c13196591d7e14446ef8efd1b5a38ac6b98ead065a00fc1d180d102ea19ac76686c710c536f633e81bd05c635dc6df8ef3005605d4717837f1aa2427c6de8efd1c5635cc756942b066203440f28079207a52843f44e2f9aa2427c2078e2b1d5a50ac6ff8f269b7f19f40de82e31b5a36f613385231dd113ce28d84f29aef3a1c29182670cfa06f41718ee89aa34574733915d101238bc2ea82670d06070c6a8803903de0abc6bb825e9aa3070c0da8d51208e053a6bbc67d037a0b8a6a8d15d101238bc33e81bd1d7120268ae8dbf04da354440493b91b7935466ef918b1ac520267798809029205048198d511b8a376c01f8dc31b9614741dd9315017635da404cef3038606d469888089c9b17b428682d104764e0a6dfd15d04ce36fc7268e870812198429180ef09b606d40de84dd09c207b4008818d0e66132428894eaa31734c47334dbf9b7e462c6b18dbea31745746988e4ca2bb462c9dc915d04d609a46df515d84ce457429081ed0026462c33e81bd05c659649dc8e3104de36e28c5d15d04ce4fec6ef826f1d0d4576779826f22ba00e4743515d9de609bc7438ef304d609bc13381ef056638c46a9c68303860abc33e81bd0baa354a6bdd3270ef635ea890d121005e00a46a851219b86009c6b0510f89be1384860c53706c5427e6988d62a12b142ca6f4d4b805e352a837c43b26c5417e05d84d2a067137c27083650751364626f84dd1c8a364477b47e38fc6276a720d03319cd1026204849b1c81388eade94748bfb0ed46cc44098bfa417c2048e22a0bf136c26e880d20be127c508505f89ba136c4068a08881317f426d89fb09b613742045047838606d4a22836b0295410626f84dd0196034420c8efc9c6f38e421d8e368bfb126cb2642d78bfa0ad412282d7063540fe6688cdb093e330281ec03d007e00ea414c2af05620b2c1314645895a19123f1d703136d0cde3f287450fc61e2419b42c98bfa59f20d7c2c910525b2c156866f035d40ce1fc8d12a0631bdc9de502ba64a1c846e04f258a3e593a780d36729e5194631786509d6b129c7804cf7839612bc67b47698ed24d8a593c6a529710fbe6d5814c83bf014c75a40a983be0fbc05496fd0ce60d9cab640a98152077c1f78b2707d93c8604593809e3b05bc31d96ae9e3705bc31d957908360b82787c1d10f4e0632786c0b100413c2e0fb950c89470b2c25148618c462182784c5d31e0759b4a024f0182b652040cc948c9dff1bdc99892f89df70fe446440018002002407d4ef9836201149c546f18de20d2a77ac5390a6e015c0104ef18c5e194a325c1010c953ba6acb9658942b009c031483b8a765efa23bc83b0a11067eb95819f08ed005600a8a14818b00540624ee3802a3c826d2c0151b4905b600a816c844700541114ee1802a54b276fc0152f753b7600a94f49db70054b314ed5802a5d02767c01527493b0600a96649d5f0054b5c4e15802a38523f8c0150fe13aae00a95749d530054abb4ea7802a559a747c01529c9168600a85a09577005455d4e73802a518a70bc015287d380600a93849b93005498d4dab802a4c626cfc0152639008600a80208a2b005428a4d9583ba53126c5d7cb28a135061db83c9221d34d607781570301332e2a68c7a8de717d43794cb38a3a4c5243ac87507a10ca60dd83289963073c18f483d8d2620f241bc2f5106d206e2c7881a9707147481949b5862226d258ac3b11b55067629f819c9627176c5c148a7859a35020b4c1692f8522962cd8d9e914701a46e448a180d23a3a44fc0691dbd22760348eda913701a46ca489980d23b8a44bc0691d8122560348ece912701a4774489180d23aba447c0691da9221e00a9458910b0ae4b2a4883894e5a22440c6932d2d21fe2e9961090fb12acbb7487b85ca5c7a082c15f020921e60e696c090eb0f5c25d83a28af714742bd4873a31e34bc7fa46d181524cb232fc1cf0da21b549c9874d0fb6197c18f4871a8fa0902278c1dd09e121be34e951090db01a470b486b85ca0ad4665486980d239ca432c5f90de9218e1d8802d2b5106be0d7832690c30564377485f89661f6242ec54d0b71216e34d85c090b30274be44855839e5cc2429d5390fa52126163854d0bdd211e25087ee908b12cc1d14843837e08ba420c2b105a120fe0e788a0907b0ba4bd7483b833e1fba1bdc37b0f3d20e625994bc87d30fa4a084837894e13e241ac59d045d20ce16785ea905f1a5cbe4464b802a0764083957701911926325865b0c9120a633c86711e4a0b82413c5a32db92096a238a96904710cc21591f6904316645034819805e206240ec02f01a22066b24833e902f)) (q (ReplayFast.packedGroup 6 0x3a2612a80209d0f07443be4e7d8a5216ea73ad31306e139b655d85148b77146c2dd4e67828604c40e34e5780263862361c03d0a561b0a729c133028a071a728d01b20320f6c80e4e4d9dc2071a724c0df004101be0ad862100dd3916022967a9c7b0e440414e399dc637ea71bcdab269d23ee47d892b057a242271ac081038d190632092d49c63099c1304e2f810201fc3bd4c1398260fe460e4dd38bf6374a715d5b10cd61b1a70dc2cb1c2538662a982609c274c8429a855e9c1316f4b514dfb8ade0e8a247c48f065137d66e5855f0a6a1ce23b6c5690ed91e5e0f8869305765dec18f465f8cbe1e5a6bdc0d102ee00ac6bd86db01f937ce0b6838f010537c606381c69bcf05ac6efc1670041376e04083a09ba707c415f933a8cbf0aec0f8865e9ba33aa40644dcd836253e26e5c30d023a071a6e2d37d01d5370e081810b110d36fe7c980bb246d029e0ec80a7038d36f675e97a09b730e4c31b97f907e536c61659712835f093c0d744ed8d3a12d42764dad8d3a12fc2764da7895a4fc2324c4ad0c9136660ee811f2e2d365e2d08d91910e08ba028c051009a071a6c7c1b9272e479c2cd83f09b0f00a41de905e942b00fc1078a149b073d1cb35841a86630c3c1868331132d35ce86e90d5084e42fa515c1d528cd077e51f8a2b012e0af451640398072077a41dc0391075359e01c97dc9acb00e4729448b8072122a695c0391a55358e01c8e9c9abf00e4b0d4cb9807232e239cc0390e711e1e01c87869aa700e4b9a4d4f80725f6a67ac0391d212c1e01c8ede8baf00e42eb4abb80725f6251cc0392f81081e01c8206901300e4a4c47e18072503a3bdc03926851d5e01c93ce8d5f00e49e8468b80724d7a2a9c0392a2913f601c954e89e700e4aad44e180722aea26fc039160d137601c93e089b700e43f0443b80725032204c039282d0ed601c936c86ff00e499a40db8072036a0e4c0390d15071e01c81c88387059425e8a38837b0564311806e836b0734173954328a902560e682f12fa221e2047c0390bae025201dc03903be0d7a002c00b000a023a01cc4e10812137c2a983b50d7a527401c8dc505123afa01cc40909be154c1da949d007200ec6dc827f1bbd00ee01c84db0812137c2a983b5293a0dfc13e8e3c8073136c26e80390aa600b43ab803b276e1d5439084df076a102440481c7038606d40de824b051a522421d837f1a6233d46fd443b89be154c1da84090876374226ec6af09fa58cc1bf8eec89b700e426d877b09e6108c35744db89b600e42a9802d0eae00ec9db87550d56102426f83b5293a138435e8d4f20de4d8c26e963304fa38da3bdc0390aa600b43ab803b276e1d543bd93251b0e1abc27e96331be5136e26f8553076a148426d4d4f8812137c2a983b5293a36c413e8de68eaf102426f8553076a1d5ca4e82891e4d1d5e26f8dda8d5f137cb1793b91b99154e6e984df901200e4017855301a210ac26f833b9cfa0cea2a9c039005e00ec2a993b70ebe1b3c26f86af1c5636b403c89ed1d0d1abe01c802f0076154c9db875f0d9e137cb178e1b1b3201e44f68e748aa73c9cb178ef68a9f16c49a844df807200ec1de83bb1b4d136e2048d5929c110ee0a4904686ff04fc204403b80763b5c01c843b08120dac1bf851b027e357a21dc03b09b6137c2388ed6807700ec6a7843b1aa500ee6cb8d6306fe00ec01c851b081200b42a7833f0eae1abc2a98e57081e3baa6b1c40909c21af47584d4f807210246b18d4f29c238647728d970442504438496089ac7136c26f854f1a05353e01c8df526c63b946cb86ab0eaa582237dc1f101fd17f61638c4c8a9f00e427984230a9e58bc2fe46b5aaa63362341c23d2fc500e601c8eac86632e8c0f88ad88073363cb178e950812070c26d84df0d06138401c8e990662370c1da86bd0a3e3a2421d94c1027a0ab471a8e51291237c41478bc4866300e40778d63081100e61988d65076a00ac01c433180f2384a01cd62f1d2a03442048ec51d12359401c8043029239441bf820b03c607bc19886b50df607d41478d4f1c693596204836b2889358e0e181b5081e053a6b0c0bb077a4c526afcdcb10125d546a9ced12c5e3baa659c03f1965282e2e6824c8cfb118c5b3467586de14dc2ad46618a0e156a26ec4df09ba3c5a279c54f1d5a377c21196331df910262048a0b27f6358a204c4f30812198433e867509b613747918a0b89fa13ce505837f09e6354c9dc90469aa713cc0e181b502a5354616389b29a9f09fc6a94a0b89e6151c6b1941a89e7282c2798d511de60dfc84f8809036a06f41428039031a363c7368d831ac1282e84f84fc89e73544779837f213e282c6a784f31b7a3592279c02f1012359c068842b09e61d7c37180fd02ea357a6b3cd672c5e35ca505cd511de600bc195837f207a282c6d38e091b7e3b2c6c883b100f6079c06794a128e9382684f8dbc9417427c5058dbd89fa1374270854b0e66004428883a294173544779837f213e20240da81bd1b7e282c142962f007236640c68e751b0708340ba8958941735441bf903d1de600bc1958d83141658c40f183c91d9a4104a3a807b2941360e6a8837f1de6427c26f84dd1b7a032cb1a84191b0536f63f4875f0dc600bc40484090cc2136c26e8dbc9b7f00bc40484090cc2136c26e80d108561fa43af86e31b7b) (q (ReplayFast.packedGroup 6 0x4b62aa1ca61153a0bd44b2553985ea2f32a96c9ad14020ba44de551d836606325fcc3f917f13bee5558efb1521545670a83f0aa2329bc639854d18e153fe4f2854d13cd53e69e4843aa9ef3314541854d198553d60e591b0a9d70b1ca9254e7a80649942a68a4e8a9f14642a754e5895a5a4a414c11d10512186176886083af118c0eb464585ee191219bc49f066d2076215881c8ffb06c43fe4335839a0cd29b4c3c926d12c1e0e88b068e4b1c9497c423f8d2e08faa53c0a3019137fe0168dfe9adf00d46b742578c6a095a6dcc59b1b7135fe2ea8d7e814f0c3c0534db1823a36c2792c27b1e494c561fc94a69b1711a46c546338bba4c520cec053033905a63198168887707bc21d4b7d8a82072226bc4d716f91fde0e587f689a700a42694091857e024219ac4d506691bbe17b86eea6d315a49b443ff85de0ffa442c2eb1109524634a94909d47128475140038a36000a67cc68f19f1531607497ee8253181c094418f83a2063aa5fc4a9142152e6a0f89fa92e325c493f9069077a4b1aa50c16705c552668a191cf291715a49a750dd885a4372217d281085e42fa84ec1d1286638da19dc02f0675396684e9099084a475a1dcc3b91cb1211642283d0a90b0b2c990509d884610c484e5295a52a0f42a41c39f28b3413c7df5457a8ae516417982f5131d1c9eaf78727049551de6e482aca88b3a3c74e4f239e465114161939f1515511652e82c518593c8e518939f16310f062148f2324f10ee6a2283b9078151d61cd839d0a16518e00b82028e4b0d9c392545996460bdc4e154579422317c1788b7aa89b312417b89bca88f177cb369374a097412c9754bad8d1e2eb275ccecd055d0ad675c82b52ddd15f69a3857ca88b47c48ea83c523d90f061e09004a87f039c0e3425784ae51ea72bce5703d950f64b08a7f05ea296a4ccc9c7057e2662a1ccf7907923e02a15c103029d296608f93410d0a353a4aeca5912b94ad65258a3d057a295a72cd2b523b526be4d78e5916460bac5eb4e599cb20bc458849af938639644d75421965631cc5ef8c7504e22e7a52cd72705ea0b9c52c495d92da25744af541f895612bc68b541b948a2abc51a8aad04e2294aa0bc25505b906d634b81b4a81f195c77884c8a81b1a3c3084efd9dfa329a5eeca35155e0bdc4b34331866229e2405c80b161121ee43d8bdca7c34f849f253ff85ce2faa7d2ce1723e93cce7d28f33075e3cea7d2c3c907623e9267dc5f919f54ff64c18b1705ea2cea9f9c4f31a5532ee65d81c88ad71a6c31894310caa09ec2b59404a7cf1a6c32a53e18cf232ea9ecc26705a14f46040839ca79f014410153cd8aae14529e1c1cd063d4e9655d95488e73372c7668738a73f0b041638096a73318bc0e443198bf21a5c18c95e719f54e5e91a901d079248427a9cf531f1e08248844f53841e082c7a94003805a000a9c2c6970631448633c9120a6ef042c0818020a6db0eec1e19016a6bf13cc20e4eab82ce3aaa9a9cdcb01023aaa98ec30b26394d3e28e977f0afd10ee4cb843aa687188440a533b9076417a99cc5c127463ada818d0311a8d4cd677186aea63f48647c2820d220143d687a820d1ef138e610180171c714c766f38e52a637064c0ca80311dc135ee2148d7aa63306dc0418dc8a62f106c40b531585b6039c1324ddb82da376a38fc0a10e3d0e9e1d3904c888307c4220530d849e4062668ccd1198212844f1530194ce2ab452989670d2e5ce297dc37110765b4a95ecabb0bcd3b661e383bd1db14a46537929115a5353e6a797e10a29180e3018544a56b5df48f683bd201d4abe2cc9770947f0c2c0e341df947e077a955c43325e14a9e4b5895b057a257a950c6770d12170294ec053023e0d8a2a8c52b0aa256b294dc6712c4d1b0e10686c2a52f140c28685e6a52b0e8c24383d69cc702040b683a28ad705bc26443db86ae008203ec56b00fa0f6cae58e62a52307c45cf40db9b56008406d814ea51f10e42385275861a145476685532d614986b1e83b72619442e8858f91041a493292ec4c91de2134292cd1cf20060f248e04aff9a8e4be49de41df83be025c1638afea4af14d4304525383b24574a26522b9d9a0ab290acecd29e147fe0df81b11b9a0dac0a751f99d9a0ac28fbc453039147d62b88514a3cb06cc0e0814aa33f1d5c9c1518b94a6188c55751778d2a185a86ec42f21b92036ab2880d1a1545760858eae875b0eb49574f178a6e5f821dac30b03920ed478b51218ae23692170c63505c1443e33c85711d9943561e883d7071a132a861c167038e038c170509f8bae1eba837c38b26593bf65f28ba31dfa2cd282fc03906c1411e00e80b4904b2094556504180a207fa2acc5fb0ab13a4601a931f1d2140f676681c8a06711b4228501b80720d7280cc2cb29e13f3621d82049f970a840e44f27886645da791c4331ae53c5e31a8514997732ec30185149dfb09c46524ef7861e20ec9cf4ebf8a163afa779d56325d53bb621590629dd7175c774c4f30f5d3b96b7f90c29dbf3f2c7ea83af1f993b5e2688a1307a13b46902843323c110be218842f250d3b3630286010a29125e0b684969d97113ca2e4ec58ade072275fc5110c113ae65c682b9183d3ac60d881bf1b86052a756d1d1249e18349224e9d83a2063274cc12f0276071a74ac69b1db6194a748c4930991) (ReplayFast.packedGroup 6 0x438c795920b26d23e0ab26c2e31add554e3ed8209018543f67c090fd041a481a8e2ce012861470e11a82028b0b16140a94053b00a014a879d143238a43cc8e3807d238553064ef8c2505ce2fb26f6cded2405526692b86aea8b3175c20b4edd9576605a6fecdfd185117f602a8edc8afb14742be833e80a717f4029823b26694f8629b9530a66b44dc29094431c25443eb2f8a5b145e0b0c53e45fd8bfa169c7be4f1786265d222fec0532e92047c78b953085c35e741d4405382a208ec170910f00a6155c11a836f0dee4eb4249c23b1a5213443f98fbf07b709f47a3405380a608ec170910f02a2155c11a836f0dee124c1ed827d1e8e1f1a249c1df023a3d1c157955301be5b5a1edc23504760544b3e82e100a60dbc1ed86f7221e4f5424993b904fa593474a82dd2e0d124e11d827d1e8e124cbb485fd18b90f6e2aa85570b7a16fc18981df0216040c1ed933527c14a765568a67058628d2029c55705c20f4494e85bd047608d41b786f7209e014c7df529d847608d41899458a21f0544987967a9d0f25dc56382e7159d34a69dc8e948bfb0b1c2318c42892717f469442e182a2155c17093ad0b7e16f42ab85552cfa05449ea823b0b4e040c084836f277209f47be82dd09264cd484f44938cae47446f68dae85c305442ab82e1275a0424268910f277250c2170c1510926155c11a836f0dee3a1c9d683a502a259f49ea85550aae16f42df81030212559488782e10a2a599486a811d05525304a1842e18476169c2a98abb0c560b847be8ded1b5e5262743c23509260dbc0a8967d28a64f542ab8e8706264eb42aa85570b7a16fc085810307b6443c65d4493acfa514c0a893d50aaa155c2de85bf265a0f441b7929d02a60744b3a90c10032132484f8492aceb4eb408184c9266a124a887c5550aae3b6c77184ca8cfb025c33e8b5c9bf337e44644053a21e0abc0df80532ce93df68ec8f7d240240349b49148ac9f0c2c1da86791f4a154ca3d5499a93247021edc51107220f6cb32544d81a636147058e6126d2356a4d9c9b3289958fe00c963ea98729fca618a76a5f34be4b27525b8d4253726a7c11f1976353c340980924b55a0e0ed86a3064d59fe94d9320acc7598c1f8567d836607040a9567b8212077ab3ad32d21810ae653e8a41057228baa29c1b128a5599628a92571d8937766ee88ccacc714dc82f565fa73e307c1628b16852f07c414b4e3d804238f428a50f5ae163cac87a94390792083487e5655891e071ab29c3f10162536ab17d62f23c159463ab8514ac9f59ac1ad8ebb0a7e0aba0cec2ab033a0aa2b26cf8b04124412b16c5a32c594ab61d792acac5b02cc1174fe38c721452795d62d1e56083c1048fe2a66b16f42df8d2b08a64cd2b24c03d1ac1591e87a91dcac87072441d8608ac7f005c0b88050ac7b3b341555639ad624fe2b1ac51b0a3a481a7a0c029005e3d02b19c1751a9558c67bb820d21e558be21890a6a1c7452c7ae820d21c558b68088f2d041a3f62b13c1b9045d58960718264ac371bdc1b7473180a2536a14bc2130e620a5a093c31303fe1bdc10081272fc1585e0718262ac270fec47756119c2a0faab00d2a10481490e4ae89b124861534a264d37ae620c7cb788d36abeb5c9461755f396220ba45bd55f185ca0bcc5fa55a1877a486aa26d5a117b60bbc63246138c26513458e55e3abc6308417b89b6abd30bcc68b50dda1ba10ba242c3d707a212146fd55e798ea304417a89caabb3307c2a68c1caa5b2fd461782e713d136be6d7952d2bb23122af1c2f305e2276aacfd59f06c1576e24384caabaf339c7598ae8ab132f5c1768c5eaa335624a8c8b3a9d6b101475a55cb982a323c17a89cea5b321d496c524392ba26c42a689b2a427490c92085b1245d23ce21492128fe71fcc1dfc8f3077d4a161fd971a9b5f36bca9650359a3a27fca658d0e9bfb37f448a43bf877e4a141e19034ab8317049d196dca5bf0fd41fd8938a1bf4b7c21290de90b30fe442c55bd92160fe461155b79d82170267fcd3912aa0fe467f55b397fa543c68555a38a9a2a5a43ec87d13f51bee54b8bbd15d21bec6734bf797ee543c6724e8b9d160082856d08320f642ac03e90ac9027204c58c898505ea2d22409c813185e0bdc4dc481385e2204a1d3c3bd074d56864d989c69ddf1c24777559fa79220eaacec22f0b465c02a1fd33907a111e60ad8478a86f0d441c48514a17306dcc12459b87da3af42cd8b7882430c3407181209d0b1a0488740e381c650fa2a2c5950a8935ce5208e8514f90f06a1b83c11ae53b9634e85ea9dbf3b7c77283b7079242e2ac8cec507354fce326862f1bf60f52247c48f27e528fe07380e3147e097aabcc097145e153459b55779d8a0e82abac69910b1559eab3928aa7331a7c9cc556d8b4a2aea762c56d1d89559623f841891cf55941fd83f511cd559647883f716a552d65bb97e711dd4a8e937956525451b46aa38de10b3e1b426a7d4b51a9d55a66c283c91cc1559e86f843325dd54263329508a07b0c3481e50c9a462415c0ba90c8aacb0ec482c5065a0ca05d486b55638f5e205aaadc4bd0329181630294deaab34d246a2955eaaa718143038ecd07120d8aaa7c935196a0fe466b50c7a18e41540ba922eaa970fc4340867b0bc2385296cced707ad211642283d68cc314343304427884e)))) (q (q (ReplayFast.packedGroup 6 0x4ada5e3c24f1a0a4c324cccc292ece278a2bfd0fd0afd139e281850b0a1a334c90a4297a7963e841e58f308503082c1078f5680a70a5c029823b24ea0a042d3829709ce266414b8bc69333014ca9482971331439e7eb8eed9dda40ea871c101020e06244438e98a1ab4ee477843db87b64a9a7cec1b9038a4cea7accb791e29014e14b967f00a5268e6088c7305862caa3e3c5cf226d014e029823b226e1f1a140d67f03bd014e14b82810d364e8ca6a805304761f1c4d184c91de23d640ef93210c0255027acc2971fb20a024d1d5210caa4c84317862d2d2e3efa029c23b0f8e0a0414b953b1346014c87b913693471a6c9d183d72f2a4a8425c92fb002e50fa3e3c7c705020a5c4d18bc69bc7257c04588c0978f5e046f149a3aa7626661d290e68f8f0a5c2d384e687b7266416382bb13450e164cd82bd13b10a0686a87c700a6118411d823d070a0f6ca8194d503ba5e7c89b8a6f287a230c4b097a91e8e022c140902887b70e143e384d10fe62a1a1c2d0d50f8e0a5c11d8f2b1eb23d4c1ed94d503ba44dc88783851e8d0f6e1ed83cb079213447ce820922290f6e7df8f2307b63d1c6c18bc709a236bcb6d83c0a1ab1f1c14b805308c208ec2d384e721aa540ca6a8a7514fa29fc4b096e114b54356b458a8689cf43d427347c7874a0a5c02984610476169c3e394d525364c8489b84e709251f1e871829704765e5494d932103be1f1c86a96651ea5438e1d2829721c5413682683af206d5b0630690749d373a6c66d51518ad2159c8a856b594fe3a8c53b5669936e306460b8ea31841598e85b826b230959361c984c8abf30774bd4544d805e00a47a151e59c02194a01dc039038e00ec056802080af36ac02b50d585c651ec13e87a68b9f3b3499045598a6e5292249ca5b14fa290453f855912c10a5e2a384932a0653540ee85211c26574c2e793f727f6552411d82350026052c0ef810f052d173e24994d50a42157cae98e13289a16fca2794bd03ba540c11d81e90b9e03bc097810904fa040cabf90d5226e5e0286ac23b09363efc6088c73036b272c0da8bde8b9f16f48f2814b21aa173c6938ecea9333044634891d18e631ac0eb8b2aa89b16fc24994bd03ba5354a8185bd09665f7c1e8944d27ee4fec00891e521aa0e8aa26c49329aa14842af8e132a0616fca5e84b3289e574ca9d98172fbe08ec0ee85470b4e07a4a4c812f04fa040cabf863d0eae44dca26557fabf60b740dc8ef4a93308d411d814b021e046489b8297ad2632345d08ad514e617ec14b50d58f4e3734b3145cfa3ca5ea4a4c44938b7e16f411d80530a42173c24997df0abe384c23885350a6e54cc86a96a71f7e413cb3487f2a1ab14dc29a957f07d607146e6848b02064fea249c5cf21aa57e47a393211b061804b26849327f559362aa85210b7e16f43d38f0f09be59349fb801304c5593613f8e952c4713443f983c1198157e686a805308da15542e78521047616fc2de8fbf03be413cb1184938212124a86ac05308da16fc2de85a7289a57e476d90d528623d1c13f93a4abf3169ca2685bf0b7a3b74b26527582123c3a86ac5bf0b7a3b6ca1886af1576495a2e7c52100a60f5c1e885cf2fbe574c2af84710a6a14dca9995f91a4211fc6e6801d2afe0e8a2e7c3d10a42014c2df85bd0aaa11b42e78edb28624ee48f293a52c4609fc7a345cf8aaa148411a85bf0b7a173c08e927521aa5c4c787810727ed173e2e7823b2d575d6c3e356659366354415f89992b9e2e72b11d1e52d1a59922e7c05308da15541e885210b7e16f42d3944d2c463b6c35794310b9e4e9413f8f472cc9588e2d3944d2c46014c236855507a2148411a823b0b7e16f476e96b51b0649d4b5590d52d7304249fd56b59dba1484b3285d72d564fec08482572e0d5aae3d38f0f16c2137c6d756a7af0231ba7f1cdab28150ad615a809716020af458b44df89be3f8a87bd66b08e1417e1b0905f002e05c2273c4e721ed5a8e1de92c108564332b15c0cf2c555a861dd905308563f3ab4fd0af077642d2b4dc16527915a5e1cd87ecad271ebc5b0568b89a20ee2b37d66f24153d6e7e0820b1eb557461e48f9c8f930f24ae8457b8af61f22af1c8b72e4622aa9fed5e327f93b4676890a6a87350e479655d1805a5742adbc5692ba14d1e03f83a0a6331474016935121fb4d1c19e50e38b4e43dc87384e7a1fa3cacb2390e30a3a139c71d4de3847a169c87b8de31189439e11e85a721ee378c4644fd98d3656da7a8c1bf26313ce679c820f0412439a6f1d6931fb202ec7bc8de31ea13f66796900500525a2c7ec56939efe02ec808568b8a565a2ab46c55315760a2ab45d0110b764012384c7091c7543deba291ef23aa43dc6f19008833b09fc0ce5689a8623bc4bcc567daa6e4df4bcc5305a60a405c90d83cb242d597e1e895ff252a0b8ab26d20b229a47847c193692029588e7bb91c1239e400c9b49142a82b1f2c307457ba68e15ea6fccdf9150d2dae5b591fa9efb1474b1193b69d135054744947a80a759d4029823b1efa44dc9ea964d02a13df62d38f7d2cbe08d4093967503de265c9ea94532e9207746e59040ac9b4a6cbca964d29e159ee11a86f6824709943d48122acbf601411d965f2cea014c94d9786aceb014c1bb43db9f7e0f6c791565f80a6169c0a8965f06ee29e2b2fd6472772) (q (ReplayFast.packedGroup 6 0x528a75fc16123ce3afcabb561b837e03b478655f5a9c2586aaf8cedb2f295686af895f4a6db16fc762512fa6da44ba951c3bb1e754a16246839ca25f56848134fb5a0b643340ba92349db33ed4897820d25cd0f3699583cc9c333e847ca83b71e613676ac593ba9b3724549428c5a9b273b646c98d9c85635c4c70c41258d02351c15881251b3520467a688112ed5475e08484d097f3003c00c8bf8874f0e9c95144298852475a918c06b07dd035e14780d6a43f487c91841fd83fa3a9aa56c1cf295a02f26efc2dd2bf6377a5bec2010a7a4f245be4ce792820fdc6735799a7be3a72508d0c106dd20364068a10811f4df416e81b9011d219e71d83bd10cd108e21192ee970f06c40df8dc3029d0eae15f8b86874f0e9c1d55791846a488a1a8c3512a2948e603f9514a4470dc437b80529af748fc91c9021244635ec858578799d225141fc8d18a1c72d745bd849f16dd437623090dc8c070c3c871454f8786153a2cfc59f0c054e661849398aeff1a3c30746f1865a1bc2890c6812241395eacc8e56a6a707649a9406f894e01babbec43128690b5e17282d689af0c1426b4a11942227eabbdc5ff283139067208940a0df2fe4837484384a63b3415785a110852fe61a9971697132d84bb5820b285923de5c48bf911ed367e0db81bf1b3d5dd6bb6817b02f23f1a864cee10325201640290c8aedf19cc193576da12e472c0bb9002aed3037cbb45307a60e4782bb4c5f12dde0972bb3c2f323a13d467a882ac81cf098412f80e727e95ac628686012d615d660358222aeaf2d2458c82e916195d06038806b00414456338911490cf00b4433573da9be4c82b9ac66f26515c9e964972723e55ca6a20894d0b9d5c9e30692d28ceb19d41bb5589ab123ef2b31d66323a1528613094a104bd5c9616382bf11f156f601a87e0a03f038c12e4f899f1202ec80f5225ab7a30aa90fd21f244a455403e9106ae47118c6644dbf9b7e40a2b8fd32d07da167c1b0571d8372376c1f640b1a6621bdc058556d9c2a4cb2212c42524792016ab68804acab0774237814ca587433c9618429259d553eaa782d0ac2b004cb06d60d0a1a5852226c44d08965952b8dc2cb0bd55c5e78683f0ae270c2c12e506f80423c34837501b9916153464648cf9d1a406a45fc69d293d22f645e88bf04e2233a39cc73905a136966d293409e033c0412f570f84ba1774171570b809e02d2ab6c17902f63f3a8dbc00f27ed015e02b8020a35705dc0bd90b2a1b7491486d826d236d44a689492d3041a3eb25fad1ab246d0bb65fa82eca093105c40b5047802207b224ec49d139631a42508c6c893b127464384a5139d127624e84ab13a52e769b987e1208e0432499c5d7126509e613c8e6e9717412490e49a597162e7417389a4a88b5864a2284d0a80f55b42f64b0b96162c5c17389829413501c90b487d941221f25e9cb1d17a60bac4de554f9d9a4cea058c3ed07d602c4ba951aba35609b4867493b9276553aad6c6131016176c1e05583a16e55fe219921c8d771aecad64cbba7ca1a1465d5539a6fa57ec1d053ff85360a7416d8329038d2a36ac18a8d2e1e276a546c2f705d62faa3f1c7e327fe2a34a9c48538d2a15344298610951b0b4c17787e293d3307465582f513ad26d61a18e04932b258c17b8a8c90f732b417b89d89017202c4ca89b510f5202e4da880b13290bb64f482ed1355517e0ff93f928bd4a161fc8c3692a30b740db957e92774a1449d83f512a15c261f1837097eb0bdc1758bf4ae076084543495592aa0fec69c4f0d815a3c32b7fcb1913720bac5e756fd85ca26a2b79cc1105e2272a99dd79105a1180e1ac86029f3b276423189d096272c4c7ce933b0906354ab3fc4d12c325bca8fbc18b029905a60b4825ca0934124814418b831606240e34ce1966e238c1fd8b2a99ab351c950933c999b0bcc40a4bb39a8e4a84aaf4933a83212048fb967e92632fcc4f382ef19c111de5f98ccd19aa11dc5d948fd91fa2414499847712615bce0a08e9ca4f3243c4a382f51161367e0418d9e800702ec0015267a4f2499c8c8834522c14e76989939d20790eae93183ab206d57ceaf9924aaddf1774a9b42db838e0b6cb0b4dc99b920ac2b70c62f1d3d5b5e4968cab07f2320ab67c92d07f632aab64c3f9187953e6a7c8202ad8f58b412056979b220902b45cc8f139e129c643567f8bae5022211d7bd251510862108422a7ff4ffc6105589aeae3e8a32cc6590481109ebd88c4905ca300a210c421084e4a0296dc22f0481334696d8c0bab120bcc1728c0a90fb21f466855f3a48a10b490e53cba67a0b425fecc4327960b94a918bfc9977047c22d8671197557a6af48c42a5b757cc59145dba6fa03ac2ed4423a5ca4a1c21192da8bb751ec16e85db2cd959962a685b4ac4f15349bc4a0999a212742558a089423284424f8a08ac27095c16e85a12c4d55061b89532a97352e466053cb98860bc44fd4cbb8cf21a0465d4a499492098408c814ca65703a4bb652b7953a0bbc52840bf811602fa953cb49130a0bbc58652a181d64df49ba41f5a65607d24f8ca0d11660fe44f851158cf21a043428cba947f28fc13050fdaa2e43d6989962c8cb358b498986589a17342c68b4dc59b8a1ea27abcf571685342e5de8d0317fa2e046854f57ac262dda682d48926260db2669c3b10792) (ReplayFast.packedGroup 6 0xe8c1ed86a70eae124e290855a888301cc0ec80c9014a08e49d494a7047a0dc497d8e2907b61a9a18cc0a908de1324268862f0472076411e82b308da01cca6780c9274e11042a3894d1bca413c24c841b280a048424996e919b233044cc83188927266491b4441815201cc0ec80c9014a4e9ca67823308de1324268862f026a0acc236846106e25b4c1a186f70a16379482784990806106cab88a8715c22ebc2208cc886330c646644121847208cc81b40a999660484054823d0ac2124c72f8e552a21124e1868309226d0ca626487f2815308cc43f846b196608e409084930b3604fc099806d00ce08f42b081d9018e071c98e87f11aa602a49e886d1144244dc19484cf152a527c94b86712e790ca66598133140e08f4090813f08d6019c03680a927a21b4411c8561117e26ccb7c8329074e3c8c2f28e848da315848038c692a223a5a054c6d1015236f42b6971c90ff08e465984930b3604cc2388eff21ee048406387f1099221f45d390f907724a422cdc23d024232cc0ec80c92e5a08e40a5887f01460294235915d221e5e046398c1118d231acb7095110631124e0908cb314f208e4230859b092632cc0908a790b3608e4235899f00ce01b409981d9018e071c368823d140e4c743f8895d1d7a3aaa2cdc23908d6267c033806d0266076406381c70da208f42b088bf0b364134b7c83a714dd26ce11e8561134b5654bb5499f83b20324b96814b01460294537915d119f443cbc0487f83b25eb406441218466048443f830d061232cc11e8561119e53f489b830b0612397c9218e4a919f0c2423097832e1d21fe1198121061a0c242308a7929fa124a1edc4b907ad048611c8cb303b208f42b088cf00ce01b4099813f018e267c23594fd10fe4c743f88d5314a20484bb58e97252e537c85189b31aa20afcb6d8f4707b6573c4d250a3a26e43ec9908c1f13b232a46568add192e327c2f9858f214543ee1639668a1470c0434c96a8824353f4528806d00ce031c98e813f047a158411c8cb303b25ef4aec9243152a4a5ca6f90a3226e04849a983d0a147073418b87490f72428c25084f91956153465650a3993e153464e4a9587822e2427194f894a301b403380c7263a08f42b082391966406c6d791cd144332341638c1490ff267ca7e846b119e031c099806d00ce08f411c887f00d2288498e87f112ba4a22510ca9b14c228844b28a951532550c54e931d0d2a07342c785f929625acc528487f933e53f423588cf018e04fc099806d00ce08f42b0823903b2428c87d887f263a1fc48f190cb24de10ac95f51e38472257411e97bd14fa5ad453a50fba9fa031c11c9237263a2572851d01b14c228844b28a992a86528a4cfc8cf026608e465984711dfe43dcb55823d1966233c09f80c7026611c477f90f714f21584851899f220a3a5c2e9935ea14732cc467813f018e04cc2388eff21ee29e40368067263a394c8518b6126560f42851c23d133f158480d90a3202243ec4cf81752399233e11e856104720e9465981d9016e0324b9680a3014a3734bd6846b29fa233c8ae85eb221e3e0c90491e123c6146cba757ad9966373405280a3047a08e423081d922ba443cb87cc1b13aa32940e691050c295bce1478a3cadc35bcc5954cb3847208cc6599037850a152c399852310c6003c28885d50406553a659d03708d608e411e8561026a05040a481d9016e5eb44678abd2a2231a4b878cb32ed6138caf396e10ca55eb681b82392f6205240ec93a92a7a032405197ad090a0b8c3f157ad8292076481b80c9014608f4ae2846b026a233c9d48561028202dc1e883d72f5a2114271901b2f7a142c2888ec52f7e18249979578af7f03cc85b57bd92c227642a689d6a06f5ef411e814903b240dcbdf57bd84725ec40a481d927520324051848505c65ef460d89d505ce2f92bdfc561220a4b4abdec14908e208f42b08141016e3224882976b08925eb2bddd2432ace36babd8c149299d5c3e2b095112ace31a2b86c26923214a2653a8a7714fa4a244b0501ba03629cab7cc23d2a7622fc8269595a09e544277fc0c72b2a019c3f88eff040a4c4c286854126be117a77fd59500e607649a48afd01c64d4c77f51e9a136475421591e8a6bf07643f8935e95fb2bf49a443298c9e193419456f5982a2e8415e8c8ca1e7401c87948f3886623ca95bd2b712c958c69be8e4f09954bb690892331f0e440c71191c6a5133a8c53f52838a065b4a8edd1db10464282899c081073d081e0f789972f521e9c1034fb987824a0a140c2811f72082489948638a06218a1ccc39909913f2e1168fcaa5071fb466046cb8d9603da506d6f91419498e16693210ce20c9a930ca05251614649465229ae1a26da883c7ab2e1d1db61d7876c8da33784368850b1bb50eb61e283ac9ea73d4cb185037847a40da882d10514f1413624393d099a7491c7c6820d220d0ede8268cd3076e498a839d4d1045e58b4b7a506da4c248a2467d4cf2722233a81bd3a72e6532ce9269221243232cc7c743cb879640dc83983c520d90f2e1e59289078e4bb21e5c3cb07924a0abd6d025249a48647c79221079232cabcfce85203142567a3909524555e7630692e4ae1f095c28a5105994a15346514f8ba4823e2c1069104a9875c3c5244eab94e229ec4b094c314dd05ae0b58eaaae2704740a654a38b1e))) (q (ReplayFast.packedGroup 6 0x1c2695001a00246fc8c28d2f23221474016960922361d62176c0bb05d9446e87c9140a207148429b83650abd43ee0ff82cb2fd143e603c870d0d921eccad2809305de1ca2858c0811ca542b685682f705ea28b2856c95905e6257a853c6710d464cea3a0c51f1cca605a387d5a705aa0bee387874105f5428e2b4856722c94256017802d1fad4196c1391ee9c3b14742d88e1ca0c301ecae6951f2a2541268c190a6a06f18b42b85021a55a4b8a7bec05304813cceb9396e69dff54449624ef580ce24ea75ec1d11aa53aae28e8b0a9d5319c49844d9d83a234a6038975886a31484694949b2d7228840ca955b2b163a7c1a88e932f1e25342b0855b0cc20dac29a8e6d2a2a0e6c8278cc086a35ae474f90b92b16556c5108d292936019c0e8940b1ac650cc959894d0ac2156ca2086611b3a0d441d085351dea24ec827882903d209845fa8b429d3f06eca8e4e938c9e19343ab855a9ccb193c3268abb2ca136760368287032a193c326919e9a5334a49f18e651db650c42ab85550476367428a862b0baa4fdca55800f21723a4caa7823529b53a4e915820500a5367669493e31cca3b6ca1894ed050a36741b5878c9b3b4f8c7328edb28621a6ca7682850a2236742ab855526fe014c11a94751f49367669493e31cca3b6ca1885570476553411a94db1b3a014c9d9828529da553a746c3bb1ef936761b48d9c817b073c05e4d29a7c634a4732ce650d363a4c7469689209d3a4ea4d8c6e9d1b147c7468e652d721a6c9bf823b047a3a4c02993b3050a5f7caa74e93a9361af4a4e899f268a00cc20797851cd238dc29a95329d1b08d434d853929b6003c746852123c93a36bc293f69cdb59dc8244e65ad72562c2908597290e0fc272fc8630a4639b232ac6570caa218c2918e009cb342441d7908e9cab3c3474c4e33a5f2557a0d1c07b1615060ead4951f0e5102e60d180b9030538663d784209be304ac5834de5a7fe28fa032c5070a0601926e8c0671b8f00ccbcd4dbd8b6215fa6a6ccf9058616c43084c1382b6524a41ecc1312110cce30787d50f161d1419945b78ea220f21eec5b70e9e1b5c3ba83dd0181284650883769a8f0f245854cb3a22238cc88b4c678ad2087a585c02d1b8e544a54ad72f10350f1697a83c52d2249fa1e2c3c7078a41a2072c7af281203940a74a21898a06524f9cc71123a0fe463349b398ee0fe4490499f8026006403a48bf808a02d2051c0a322364a623f8c1b92c351e5e15082008df329dc53984a112c105fe0e5808b02fd1b0e1d891168c9705d46ff46058c0a55848324605a16240840bb923e8b37418493b83b125510ece1d9925e8a77198cb1b45138a764a92198c9d9183e327c5e18cac85db16c4361423385da4a9a0ecc1752071028e294852f225901ce37c948e80cf0cc49dc80670662028c039813d117d023e747814e80db1984aa44067814601b4033808f03b20cc4095810104664c6a198c0a300da019c04781d9044508ce754818a836b19cc33d86528147023c325808f03b2144a047c0a3011e076433b9337036a01cc19841b583b24e3c051414d823250aa051c0a3029a08f40398560829b023c0ec899f0146023c0ec972d1a6205320b5c6630c21028e11980a2818f132c6f984d08147023c2cd806d00e6028c063823d047226cc03381d902d6036c00e93b9029e128c08f9593226e570c0da8e5913e506d65398ad520363a4c5d0416b8b3601cc05180c70f2e06d40b5449d85521814a7841b5825609f40f5909482d7031c2cd806700e6028c3cb808f00da08e44d9877b025603bc0ec913701b61fc40b58081200e0f446088c73093a06d23cbc239011e076411e814f0946047c89b828b262e1e5a4d9c1d9037e053c0818ea8818f08e405181d90b3601b406387e12b3601cc04781d9029e047415a811f023208f4a5585072d261e5e80d9208818f031c2cd40c9899e5332051c0a3059e0b2c119823d0b3604f4039806d00ce016404789b302da05ac20780c91a9a1f8c72d87968193322411e8e5b102e032499597888f2f29cc60a8ad5139e406c6478ba1039a1e5a051c2390b360764119823d00e604c404782d1018e071c3f8816b0146354c0548a211a9a5d24528d1052481288609e971b102e406c92749b38b3607640988df08b37023c0ec859b133f5cb40a9459b811e0764b96814d046608e44cf8283275e00d46e894cf0e16140c2cd80e1279e4f2c99d8671266e29e4ba48f8a933f023c1bb48bf861a0c2489b8e6490ff18c4398c69d0ca51b4653a846314f9166e9fe94050151110641d836087b7406cbde80f32af10c666a3957106c5032632b97ba81532c2c052d22905e25bf2051d33d288e40c2047c0a900e64e4404780a900e607649d380c92e5a028c0528dcd24a64eb49fd928282433ccc70c40a7a466440c1068f86811f08e405480a7047a2534237846d07b601cc0ec808f1bca0322047c0a703b208cc0548073299e1cc4237846d07b60c6411e87f306ca0504bb2812108821a9c66083c10836023cb839237215a55fc92540a7847202a403994cf026a0764054846f08da0f6c746807306e200e4b6985032e02029c37b8319047a05043f984410d4e4af45438cd719824becab383c11d3e18eca7394ff0a9a509466944418242195a1edc23d00e60764a5393a907a2121411c8441129a) (q (ReplayFast.packedGroup 6 0x3f408281e7050a205ca628e672b1600cc0a18211078a231c2658ea9272e2162463d45129aa19c442cc6611cd90f1614193e3029203f408281e7050a205c019814306da0846033979b298a202207ec1e7028604c4033814900020b2c019805904ee0a1414182b3078a08440358a1301fa27f44ff89bd12ca22c42a6913c81fb019c1598283050a09dc9f182cb00020524098814303ce00cc13383c5042201ac509824100b203f46769517118e2a6c5308a99151e1a5c42c40fd80ce09040358ddf074a0da4989962d07a203f401080cb067634fc72093091b5e487269fd02f02ea4842509d4d507a24e5c50984cb071e5012676c2352a2e33b44878c47188a53d46184ced99da251468c97872aea33a2676c9930e961c0469f8218842301644e78c1514e632345d089930e961c04108821903e2406c11a8ad493270734af043c582e65ee474e822300d6012ca6284592e92595a0f3c3d7000105e621790dd08664b920afc17902ea41c207ec143026201fc0408d652c02399a03ec15f091a33b48f3400180fa09dc2ee814900664f8c142828300020414167814301fa01fc0408e66820b034c2188cf281fb396c40b80fd0042012c26e94c5032a4caa07ec817020a253c07e847f27220ca207ed0dd0789000613b93e3050a099c80081e7019e00044c9917b20ee0b54015817501fa1b6c99287211c3e4fb24c9c0cf132645847f8802f0fd605d46f74993819e264c81d802f01f61b7c3ad93b720b9264e067802b02ea569c4c980fc800340a490e925122b200ac3f5807906561d543af86a90dc6000289ec8551c8b5de410c465f80ce27ccc0297e280fb019c8278149059600cc13b828505060b3c0a1807d300a08d432f806b1bbe088c4a78e5b1981197e827805900ea3914bf1865e80fb0b3c0a181eb209e0524165803327c609dc142828304ce090403e899f2fca36446378673280501f6110904f00d634146ef8223129e396c928915100fa0da493090290056487419f94350eaa002c0679325043a44f203ec36d2d4a3644065833b220248348a7921100fa483aa02c4130041500e0a48143266d254646183f714e1059e0b38950a7ff08841004d8780f2361c86653e3850a0a0c780535b8176009436286cf00be001c9ad454f8eb21ecc2a79082a7634ec433a53d18dee536c1b853c7ace21c629d4c7bb24db4e4c396926ca23347841059118a74f163c114485d8d2a21720b5c65b02d54e5eaf89430a723600c267495580ce25529c7c07f1e1a0e7a9c3c27726e9123e0dd848e9827128460950c38616430a931c1db24c50b6e33f82daa3c71a048f14455809a115287dc04921f5059e0b39416a50b02049424dd186d2374296cc84525b12ff65fe95e88aff14742bf536d87925a8a9afc3c92d41123e0d6848e9be7005c6f94fb7ae7e3eda2eec7ab2a710b6e2ee82da85c314dc1705353b01e2d1c1c491150aae4a6a98ed5a12ead07d60fa8dd6a6370fec1fb8c7ea61312fc32b53078a2a0e347d252fba5f24ef291cc621175919b6182868f0bf619b2864c1d121911e863d086109ae735cc517522d874248e41cd50ad8d2a1a4465650a19f1248b24b6d0ad14da28ec178896ca01f5dd4bb6900f02ea42821afc45b08b214fc1af52f5990e323c60a8335139d3a6e74d94b899bf4bd434c869319bd4bd66158691185d4386238814ea17f00ac19e875f0dc642fc58550cf805627b40ba90bf801603da780d0e1217e433c1dd851d1e0142de01e851d041a56fa030c51b00c142369b6894c9faf012403a4f019fae425485b908d223638ea0b4d3671e0253cc0b4465f94de24745698c110cbe2e7a971c50d1d9a55c43458262a0e75344b1697b320e54afea6d80528557517415552ad8a06080a954d307240940de3b393c697572eac16e459d8b3a40da953d441129a58f2952cea91015331e4cb81ef027e05040294cbd80ce09025f6d66f23a12eae18581ad0372058cade4341805a0d025c0ccc7197e2fb45d58b8119794a660e88e9d25665d049ef5289ae0641bc77d528380ce4b6a93bc3e506d949962708ed4a4bf058cbb482dc8d5b03443564e8b805e2af47f890751d1641726f2c5531bc9494e0b6841ca48301e401580cf02ea19acada4e8b8ad236f271ac0e305463a2cb0b42a381c60a8c71a80208607379c9fa41a5860606921ccc391073148feb018ecc84a7094cb58512fa25e4e5a914c521293a460a8f2c067083a105ca0c899f2af91e5e33c867108761e5a8f1c671053a0ac24ced38729212666aa88c28929f253ca96899d0d3a26624cec99d23c60b9c60894511851478e5ef894f2a5a55444cc51bf8d2e0b1cb2e4b0d860612840d2499d933a293e03388ae834b18a426a81a493571a6418082bd0bf6561c42a499d9372073c4d5894f2a5a2c347ec8a4f28061a5c163831f0e961f3c4ce95f1139526762a386110be617ec4ce86ae961b293c4dc8b0d058e279a586c9b924ca1a6442a874b0f9e500ca7389e32c8227744e594c11b1633ec4f049abadfe2c344d582e513092c3617382f11619253e4a797051371253e17a894ea36f1ad46fe82c71bf146460d881bf029d4616c029748a3071584a218052a2cb019c1b4979a8e131c24a08515d859a09028a0c5bd2e2d44b619e911ba1f21d6203ac06700e9134e8db94da88eb11d4ad8406180c2) (ReplayFast.packedGroup 6 0x706069830d061239a469084b9209e3efc1e240c7876a265c0f781c10cee06cc342830f0612019c99b824100a63744a4e845d07da265c0f78053006619dc0d9933701a6070433f830b038a0c34184814f00d64ee408493772862031cb838d9307ae3efc72543edae9233ca1e2c30b0612392cab4894e876b0c34184834b80020b4214dc5690afd0a16664894907ee33ba13bc64d0c9e10ea126c5392c71024e22495c2811b1a649e1403f9e1a0fb2003c007007e51a40468093231d076639f86dc811b023490d915f05aa00fc0b98007217a033c81c8079005603d436d93250e42387c10f403f800e42f48af921b000200fc046824d231e0b540ec897e849b00fc049d28d00bf000402f408d800e42f490d800104da4a348c7805f8a96004cb2c403f80024a34b4393dd0bd24ecca25400780025a1c9d64003800e4a34000800722be34c40018195243640e4069949d1f42024c01f93f70046003c2908d77011a445c8c7803d019e09b4403866b0db603d2001c0070002486c81c80d3293a3e8404993f70026003c290805f000609dc8c7823d04da35dc11d915f2a9e49c416a87ab0176237a02fd28d000f0004a4e80071f86001c000949d27ee004c011803f01263cec7b48f9100be3eec6b6824d04ed017e03c83c708661a1c1a086c709ea4c9410f8fc305a60b54b2c8f74800f001c881800127ee003c009805f2c1a4474acc832b0126008c290808d00ce0a1411d823106460c842ad86612eca395c67a8bb30a4a37949be841f2db20f6483b929f22f64b841a581e500f21ab2142c0070002019c02f959927ee003c009960d011a14848f19103002234c4168829b176611bc20d83b50cc22534bb2824125b6098cb1681b92b164df41d182e327ea0a141eb8fb8876b16f42df8555076a33d214dc0070002051c02f82d1053656649fb800f0026583404685211a62158470497df2a6216fc6f292e32b164ff4928405f80024fdc00785211aee017c2b097df0789017e02f86610e661484003805f0ab60004a4e95c527ee003c6bb894d2a9e0c8c3ab85352eca19840339103012600fc00980111a6241dc23a865706a24e6435f96111a5a12fc20e89fb08564b8235fcdfb090a413c4c288af01762fd223ac5210ab60004a4e95c527ee003c6bb894d2a9e0c8c3ab9765007e004c0088d3108ea50bc237909f050a0f044fd4475820a28acb4d405f800e440c290800127ee003c6bb911d0656024c01f80231a6208ecaa785110f5611bc2f690771d2a45ec928880b032a59fc1d295a90d8e19ac0679000800f0004698949d180a001c126806c800f49446988e470002001c049803f27ee008c800805f22f5001e23a8859000234c4a4e8c05012600fc9fb8023011a4bacb0f800688eb21640008d31293a3014049803f27ee008c8348431204e3fbc02f8fff20ee023600093f70026478c29080032cb23c940339413176a4fd434581b925b5017e067826d01ee206436d84f509ee40aa003c43108ea017c00380090d96023223ac6c10d7e1b7c3648a8501ed024e0008d311faa42f401f93f70046004ca4e8f01211601e485a847509ea33b49f687110d9a231c0494ced85a60b54b2c909288eb3f547a58d87217900fe0008d31293a00fc7a58fd508ea02ec86642778a42000413b44759a6200fc8458d31007e00047ea90bd293a3d2c9fb802310b241f401e8475118f0ef4866485980024fdc00785211aed00fe00093f7001e14846bb803f00da53b49d983c58476553a142c46f2cfe132c1e8838709090a0e1c6903c84ef3a4ca39424d8b7a16fc9d2403fa4a205d483b4003a3c61754792864f0c9a072470b919e80030f149f18001050a0a0c01f92f320ee05d4946800325a900fe9f183c5050a0a0c83b824d000209dc881928d253e0cac01f917b2c3e4902141c3c527c600040138277050a2af442c8285157a0f149f18001004e09dc1418175118e4edc41895ec85070a149f18277019e00041268267004e0f1428e905d276e3a2c3aa875f22064c9439086c51b3d0936141824d078a4f8c000802704ee0a141338cec9b3f3fc482182d50ad24d8410d8247044207c414693f91fcd33b6067903b02ea03d436d93252b4e4582141c24d050a4a32126c3c527c600040138277019e0a14141826719da391ca1a80fb09ee1b6c390824d05aa45ea676c51d27c609dc06782672efa0a149f1827700020f14013917519da1d549db92c899db4c94ad3906a878b0a14928921d0a3a000481483c90f861d7c36783c48003000467682851f2533b66ec8001050a3e8c6cf8001050a4f8c13b8dd91f463dac676802f2b8e3cf23b6c51d0ed9376614280011f85367e1dd8fac99db05d479e4a8f830644fa13bc277050a4002509c1b510b5216681d817510b10f161e29236918f4174ae3916e90b3571c8b0470f841a37621e2d3b522b10cee2a68a7e83cf0b548bc41d59b3e1174bf086791f4904160ea818c81fb033c19d4001859e0004165803327c609dc142828304ce0acc0a480670262050c0f380fd102e396c082821100d60f141b493130446284c2ed82412c5a2164921863f26121c3c96489f102ea41aa387c4312002458481d928d02ea1c3a42cce1125150f160a481e701fa0a0c142881727c6041472d800104ee5314733958b078a39bc25c84b32e0d0f1614193e30292)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50dcab6422987ca0f42113c4311e01071628b80688383074411141ab878e05dc85f41138ba61cca032c00100ca07b2068c001051501a600094aa80c3165ca8b9652800b42a485a8005216642bc0308fc8800b42d485780d11e860014a70822121063f24021c51d0e1100160688f43216a1474195907b2d3e044c6e88fc9215600b484180430ad20cf42bf87550ebe1aac33586cf1bae01a40024113a16642bc7e490b500c3153c03040d1a16a14747e483c90f861d7c36790af276a420a03dc03d274901a61fc90ae808354ec02094d5191e0774020950b09665354643804100d201eca6a830b182902862cb82e11d4901ee02094d52f72273a034c23b008301a4118804080d30284020953b2f7201a44ff89fd137a280434783f9039e273c4f58d9528a2383c998849b0cde27e41bc807b063e0b1c4b2407b94021d3c3a294c92a1e055c17189ac80d3028402081dd2a765ee41d281cb00d2312468d888b1a3a223434c83f9191e33ac6ca846f28a25f1ca8b8e0f266202cc2d1849b0ce219bc68483431a220de42fc815b00f61d2c3a7874d0e8a1f0423e950f0cca189c3128c03218658b483781ef153a01c42a686750b6614c428b935480f7312434c831f29660acc15e8daf0c265b2c5e0406980d201eca6c8c4480f701a405083f929b230c403494d9182a5144338807b188e129c31080412a765ee4998837929961e3c3ee93f11b5e184c98690fc80f701a405080d107f2044c70794d9188101a605081cb00820774034874b0e9e1d1c3a487890e5e1f3c37687b900f6034434883f90226545c70793310b460d0c6438c411a1e0e2c6ca846f2f8e2fe418082f50936340405c85f91a9a2d6c9bb84a317760af408a82950d72111c2e695ef01b20564701411380ce33944d980d589663652068cd0d096603366ca8c8a80f71d243dc874f0e8a1bb40ad84a7299251c41bc933100f620dc622407b8806129c0e5806707f226cc43b8c3108de514417a850f0ce22f0ca8380b9005603449f2833500f6044c67140a1aa765ee403388b1128a251c06a893f022e54d493c80a10199045e0338920819b019c4a380cd1161035603389430966383c6ca89b2819b019c0e040a1894e18843a487b927e10106a9d97b900ce0e9406a88b1128e250c3ff88d5038a163c1ec80a1136654d46ca890f24f2126c25994d9127e1d3c3a3833517861bb49c9850f044e08a401580cd008238aa06ad53b2f7201a41d283092a6a3654a28849b09661a3408b80d513fe27f44de8975140227e41fc81cf0b1e18844f58d8b13ee17e44b286f5058e373a06ac11728a219c43468069039603546248d1b15da347468883f9035652cc18f8daf0c260af49868bc0835733ac6c58d090bf2056c2c7809b03961d3c3a3874503564e4c37a93bf0c521f7c23c8a9d087a15348df40d58396045ca28866f0ce21a3403480d51a1a31045738d0f07f2536404d858f19ca1d2c3a387491b161cbc3e787b91a0217e46a6958d16b62fec9868bbb057a045414a86b904865ada06ac11701aa3114185d4d90e921ee441b411786020c1c56540d587f218840e594510ce21a3403480d515d62b8c5658d8b05ea5364a838ae50e8e16ac43240d58c42056c0e5809b0b1e03546d7861305ea4c346188b931b16135c61f40d58136056c0e580d519d222246238d8b29662f0ca8387f7066a341c3a78087019a044c3a2807b29910356310815b039603543ee93f081ab163c04d862127261e3c35c86f5277e1f6ca64847b0bf217ecad5804101aa1dac08b4309aa765ee40338c8f15aa273c64688571916026c2c781cb0d1e26cc1fc8e0f2d16321c0ad86210612305497a95cb29662f0ca8387f70e9e1d1c04380cd0e8a4e4ca6487db008201ea184cc8d0d1e3a0464284d72a5e2e820e2d53b00ce24e44a38e0f127e18840e2893d1b1624820e2c067128623542c783072a76251c4a2868f2f7222c403485f90dea1d1c49095350383536448741bb894a0dea0d9c0850d5101ee197807b1ad5034e27f8248818f019ca6340618a3638ea01ec0c701a60cac4cb81e3038a06cc0308e7b1e3235a428e8029007a57546d08c0d1c4238fc03c95c721f205cc0ba86b11baa032c01a8289021901860d981c501a60c3418495d506960ed44cb81bb06160c3c6ad81c1016e0182187c9971c4635546ae83c51aad0c2e4cb8d6d1c4639820ddd569079239fc1f68e248367071406380d3036606ec9dc95d5081e06341859569181a0ed418783c91cfe0fb672183c585aa0f12185c30b1c42368473d8f191baa38fc016974a861706cc0dd818d0a360ed4016830f061639fc2b48dbd1ce10c2e4cb830b06120fb46db8e431c5a05d410581830c7e25721f6c2d5078a3984ba58dba878b265c185830d04165bca1dac99706160c346c48d811afa361414782d5041628f2187c997061a38347038db31c160a3c0ba820b12b507166d480c701a6281433b867f0ca6265c185830d0612071478c8e7f076a398410581df12ba042474f41c59e3e389c1e4802d0ad236f477341c1879200b44cb81ef0d120714184870f0b4e4b6a030c20d00c1031e033899703de0ed4184830f0482014c063836b133e4d140e286891ba20fc40d981bb198e0634a4e852101a619fc185830d0d0a574cbef855f04ca0a2c94b93e7038254cc25f94830789) (ReplayFast.packedGroup 6 0xb5c23581d103a61cfcac586888e7f0744bdc949b05ae11bc0e9835b040e05cc39f8f0f031a20846c789a52c15208693080071e022074970473f83a6526c2f580011e1d18f60e791be840f2084350863d0b8208ec92d85952f724d9416b846f06b6215c94d873f03a60b5c237846b2f7207440338a2b040e014a410c1d103a61a8431e85c104765ee49b282d708de0d6c42b929b0e7e526c0a4813310424abca33904f1f7e2f7c8798c1105d231d255dd31d23a128ae8278001293118f60e981d128ce4d9416b846f0d425f7cae9949b0c7a189ca9848578b2e3a949d183f12fbe4d1a3f0d62d19790d6e16b846f03a211ac1ad8abb09c6526c25b80390fc2074ca34435b85ae2aec235846f29a212dcbdc81d12936138c1ad962d03a6019c0dc81630fc2012c42b8b7910ca0f8c28288a71bea572242bc1d3036e074416b846f1576138c235949b096e058c3f0804b02960accbdc94d106b658b40dc88571e2a413c65e88a710665e5c2b095112ed628aa1aec67b1a5a4cb21adc35d06b61a0c0b193c89577074c0ca47d988de31a20e9c2d70282074c9e2806703125ee4237810908d61fcca4c41d3af720b5c237810702020504084846b00ce1b7c78681d3096e4f1455d8e8f00fe1f6255dc017073a1f66827949883a7019c16b8101020e1b7c44387d903a609021f3d4a907cd28e600780172461223642a96bd1c090b5e16b94d5276228e416b806b1be2223251ccd9d05ad24860e797aa911b5354033813d0d534f1412044539d3a058494c44518d4a5e5a16bc2d70066074416b8451027a019ca6697b90cfe00f4034840f0a0a205c8f3801b18d1114616b81d108a206fc022814f020e01d2228c2d7299a11441af878c88a3003c00b811b031638da1afc10702560b82047c1d1037e0114056808e85af3b0c25b835f05ae114c2288311096e126ca4d97b903a2019c3548a39023a443c1f3888d1242040408388871e1a118c34b8ad718f2248c6488c6b19620fdca8d4a3986220ad449084631932248c5988c91039e0bcc91c4921812e327c4958cad05e6073c349831b2a0a13e216bc451062212dc24d949b00ce323c6428921190e073c3108c8d05ae2f8455d96f528d2042451c8b2e9577323c1888db1221e333459742d7991a526c64784b7190e188422880671242073c188849b05d20b5c6d8910f17590b5ea4d8c8f096e321c310845100ce24840e7869317420b5c59786a982125e62229d79908a20c44a4d97b903a2019c0848101020e114c096888d1e1a17aca4c928120d649141d895192cfa4ac2229c4510622526c98785eb056a480a228c45127565ee44b88c1088a34eac228435d80720d721afc1d106be2aea228c4b708a65bac08f845d2c0e5dec2284453add62b5435493cb08a612dc1af8ae32c425ee40e88ad50d5203ac033934523ca4cec28886f707424cc2571c4b703a2140c285850d23ca32ea1afc11f03a20f9c4468101020e06240278f0d00760d7c286941895ab00043544acb8ce2513a55dc11f08b211742ff91e48d535bac25b81d1023e4e2c6cc81090202041c3548ef91e1a0d7ca0c850d0bfe5a72037c1cb00dd0dd602c8374953b0d94030836b00a52a165428ad529aa2ba2542ccbd15aa54d45744a3d928e031251cc2f3175928ae5c08b3e94330724317873e94031a445aa49938d2e60ac4c949f980da01ee34d807a93ef30544909719191926ce0a497811366285c10589eb93d60ef41e4912693d73f941dd8fde936732cc1058a16932f22bc4ee83f913c90846a90941307d64e643bd403d807a08424c2c03d1ccd25fe01e962492eb00f493242a3807a0a8a4adc03d2119252601e8e34928f00f4717493f807a42c249ec03d1cbd24e601e8ebc926700f47324741807a1d0246fc03d1d25110601e844091ab00f46f248c7807a501a458c03d2b79223601e91f6911700f47e54889807a407a43bc03d279d219601e8ebe90b300f45be444d807a113242bc03d162520ee01e8932831700f40c54839807a2e7240cc03d28b1202601e8edc900f00f482f403b807a00ea3ffc03d2d191f8601e959e8f5b00f46a747ab807a590a3c3c03d213d1df601e963e8ef700f4abb40e3807a038a3b5c03d1dd11d5e01e8ec48e7f00f4ac84709807a4af206dc03d01b51b7e01e8e988d9700f472946c9807a3f32363c03d2081014601e8050807300f401c46c1807a20ea35fc03d1acd122e01e848a8d6300f469546af807a357a356c03d19711aa601e87868d1300f46a94687807a33d2342c03d15751a0e01e8a388cff00f44044677807a1f8233ac03d0ef919ae01e877a8c4f00f43ab4625807a1aba2a9c03d0aa513ce01e84f289bb00f426e44db807a136a1bfc03d06fd072601e81c8838f00f40e345d7845a5dc22d2c03d1dd5153e35088388a6331dc49083f718d11496741939c8a2f00f434d862f0ead143e9fb800f257d13feae9981689c300048f7447980020c9a23ac4331e0110f601e85a50bad10ee0df971481cf039ca25441f80221eb21f6c0310e150f760e7858d013a0f7442a43c782121e321e2c56329f628621dad4851f7d07f62a081fc86f709b4780434b807a040408381891ca90cd6aec8a5a865f1a0cb99430f807a04dc270430d83960734185c06712150c262f185e50a290b8601e81d11c990af60ee932e852b)) (q (ReplayFast.packedGroup 6 0x17025cdc1cf09f12e4eabd870b8102071a119c5210c4e156a0afc0b70466057c6ef870b1e01201640280b69703155c0358d7696fb339c66040c988de06340644b55b04e3a94bf14b398b32165cb4244f98d264e8427c4b158a1a141c10191f896271bdc29e83f0961f0344aa74b0780ce5612576cd652f3d2bae7428f5095d308ec1684ae78712584216dc2db0c492b96345856095c7193c6bc4ad580ce5f92047c08f06bd2946520806702a206b433f4a41806600d40a8489d913a29043c6489dad064f1456a889d0ac2294244ec1db064e19c49e2889c95ab076c193867108ba2b549e297932e9227946528a7913aa329c15f82ef17464c345f24ad5a78a5e4c59a8ca705ee2752520c1db064e19c49e29793021217ac5209245113b5d2422ec11f113a1172520c1db064e19c40838ad502125da4b41856103b60c9c338810715aa0424bc985eb278a4bfc8008d7314824e34ba48b3504d22792520c10700ce01d4bcd804926825d2489889e504164ba2435ca2f14b629044358a4c8d771aec3f44ad7832a3ca405b4ad5a6e23f5c9904a4fab160b82515c06b00e2379a506c5b50db202fa501cb79038d27e640089c293ef17ac78046878ce219e434095370d0d079e0f3924e93d709bc78049e782ea219a4f2c9e523b11d9e9b9876693cb480428e934b23d640348e491491c7600b488d43df87be1eea411c51d22590bb6012851905d910a68ed88230851278ea3895271c0906ce34b86931a7903c601580f1036527867c69247041e472a074c0e92d31277e12e96ef04c1277619186a692033774b928900939700049fb425984b203424a9c2c712a52166363816510b124064668919057624024dccfcf21760f2486649ab806604dc4a380da934b0f4482780b686bf0d7c0e04997af0240248a391f123aa258e03c8eaa8ccf199c9a848bba1323f1c01688ba927f11b430448bba14a425c7e390810a3a22ec1e4911a9177147419e90990776426a457c89309a1228e11391748faf403c05b42aba6920d8c29f82aa8ecb193432781c8816f1d9405b89e113ce22ec4f3896329fe279445180b713c217e48bb87d70ea222bc4518855149d22ee23189de9147228c457c9b9115e278a451c8a313cd02de4e589e308ca02da457c6a528a2272a05bc9e71372278c2359805016e228e1638962816f228ca81805900ce22bc05b88bb13b9228e45188bb9b16272a451c067115e279415988550e9a1f044ee89972922258a05bc09d016e20bc4f340b787b202dc4cb876593c653544e543cf835a0f3c14541ad835a1d921e3c001078d2286660972319b1227e0ed811d1a910dd61a18374913b019c08f938b27ca053c02593450189226e3b588168bfb005c2fe489987e206fc22e489797422cbc5f0824520010cb6195832d24a9225672c909291272e6c2654891a97a11c2447c1dd1b951a2e1b5823d294a4d144cf84ff0b2a14d429b8517028a1a2c7349533031a00cc0b8867e80f701ec2f5447b81d63c221d6c06711750e664488151111e3b041d695210cf2147c499847b29aa01c4035802106a20e642b843ad912205444478ec10d3608f426d81c9081a18bc76d93450a6e267c01983ad07e745046fd43ad91220544760869b039208f476d899f0066223c31786b100ea011484e851f09b624cc274840d0a6e2964ba493450d1651f413383ad07e64fcc4a78d7a911f08f474a899f111d224676081090216040c1448ea90d3608f434581c90c5e3b6c0298137268a05c44ba488f85163aa4a18948528b51eae50689e2889f113c3d546ad8a46223a2a0c2a50a82081400c86ac911f175413f85ec90db003c00b801912e919b60968b068307060c33647a183061e82434c1831355215e0c196ac9043060cac647d983062ce235cc1830d711e960c187a48f47060c3d146f583061bd23adc5e30bca3852359ce4928ed136608382e080a3014410244d5823a0b82217d0dd085e05e423a90d688a3329c4ea84ad19110eb61d684508963546450193fc881b147c34285148703076cabe4349831a4dca0c1c18311464ee444941839136228401684d511320f240c1889d086612c4aef41839142226428e8893081a22542e9889b09b213540c1889f06922244359888f08620e0444b8d232b7211fc9ca834f190d1ace44c8183113e0d244488893081a225444d88a10a3a174c22495b9162a225a1a4c89b114200b41a441839126103444a889b114222641e4851d005a147c6bc863f10d205d40c1886c881b226c450842b081a1acc3ad87eb11311dbe313855e8ecf00c403a433f8a360cfa1a4c3490edd12c63ad817709610e061d883810ece368a1a4d35906911dbe28e96048e7f01fc49f447bafbe574cc0b851f2a925e2c49943b3846251b21d6c3ad076649fa228d02124f50f7e3b7878f07be199423d4427a78e1f6a212c9eb19650d6e1b58e1285d301c40358e8f1c6d0b5e4fc85ea840f0014212924483a7109c58e8b0f05d22d8a0c8c9f7190906360e9819105ae1cfc0a497b908de11ac033818d040e4f14a4c4207a93606342f58abc831b208416b873f08de11ac033899f0832081cbdc835b03a607440c68d8f209d081e0e9845105ae1cfc0a497b9040e11bca4d95110fb23efc68f8c6926ae5daa3ecce970fb1208616b820708de158239fc20705ae11bc2b081d30322) (q (ReplayFast.packedGroup 6 0x28d44088b3e831703a40c4c03b08a5058e27e8888821303a401d81d11a523c3a074c03b031a074403380e9064e22747878671133e0424082816503120a2c7348162831300ec03381d101d23c3c193867115aa4c84a33889d031a1ea40b1c0332f3654ca084c03b01d23c3c44e813303a20c9c338823102125fa4157410983a203a4193867300ce00ec787823b031a058c0c4810917822c1a0c4c18d1669058e4cf89de8213566c5fa40e981d2052411d82cd059e058c34f865500760744a33958b1112566c084416381d2052411d82cd059e00ec0ca85eb00760744a33958b111204260c68b35007606340e8806721b62fd4ba48033160e5e6c01e845681d30b3401d81d128ce0c8c11881950212131442c818d059e17acac58889020a08ec2b081632af22d74bb580e90b8641d480085eb1e024bcc8bc81e72c55058e2f58163024b049478041638bd640041bd910d1f2608346b94125a00209b4927410983a20b3c01d958b059a519c4448105047615840c68067304e04245fa94ed23ce413ca8890cb246609b48d34109aaf2285c595410780765e62080c69f26fd023e0ef89e48077041c08481ed0a0e141428193b900ce058c6b793fb0202063401d81c32fe2195c75494190312023c0a0813d06fe4f947868455271e4cec11d893b2762413c6638efe811f4ee4084803b0cae062408381ed0a0e019c0e194191d5206d4bf8850302c635bc080818d03a23c44a78808f03be4f94436897513ca08144509697200e251c029403b820e04240f685070a0a140c0b1810103a200ec09f812f028204940c486030316023c43b83271a5619bc0c984bb271e5a3c827973b2841064e01d8125025e062c0c684c7032655ec7474193831a049426383a5020e04240f685072832074401d81410a06180c0c48877069604fc28293fb277249840b18d6f02e600dc00b83a303263e4c79e82e91ef23e547b68f611f325c341a242e99ec62c2a15ac0791a11064e9308193056a56fc37e42b5a4c23cac01282b500f22c2c946931f2b8e463215acf392295064e0c995bf243a4784b8692668327083410790fe824b00ec0a0813f020e04240f685052772058c6b793fb031a07440c9816102ca0494193867129e20ecca3f87ed07aa40fc943913525e24bbc85b8fbc824b041c08481ed0a0e07440c980e9219200ec0a0812f027e4ee40b18d6f27f604040c6812523a24aa40e9412583be34ac9a4805506e211c2047c141027e041c08481ed0a06074403381890c0621dc7be403b820e04240b18d6f0202074401d813d0256023c09282e100d6012469582b51a1d049609e8d6f110e12740ef813d277206e44ba807f200e55ec55d408f807604ac09e93b90212019c0b18d6f27f6041c0c6823b113a01ac17484d9011e55ec49d8f32807704249fd812500760ddc44e403b82120494118937128da074411d810703da140c9fd93b902c6040409685851dc23a3c26c807f06e64ec401d437386e60f4400d94208b0b4ee408493fb02c60404083818d00ce1614786804f06e63034ac291288b0b005c0968107021207b4283850527724fec1bf818b02ca03a4210947f0fda0f54a7b92b9197d04960b18d6f0202041c0848125110e161409682d11e1619b22c2c107021207b428193b902c635bc9fd818d03a2054c9c5811b0d0e0ddc1b04125820e04240f6850303a2019c12081250b0a014a092c067048204249dc81631ade4fec0c682d102521a1c37b8125214e1702343c373096234420b1c10900ce058c34393fb04825e54a9b46878d0e0424166925e8d0f1a1c0b1c1630202041c08481d1110e54dc16e8dcb0c6a28fa343c1630202041c08481d103da2eac281925f0d0e21dc9904d2ba8de4c82688d7492489343e2f584b123a134265028d469a0f144492b87569a030e2c1e8496b8a0e25aa2a0c6710a810f761fa83dc99eb1a54b13470f80521c3a0bcc0ef02f133ce4f59048891f06e42474cef802237ca572c36b15c906ce34c81b28bfb003c2fe4ced8a42510259cc23d1671282611886f691e723cc5044949929228fa194c3a50651200e1638802999f146c6de486582ca219255ac3111a6d2ac61dd8e1c955b0ebc830493388c246122d2c51f126502e60e580b8893b047424e444d889a1692554c22720d52a6e12782a8952744148f74a7d870e02c252bc41916c128ae11586ca92d714442ea9214919b3784a6880528a4b1494b16486194fa2ad45568a2b00ce063411d88cd12d62ac40e586910ba2025c17b8a9b01e621844418a5726fa2aa253ecaad2aa229f2535d5092eb928ae53e8aad031a28ac556955114d52a2e86985b121a128ae55686a128a229f226fc4df14564f52535caad15622ad4535896b00ce2334a6c94fb0e922a2c3dc8a93106e2aa2549c4b31c1e333c5494ceb848639ba673d4e90d5a007a672c19929b1338e0ed9736876b0ed47914ccd85a20774b8946058c0a02da402c1951009331ea4d9748940315e45004cb993ca10c445d4cb3812e307c17889d8991b0c74a5881b2990f12b43fb4c85a83e52fca5c4c77839a073c4544c0d86e635ca602d6d91071300e2aa93cc97f72c84594947113012f86b1789e49787391c9464bc180665e825ddc5bd08191c2e033894080433c34010870b26592e864a393768b3316642ca859728c65b725ced4db2ea6) (ReplayFast.packedGroup 6 0x40a490e915901ee50a423a8ed7249503de2b4851d06560f240f187eb1bfe4f5c3aa875902ee4c943d994110b06089442b82910a5a1bcc5e440d7831600cc06980d700d2272c000813d038a0b342838f0102be03dc88690291cb648748ac81ab0a5600ac1e487eb065615a46ff93d7269e4d343aa82d30b5216bc6da825f10ae171c80040f7827a3c0400080331396034c07b881726ce176c800826d03ce458427e903a83cf2aa44518175056903de06980690066272c0af8507038a00040f38f0122c240ec01580f70dba2af487c40f79e0200ac0ba80f901ee0dec06582612001079e78080d3212a0cfc3af86e30d9e079c7f88569157a333c82e41e78792433a0afcf010dfa4ba483a9179249e089c32540d783b600cc19386710cde4c8413593f703da141ca50900128f6057c9049139249e079c06b415f83b60c9c338932104d619bc01981ed0a0e528480093f724c222740c582310472057c22b8f01035a46440a78245019e19d408c80972ac650d4124445780d626ac93b8c0482bf09ac44e806b03b60c9c337823904621aa4bc9818b00663b3c00d814f08ae03740708499101a3b241eb815f2495115e0ed80331d9e053c135818b021909ae0ed8327113a01ac11c82310d525e4c0c5814d04d604ac5d0867300660f4401084d103b224ec96743cf8a5614a488f426b8066227403581db064e19bc744814d0ce24c840698f0105160f3c3d4866104d64ba483a9179249e437c0ba8dff251509ae0ed814d064e19c4990866f079e19848c88033113a01ac0d686751d120a2c3d482672f26062c06985191e024c5c1358861256e3ab2135d1192eaa47f4105912a84934a0430691e081a7034c56a913b04d64bcc12481492416082c09f8f0120ee49440ba8961031a29e2135c03301a62b5412489cb293a148409f80751c26051426e8561051616fc319876e84d3071c2799252849300cc06982491396148444e80e9241509260698ad5227611dc03481c52d0e04f478084d925a9034e946826b0066034c979824903da140c283925109ea04f4035813724163bcc22b820b012e44ec13484551292400227ac13f04d5092606992f304d6000490582492276082c09f8456849309ac928827d2002034c979907700922e848bd92bb1dde3b1a069c26b20ee00cc4e5949d24164b54133827d24a245ec80082d501a60a3414794892275034e03c82491c761d54992872101a6087a124c4f509ee087c391824889b345ec928907700f2279a23bd2f31de6482c105886084d74a34780826b06d64bac83b8abd22f6494403c8753106227b2135c47724163c040358033140a1364800826b019e5d54a1a92e1178605149058f01200209ac145917b0bb64944111907709fb0b544f744d9940a11dc9058f0109b211b420d92e12eaa09bc92844d9940a482c7808e4724a241dc137963288ef3c04017800302924bcc723833f0ebe1b8c367925120ee2af486744579de62182229d29727050dce236841a86bb16fca20434b92d617b21a2c0df00760432032c00100ca003cb0a42fd9e624a8c7d542ed895e3c8214ac2952a290ba62359802852f3aa45a3424599e6598a0eccc851d35070e0e5808b1401068e163854d10920c7c334982a83374f54a29888e833353640cc94ca832700ec787416183d65102084c2cb1d4d01f60c6807d1646000401d90b928163674044c18d183501f601d8e9d02ca0744959819500ce063448a817304ce042462181610c7e1314614808900fa39a435694ed16f2070c44a88731a5e10ac2cd407d80763a740e89467031a310c0b08195098a30a40c9835104ce4acc4f5837b00fa205c5b081490336097414c881114cd066e24a887280fb01f400d4193832a13141338193171601f4a144193898a53b45bc906c82c300ec74e8165032a126c0e89467031a302c6298bd70076310c62f82670c5231742f593f10fca1d140ae84032851042601d8e9d03a2063462181652566519c0848c0b284639a48144109988605840b292b3032a1314614810900fa39a400d4109832a131413390e70d5a0424a7683a08213508c76f826d1ffe21cc1d78ff6820f1e2c36b8443034e066c0604105895e523417a954482030a5c79b95d11f7503a6bef94430f8d001e01d818d03a205cc0338311047603a408482cf059a062cacd85230a9640cc083800f004611849d985eb00da044c0ca9467020a218c31f869f0202131424d8865040a064c0e18cc111fa11dc0d181d9000a508c850842b000e48448808f8505da48620d1cf57034507665f7826d048a0b545d88a430a9a42220e1cedf20da033c13680f503b20bf20c9c1c3068a0ba40c94345868a147428c918c868b001c28d91bc85d30ba4003881d235d0ba61748a8f1fe90ba640e90a32699070e44a8873074e146c40e859b1ff62ab48ce41a3812e23945818b4514621c541188ab683273f1484781a32121062e08482cf059a0acc074803b03a250cc11d818d00ce062c0ca958b09761314a33929911120524236893903860dc4989819305d2439c7a688110176218445e8a3485d3342c5ae419397ea064c51a41c3929a14841b2954b10e9064e1b893132251062e08482cf059a03a401d81d1286608ec0c6806703160524236819528ce0414ac592b32cfe22240b2841906a21a7c32983b310ca0d74827893b17ea)))) (q (q (ReplayFast.packedGroup 6 0x46cc7b991ad0ba6570c049844b232e018c29187332302082450a90ed23723564126427b84f617aa0bcc6ad02f10d3613f92a082f300bc37180f5001603e4367834d01de205c0bc8d450862412ca89906a869b00bc37180f5001603e421586cf069a3bb422b92e0869b0d3401786e301ea002c07c82190d9e112483b951307624aec6a292aa889303ac23984571e7a41c46a29051287640dcbf5434d805e1b8c07a8009001603e410c86cf0066034c23b841b01d6112422b9071069a120c1b58067028a19fa1a6c41b08721474821907120ea14a41a68d450d5650ec750447781a63bb422bc3c92a25086621980f8815700ec3c6403f8ac20dac01f93ab00ce090410c80ab28a219cc676822e843333b401989cb00ce15841b5803f27560da4120951700b2151c23b904f08ae136410c87050e061b5c3a6849f244a308c4858997061a4dea24fc49f126e13cc65b449f811a127a279d7cf039e578466e44d985222a0446297cf14b9127e0c680b688ef15841b4836b007e4eac03382412a2e25341cf4457a7560ed43389450842f52744e5814c807f158429080692e52522401f904f00ce0daca4e83c70fe62534bb292f710e2134206fcff91a5e46a201fc067007e24ecc13836906d6545ca7080712e06037c01f8067304e5c0c22b8baf12760da4a8b8ae103e20dac02c8547042e1bfc396956b08ee3324428811f0ffa52da23bc067007e609c03889ca88af00fc033982712760da4a8b836b08ae45749de88a113c9115e033803f304e0da41b593bd2e06228422b41618642235201fc03f00d631ba01fc067126a0584a4e803322ca040c5d0803f007602dc02c81cb19ae32d454391b119b105860b084758066272a0b0d49d08ea019c8c8847704821484b528161045d11dea4e803308ea201484e947d09a111d61b5856088af115c033893b304e0da4a8b95f500e2037e49d95170566090423a8baf023a3d1c44f8a0701be5c5a23ac2bf29ad115e935922f20aa45a4963802d10450c6e338889085230a444b4818d15550a46555847514aa0a4455188610bf22a64231817308ae3d3c18d82b3148e047423b8aa726d603bca138a7a88ef115c534847514aa019c4658a9910de2acc25688810b6e1f9a18dc86108ae29a434b817308ea3d3c52a8291154617e454c846300ce232c0e5831b0fa21d3c559874510de211c553447585222a8c43085f91532118c03388cb039611d451b8aab08ae29a417882c32bed11d6555847515660a4455188610bf22a64231845714d21f4417a8a471d464c34553867902de5aba23ad47d14d20a4455188610bf22a6423180671196072c5e38a472bc90a46555845714d211ac0ee811f10c211d415982c3148e366451b82910c32181c189933d0bfa042c6e1826888eb127c03388cb03962aac22b8a6908ea2acc54c84ad08ee2a9c17a948d0e9e1bb40c2808b14f60354544449f80ce232c0e58aab08ae29a423a8ab3153212b423b8aa705ea03bc6cc82b3175a188c9be8a5488ef0bd4349862111062eb407782b31b3111d61748aaa88af1a94a288a7a868334541638a96856b2a0c1638cc4852311ac9de41a1983e0bd44ec410f821e2edc0d0410f867e0a446108c9917d632b44ed85f908c6056c15a93fd068232ac087808d06ab0b1c53f410f880a1d2c3a787470f121d149c985090886304c5d481a7021e186c165824f15360b7c0f793a715bd0d069fe8cad0bf230841808067125a073c11a943d15be0b1c31e95e10136151c1a08746856b3084656869713b6019c496815b08c617e418081cf056a32ac11a8a7f15be5ebc31e81d701361d1c2a38b3b06831ae494d930d022a2ea215ac4630bf2073c4018a7e85230cfc033849f05225bac7ce82f5056a2e6c49142b599ca5252148c62100ce0a4445689b713b227444d486932b1e17e44c182b5133614246fb823e856b0474165930d049e2a6cb8886791a3e0b7c0f7810b020625cc38f971713990a460338291292a0ad43cc8c1f12561d4434982f52f5d0cfe2358acb2c950ad6a4a87930f1214243c787dd0f0210147518837086a4ff43f18b8d01de093c68f4291982e073417a84f88343019c9d58e8108c20a4431081a11246325c4e881cb0ba21a3c0ad86ef1661068620282b50342056c4ec85f90ba2110c4c187852a5e1f2c1aa899a856b1014a4087930f12142415a952f13350ad620294810f261e24284878129ca1744a978b008523276c2e88b3b0bd603cc7808141278909ae11a94de84bf00cc0a2976f2f4109263f9904d209d0896700869f0ca5079e28f88df08a5078e37b806083573f44922418b80761d9a0bbc49d2b25057e31193211e8e17cc12187370f49035e11882390066076c0c580d700922b5487d94df2fd24ab4ac997930d52142c08e81fd242a09f444f83732c4603ee5c983d081af062c0ed82310472034c06b813f02923c04bc986a9064e1a34338932102be05dc0d5851d212a078c0ba83c90fd637fc1a0875f229a002c371826f01f5078e0698ff10ad2078c1b58abd20ba333c83a41e38ac2441483a41ab827e3c044fd8175207505de78080d302ee458481d8175005606ac1b58abd24e6498494585b10ccd06ae2b097bd251505de78080d308ea06ac0bb90e71dae41c20d5c42b1e4e3b5c8b8417787923c040ba896282bf3c0406991d1221a) (q (ReplayFast.packedGroup 6 0x115426d8685127e36c47b3845308da2064a3e94d506f217cc31f83650a3e2b9c2b285a7093635dc0f78ae500ce11842a381f7004e084c18a834101fe397438c87010f9e0854430860f0d2e299a1a0caef15e23a1c46b840521410c5661b8a91058e33f207fc0ff1cba1c743a28315189a314c3f78bd6862b0c5405d895311910c56a119301062a0b1c38f8d330c523022109c3411885009e57280df074a151c2cd8027152e2a1410987050dfe1d149c98e5d17ed009e45d802716d647a42c0934d0f6e4d6c80244538dbe040c0b8440d95ca147cae987332305092e2b785bf0c4a0a94683421187721f5a06fc0df294a4a5c06f824b0ac2037ca5285332fbe14343a085350b7e2864a5e821101be529429997df0a1a1d0419784f28497037ca52850d2fbe156428f85612c22145c916421181be529429c84fc81bf0d94237845301be084412584d109921934327847f1b72189c20683090b2e01b2125c45306a2577494b82b503cd037e06f8211a09e084206fc45308de084403380df03ce171c11d91b72f01037e22985af03ce349c826846f042217f425e84d105c618fc11a85550b4e0dac7d5912f26464ee42e385bd056a18944dc80532f021594137854127f2037c14680cf0afa57ac36d8721048e092c16a91668afb26e47da8d3f26be15f225ec45303ce155425e865a8bfb114c237866d098d16be23f8d23003a0e72229c7f3042316bc1b2860308de17f40338211236e545c54e82408423114c033846f0d0e08442d745fd80ce11bc34384530b5e17f4108c2111db64f02108c69f06ca4e0c49d9801015a08422fec60308de114c2d783650a3e1a2c9c196a5129a198449d85350bf91a2e2308547153a1a2c35a46878c0616bc230854703ce2a74237823d04761ad48db868a88a7114c2aa865babba0ad2301c65b08a6196c9c185350cc2253428f96a50b5e0d9423780670c05196e2d7836508c216f42df8555081a196c40494d5047a0acc2a386870d6a08ec345c9352f4e37f2343c5bd07d60e4c336c3510991196e2de85550b7e103428f87090c97548426d4603927617f6a8b824107d64e6491645b78d2a16e22d7c5af06d64ee440281e70b4e16f42df8555081a202403d85650c7e09fc2c087b10f6a4c943ae85b72422461c8ad95a7205d16de28e880f1bd23d122d7c5af05660dac9dc8fb51e1e02da2d7c36b0b6e17f42d7859a8bfb171c0a081e71009171e28f85bd0b7e1a1437245b7800647c22d7d1d50052451c28e87c30eb2402487c91c68b3750e47bc8f810b361d6428e93b91eee3cb47ae8f4121f1166eb048f2c8b0b014c6c684808b07386421080e1085d159e1eb8218809b005c02681710dbd14f629094428a5b536c0f18017090914a63f983c1043113f6345805289ef16941eb44f38282413c402449fa6ea4cea138c019100d033668c80cd0a5213f468d85eb046213dc4fe852916be0bdc06681db05220b1413882cd23a109c654284f713fa14a45af82f7093e0a445df827103e22ffc0b786c72219127e27e8d0d09ee127c26584f713fa346c253852916be0bdc2f5924a893f0334a9a8c8a819b322c689852d00ce250c27b89fd039631142948b5f05e20a4416083170e9e1bb40ee846f09e6346c34980cd093e072c18b874f0dae1bb404580bf017252b2296c067128613dc4fe81cb188a14a45af82f105220b0418b874f0dda322c2968d1b1a26077423784f28a5b344c0338291188a03344a18c8b00b213dc4fe81cb0a522d7c17882c1062e1d3c237852d0116127e10c8d950966127a296c6ed030a03bc66681508a53346427e8d1b0a5213dc4fe8c4529b21d243dc80cd05ea1a3c296937d2d2a2ffa296c4fd1a3614a427b89fd188a019c06682f51286072c24f45298ba2344a293c0592bf1033624d80cd1a2513f6689869d28a2322a279c4f713fa019c4a184f309da36b424d8d0d2b02086227bc18d1a2513d6121944a89e7507464544d98076065224fc4f91a19120601d940a88ef196c33285b888af0904a6d975310b5112621787f30431070601d81c08873089c96443b1a63627ca1afc63f13ed0bee2d596a8856b16fc5dd424d8af20bec633421998d2330410c953518490866033892f06220ad466094d503ba11bc66194f70482590465785a30166600ca6680c926626004243839300a24bda0c7c03b031d05e6035807106bd03e601d903281db0774235957c80a308ac6e5805081270464076406383fe0134589400b814235c2004c6e301f200bcaf581790862002407a800b0d9e46d422b8ffc8013002437180f9005e57ac0bc900101ea032c005842b04321b3c03183b115ca00bcae18e69012610e4239824d1a46112423b90e921e243ac2b383af199d11de28d8477209e37a223bc7550eb21aac3d99363232a466cad79192889346848779199237a0edc3b497ea849b00bc8dd90ed232e4d8c3558755276e4692031c0cb00160ec4ae1846d15a9002637180f9005e57ac0bc80f5001210ac031824c87633fec22b91ae849b3dc48d7851d234635847fd40638d8a00bc37195eb043203e4218842b01ea002406581792002018c00586cf1a4609347fe8f9b2a2509362918e690902570c2e9809315c6112c39981c92692168470b853d03ce174c2918e171c2a1ccc6bc886f097212f43d591951ede5d1c2934063805e) (ReplayFast.packedGroup 6 0x1e7228fc9e508d65c6453a4331831a25840e781dd0d2e0b0c0eb96bb012a579453a874914ee198c23587b909da191453f4273831a25840e781dd0d2e0c4423086d10c0e117415982cb2bc228bcb0e874b05e203cc0e4872b04e61a74772824306623c0457f903102ae02cc1bf44e9839a164218ec6231b4d0c6e54d8806857b0c6c89b831d057a077408e82b304fa07ac7a381f715da4dda198c96114b650f46438a7e86372b5418d431daf0629e218dd13700ce02e415993210d02267c019888725b50686586810e81d335c4b4e40bd949a0b1c5f440b985664cd405c800b183e44dc887823525364c345e6823d121204741598ac91fb2026c6108623017a12043f189b70cce05643ec86e70fba33dc6d38c110082306a05ed29b15aa4c8205cd137221e186408e82b303d6385c0748bc72536170442d93210d422b5424087e30a3e29e2005c00b194a002c1638a7880170634033800b226e0acc887868503420b1c53f8961287a53643a786ed0dae0c6c53784af011602e40c280bd01de149a18dc18d12c253643a487b9008212b46d388810c42293453b930d2d02093c259831b09d106860e7818d195a06844ec8693063a1d243dc833118e61a1c41b8c9e8d0f019c2a78e0f2a550cc66568693039e06340d0831d0e9e1bb44ec808b19ee0cc478e8be8801744dc159869d2936019c08e97d303ba52f4c01953b093612d4342868718e60fec1fb8ca919024e8c00597df268e280a343c697058e29bc4b0895107f6022c53d97392746009c00f8a4c8d0b230c163892a8cdb2964ba446678396073c4db465b9e9a02ec873464b94e2230c4b0943d14de022c7284641915a242449681991249189e033867e80c7545c0314603803a00446c845fd97260e8a2b8c5eb112d1546ba4847113c90f062fd87a2853b17f440b81491e9a08f42d3829d146a23bc408800321ce02ec039936922dd0a7611d8817092a1544168829d22060f04a994551902e05244088550878308ec1e085bf0b7a155474a855705a214cc14e895b0ae218dc3bb4495892a50a22fec2350bfa134cbb545fd8476205c0a48551046a151c40887972cf650a4aa0818d08de284c9fe4551902e154451a846f145d154611d82d1051a205c0a381491e9a169c2fe9001053250b4a1486032ed649842a84603939616fc2de80130aa62354131958b003e25b22fec37b285112561bd8495072117a611a8cec8bab055428e851b01ea4b422e6c1d51175171e0168f048b6f54448f741d383a6519c309439b87360e7428290468b0313249cc84d08afb5bdc632457ba75233d2090c20d0241156e0d5906d0431036616a80d88ab315e453544fdab1208620fdc1ed12ba377c883947b03f613f206cc0d91415150613385ea868b09f41a2453b8c824b3a295c52b228d14ce28a8553161d14ae8b5820f1ec9147e7c3820f2465145e156922b2a425772126d7472e8a3d541058fa8847f4e143a587cf047d01ce939853b230e456c938902f01ea09fc937959b1f2e09342a5806500be004c88882d3262214ac10695a5051a01ca126c53b230e09fcacd8f9701ea49bc2ea85230a6642ec69f902f0056456c90892710a3e475428b820f05220934169959704c5093603c824d1a8514ee29990bb1a7e40bc015915b242249c413695a70e221b84af54533a77249ca28fd2732422147c8ea851722b649c4817823b046a08f407a93b90a464a6c85d85331fb209fc6bc9187231249a42e693328a67148c0ef81ed264225ac007845727a5147e93993b9217634fc2a580230022003c291800122b649c4817823b046a169c168811d01ea49bc28c8667074a413cae0869b0bd239dcb6d8b148a2f09bc93993b92175144e1fb953e89fb5e5412044f79b3653ac77d44f383f2094471e44e989d213ac33896c489b714ec6d344bda3c203d48ee438591f6022c1c289b68873062c033803100ea0124a3e8439133e06d4b4b443980ce00c40c5899f00ea01242f285e328fa019c6cb824082e3267c33f934502e110a60ef82d117c1103621c92728723487418ac37b20010ad6413851281eb147c07a85bd2d4903d603680272772054407a831483ab265c8048175238d03d603680271482147c0f6827f277205448c88dd107e20e440358d771e8e16fc2aa82b501ea0e9482787f31a0e16bc42840f5804e01b49dc919102a237441f883910aaa0ad42b285bf0d0a5a0ca6a85a71482147c0358d7703da09fc7a382670156103442881d508520f5c6918d79019618fcb5580f485772ee415d8c3a81eb22ec4f284bd0056136c0ba80f50dba27ec3d984310b02477a26dd1c723823a348e744bd91764014809802f197215ea214c0b71f7e16bc807440d856a01b4b4185bf004e290428f81ed04fe3d1c9dc80ab0c12341c31284db07a2269477184cd076a403a1c8c02700da4ee40a880670a3e15849a297df0abe16fcc028627090a0e7c8278c6e868308d4afa4315862a147c01f894d2d4a13da036c5c7004e34c4000959b29c601b428f806728825d9496d406d800208ec03643158a3e4a5caee82b50ab5085632785ea842710a445d41e7839e073445a40ff8b1a16da06fc58d2712534a03dc7f12a29009e06f802703ce0f5a013c40d0aaa16f42df82b51012192c2de807b0b7e202420680df0aaa0ad4bfb862d0ae20e4457285c700a6))) (q (ReplayFast.packedGroup 6 0x22ec3d7826f2ea20862074cd7105261a842e085950bae164c2c3925b25365354129823d268a03a49908845123a2b4c6398c6b173e4a442fc8115084d0a4ea6a804c84273b44ae1821284a7535411e980504a60e9400c86a1209e0efc39f839f1a4e5704282876e840708ec60d8a79194a0b1c158823504060a4a158c23b183629e465282c72fbe574c2a8823d268a21d435e899f056204fc1879607298a59b41e642b18d7a0ac429091148563047c22f823905150a4e11d8c1b14f23294163929b046a564c2a882b105260a3a158c13f026e1172149c3d707a235145c48c8884074a6c11e9345023a4c8450380490406216c28592d91c661542147d29b047a08ec4cf801929e20a2c0ef826f051b091459a426f8a9e01046cc8a5684db08f4129c5971781092e60f89d905ea471a11cc3d71a8a0f4210ac323059e0b34158420b80322a4a0fdc2352bea510a0dbc53b246d013611d80b8803308d42d3802f003206dc0fd821500e600b42ea83c92c121d643d9935100e615fc27d804d04164d5c0bb420ba2d6451c872820b0b75085600c81fb036e08d42d3802f00e6014c01683c90dee15fc2b4916b0a5639f48b141fb836e006411a91f1047607ec91180b883f707ecacd92d483f74b5400c8235036e5e5411e929b23e208ec7ec81fb2a6e45b491a92d104fe4ee48d490b905aa0ab4ac992b50416449a0fdc1eb006648d49688239224e082c10a81fa8473564c80c8215a6ae4b520dbc1b725aa00640db80730baa000401793b90a963ed4008916d00f22c2c1d2904f0fe60854ae041b7803201cc017802d046a08f42d383c9036e152c207823b001e0a6c039800122d63d948a9870f21ca01949e88457096106de01780730b4e45bc1e49318803314840db8019230603d42d3802f000601cc1e489cb0046013614d916e803308d429080f50b4e00bc2aa80190002000c69889cb09a601cc01183c90afe15942de85bf047614ca00cc235036e014c00c93fb0a42155413e9107036e03d48e28103006a53549fc94db08aa2bac90a96750076013436f838d090e07649674019836e03d40a8846d00a6134c9fc94db24ea094c00c87af0516300c13380f502aa01cc23694d50a4209b41ae824b25860f4492e41b7846a06dc09f85bf0b7a1484034949d0476538407a9805078e040c1cc823900d6155426f8ba1209e0f4410c894f09a257ca11cc1b7027e60142df85bd0a42374407a97df0cda4b220dbc5bf29c252742908069006603d411e828b04720dac0db81450ede18cc33f42398b7e1484034949d0b7a1ffc07a828b29c23744019823d2322545407a840d04ce0554039826d0ede4d1411c8485209e0862136c5a7005e300c2b287c9219a3ed46a54239847a1dbc9a2899f1c260fcc31d826484370f4410c417f842a0586a76893c805f05840178fcf27724172017c02f203a4024817823920b2146c137975520a6417480e900927723f3c137902f0472416428d834d28ca3fe2017cfed201240bc0bf85db20ba4ee47e784330862415c82a802f069a3fe2017c52315c640749dc8fcf04de174c82d856905aa033c01793250e42086c9ed824704424114146828f08fe34847ef801929f209dc102402fa03a0b54817802f0ba6148c82d86db0f6257ac0b9826d0c7e179a136c5d30a4640bc11c90590a361db43949045074a11fcadc84cf0b5e112c70a876482c3058482e811302ff40bc829905d085605fa0b0c001047241648178fed203a09b4169937d0526411417385dd02c2019428285110ade3f7c034936f1e6a0a3435d42e7a0b615a482e902f074a416c11c90590a36103c9dc854b1e6a3f3c009880f1cd2414cbaa82f710390a4e11c9059205e4f6c388905d0eba103c3f48f3482c34df403380010bba01941cd83a1268e58b498195ff274619ec0b0824084db40bc11c90590a3641749dc805f1f9e3fe4067826d286908e607a905c836f14841ad417fa7723f3a082cca32dda019c494808b062205fc0db82f105ce2cdc5f38bc7226e041449041b782fe5bb40338929011653bc082c09d020a31fa0bfc06712520e941d8810585220774b768ca9039a0c441638cbd2bc202cc3a786ed020a055ca8b8dcb21e9041605980671252022c0ee81cd020a32ac34e80cd09565b8c0bf9739166e03bc5f393f50c622f1cb16944b218606dc20487311afe052a0f0c08b0a2505f60f083ff02f9078665482391252327453d84e91956526c0f089d718e24f1411881cb066212941598adb0ba254bc0668b37174a03cc39d81f102fe2f9c375872f09ea0a4a274cc9d09d206344eb44e9995208e4494833109d2174459b44e98396188434786ef01990ffe11c89290116217c638433182b2056c139cbe726fa32720bec17d02b24df45f3417d94f608e449480cd04e6072c2e88b3701e605f437586ed0f9e1f9438393ab1956118465482c509b509ce9e2886f19560bdc1678b36817b0adc1ff400b831a1a5c1888961001619e430d80bd0c5e18c453b8be30df22934bc687f709d203cc3a38a2f0e6a5b3480c40bd92c20c4453f943d29b254146d3400b831a25840e78697062209cc1988a2f0596147c05c800b057a0a4450d858f0a4e29fca1e94d9095a13e454a874714ee182c4108f1d0179149e1888273066228bc165818d039e5f4c5e38a7510de2934bc68a770df2) (q (ReplayFast.packedGroup 6 0x371c11fd29b0172094a0c5c00100ce267c6e380330ac203d48a082b0807b062c09f813d113a04dc01d8067025600cc56a828904fa07ac03a867f0552011411f92db0ac20904340867b2c2616840b885e1091a00f41ea87ed09d63efca889064847f04f40748ad500ce04ac13e82a91b8e08fc09f889d006644dc09f813d113a04dc01d812b0aa2114422c85db007a1f8c8e5423f807600cc11f813d027e2b540338289020607ac6e38439238a0e647548544858700d41a242c185823e440148f851f0e0eec797802d199e15a47af42c181ea3e4a151c3bb199d0a3e0808ad684e708d4363426b81ea4a6a12ecec110b6014c29c80f50a42471211fd37300e908f616082c310c1079654b8d15188618f44a041d78d2e08fc9c2874b0f9e55745e241298116273a091c11d029e120204ac69b039e0c4411e801901720c7c3a587470e564e4c091809525361704a6e8ec102520974a9d853103ca52641fb8c8103ae2cb212ecec1194a2cd464481d7192504a67608587062202e408f961d022a29e456c8b352e421f6c4ea8c8903de07c417880f3181e2e8a04ac123039e0c4405c831f0e961f3c3a7812909e2048c63e8123039e0c4405c831f0e8e04546448a7927261a6c07a865119360f5c26289d5012a2cd411a853d28622b6433c97d5290a2e8a094c5470dae006411e81292a76063429881e519f6276463981e11901079663c83f718d504a66528c8919f6324a091c1cf062202e418f874b0f9e1a6c2cb93a304e618bc09180a1126604a49f083f082535f7c2a381b1268e54f412e8ca50bf2324a091c1cf062202e418f874b0f9e048c34d93a304e619e42cb83110172047c2a3853d055e07949f0889882471a6c9d180f5039e0c4405c831f0e961f3c13986570c6219e42a385972ba604a416581e51132048c9f2883b01a10796235826b03ca3292094c69b27460c4413986310cf20b4407a82350a7a5f34094849f1912050414e42738d364e8c136c0f5286109ae230846b04bb185c65241fd8bf2118cafb41f398e624746358c6908c65c620f2c5fb174505f69c28317039e24aa044c0890ccd0416651817d00ce097459b8105057a0902082c1f313ae05f460e810518e20734654869704d603bc0f284bf096632ac4f48883193907960be81f313ae079406681fd195627a425691ca83fb07cc4eb817d183a04140fe426b83e6275c0be8c1d020a31c465481e5019a366464a85f908c61f44a9d8caa84bb07cc4eb817d183a041463880671252077465480cd0586075c04a8c95193a11ac25984ea82fb07cc0be89d683fb54ec63841e583ca0acc0668067059e0b2c4948c1d19522e940e795e10e961d243c487b903e6275c0828c71194607f465589e9095a0c7427c827283fb0774066886f1b5a3274230846b0a1232520f2c1e513ae07ce0c68ca283cb2cdc0f282f1183a05f60be8ca283cb033459b80f302e600140a080352772043407bc0e1035503c62e285c90de9010e03394d6801300243af4029a49a4864919851d0776409401485a71c761d643d9935122ad00a690c92330776097481280330a3a00a403380431b8e2b549a2899f244244245c18e3b244e1d543558dd707b227ccac283d709664f1475b969680874864919825d204a07f41b680f10442010c8ab40f1809600cc014806704821bdc354915703b6442481283270d1a19c4339932101e2566c92740f1a4660eec2b4802d0afe14742e383f91c761d54993960f244e01e4433804303ca0cac8e68067029a2e84944800503e603c407b41fd84ba00cc9199219077614740148367244209ac8ab8569204a00b42e38e3b170615fc1fc8755244e1aac6eb91090092537cac997e9028a05dc0fe807f054509ae91992190442455c021902484bb48648ab851d24660eec7c787c30ebe1b3c9da9024805340949269233249e103c7c7921900524edc3af86cf276a455a11cd74d14dd08de42d80f5003d053e0a7978102c5053e0a781d10076519a0a7c265029e08d4bf4414f8472074401d8265047a08dc0ef811d2642053c6958671133e0daca6e423983a200ec132823d04ba04747a39321029e34ac338899f01c65a141b593a282c709940b1823904bb08ec0ef4239847201c4035803b04ca13548ff929b264208acbf4423982c6074401d826501d208e411d81df023a4d24870423980760744a33823d133e099412e8263023a34ac286826a82c70c3c198834d0472136426284bb04da04cc11e899f03a200ec13280e90bd6154412280eb1c6609840b1850d0bb210ea11cc3d706b603a4132823d133e00ec5ae8b6107a208e469095d3051d0d6e01d8265144217aa1a6c23d268a00ec0198e36866300ec198919102f10cc60358071026600ec527430f807636740748c6e85770aec15f82c717210b9e94b96be84cb099456a8265009201c40e0426584ca00ec6ce4265847a267c01d81d10156519c0f582e71c360992173c2930155099601395d304ca0342149c2932b36148c11e8dc701d24a6c7ec8d792a650a4e11e899f027e2b5407482932956141cbca929b142629e499089b304c24dbc1479420852707ac09f828b006601d4022823d1b8e03a494d82932a2a0ac610181148527177ca99426f8d361942129d3410aa10456197801881d30a4ca6a8253003208f407495d3133e601409f846b004e) (ReplayFast.packedGroup 6 0x85c0848369277647fc0368e95042e04241b493bb23fe01b41b594d50362134422441b182120dac0c44109a5362d1c2cb885b00e2535410b8bf902125d04b8b8f0d20de22941b38f151bb60e544c284c7029e0ed2084c59725362d1c03894d5042e2fe4084932d07d606c41b382230b2e216c17093ef09a10b862cb885b0769042608c929b168e165c42d807129aa085c5fc810906ce0f9417088af076b4fbc3f988a10c090426084801d2536165c42d823b29aa085c5fc836d0292053c9f794450fe60ed41084109803a08d494d859700e22fe4a6f95930a060424a5543bd81764d6c3bc8400842f085c350869b00764fbc10b86a10d360ef401d84d0877b4ee42cb8bf9042e1a8434d87f308a61a8c1de8671168e1084925445380760762210c03b10265c1c0818de71e36086478686df2ade10821dec03b02164fbc0ec84d10bd61fcc409924a842f165c2e0801f077a59d40188369026e085c8a043bd8b2e34c42e042fd874a11b42378147003e009c11d81490032169c74a85bf0b7a00044e580030026008c3c3829d0e16074c16080bb202e56dc7f541e583ca17cc31242dba09e56e43f941e3877a0bf41e18fa0803f04fc0a0812f0276014c29c801f016201840f18a9d0166233402a93131aca181c9a4937705b5007e09f814100a614e409d812f007603bc01386b90206042c3568e732fbe574c36f81570d76092408a9133016e542c235823b061a126ca0486bd003e53cc4a781810dd21d2405c80b7061a0c5c608401f8076114c00f84ce8d7b14e400b91c28d770f445c992948d7304fc0a080530a7200ec9b991c28d6b1b7c09d812f00760f441eb8b93090e114a356c027027e00ec0a0813b08de11b454e80530a72042c0818e730dbe1ab400c825d04761ad41e895db07ad1ad6268970703b2192c8e546ad803205bc00f956f09960ca41eb82192552192c2df84788d572de49c786de877b0bf41de8faa8d531a6ca6e8b9c8d2702dc59582eb17bd1a2e54590c48d0f08b465e46458432253c05b8b4301e60012130c1cf04c10f3644586c887630ec432283f50799019e033883c83cb019c0f241f380ce07ca0bec06702f91906033864083cf019c0f3438580ce0e1227bc06709ed1a16033970a8763019c1d8467f80ce31da33cc06716a919b603389f88cc7019cb42465980ce1aa2325c067236d0a1603382848c8b019c4f9463b80ce4a22319c0672d2d18c603388be8c47019c5be461b80ce23da305c0671b35178603392248bbf019cc1345cd80ce5b5a2e4c06719c1171e0338f568b8b019cb6745af80ce20e22d0c0670cb116560338de28b27019c480459180ce52622b7c0672bc5157e03386b48a8b019c6fc453b80ce4b7a299c06719fd14c603394b48a5f019c473452b80ce27c2293c0671c81147e03397028a3b019c9a2451b80ce3bea289c067100113ee03397a289eb019c45b44f180ce5b62274c0672a55137e0339524816b019c05a44d380ce1fea258c0670ff112ae03388e8894b019c47a448d80ce238222fc06711c5117603388dc88b3019c475445780ce23ba228c0671171112e03388c08877019c481443980ce2342219c06711ad109e033890c881b019c48443ff80ce24b21fbc06712490fce033891c879b019c48f43c780ce234a1dfc067124d0eee03389228733019c4a2435d80ce243a1adc067120d0d360338916868b019c49a433180ce23c2197c06711910cae03388fe861f019c46d42b180ce2392154c06711510a4e03388f8851b019c455426180ce22ca12fc0671159095e03388d884a7019c488424180ce245211fc0671231084e03389048407019c48d419180ce23b20c5c067122505c666a8365176501d60e68c8c808f00a410782c0808b47048e791432226400a01ec2050c0e3a9a01bc037006607b42838067133e2b54022926304c200f40238149278a566c1464045806600dc0f685072b3601d40228067133e062c0238149007a2b5414992db0d024c840ef8261048a55e49044037808e062c0a48293006601d401b804700ce371c0c58149007a2b540b893c514f226cc1018b07220a4a3c0c8420380ce011c0a4825e832301cc94990cb224a17546f4852f0efd05c6101819100ce05c44308a7314b6230c005913682e3080c01e8047029206446cc818d006601d4022814500ce19fc4cf93451b8e2b5412096c725b607ac41a8a730b42084c12b8171252a21bc243864a840700f40238149032236640198075008a0514033867f268a062c56a89b304825b1c0f588350b9e2e9c94a81f3182106460198075008a019c0c5804702922b5412096c703d620d458385cf226e082a0c5c047029200cca4e8521004e15842af859501d2019c00c97a104060cba023c03d0066019c6e3899f008e5274acd81ed0a0e062c0c8823f05a24ef4ab19805031a406cc018613005108fe023959b01af08ec06b4191806601d4022818b130a011c0f685052b36019c9a28ad50322035cb639295049231ba0c8c0330316011c0f685072b36019c6e3803d04760acc033899f05a24ef4ab197490321062e023949d00ce371c01e8a51113a07740c5889d047d062e56a80672d8e2c1c88785cc808f00cc03a8045008e019c01e8ad50002294444e81dd03160904b6381eb106a2c1c75c91370b99062e01e800114a207740c5889d00ce))))) (q (q (q (ReplayFast.packedGroup 6 0x233a056d3c50b2100e6005950303ba06340858103007204bc05684e302de04ac355856d0a1614443ab85c10c1206041d8904d0dbe370c9e2863a8303142c2b697170726534418d412b8016540c095823b209e178402681f28257413c0b793c509b20ec409585b682df00e400f8560815b02b42e88153809a04ae15e8cbc81cb108c1e58218815b002c1dc95030ba207cc2f04039a99a002c0c6819b2a064eacc0184cf226e5e0401c400b83ba00c4313813f289e037409e812b00620774339800b2e2e012c010400b8d4a1a74338803101d207740c683b109d600bc82684cf02da002c02491d326420e12005c6a50ce200c40b684830096598400540398072002ec02800b06da00fc1b7400b843217840f983f318e644dc163800a8073513c338866f0ce6054c01c8353299a03940b7894b265a106c0df87fd015a02c49bb884082df08640ee84ed090e0f941ca847f06fe4ddc2f58f231bd903960a98039299a0864a2786a103ba136424383e5072a11fc0e38dab00e205441bb806d102d00e60ee84ed00720d840b7850d0a06077410c9297102e226c072806929c505be01c83610a1a054ca27866f03ba13b410c92972812160cc03971f090e0e541bf9377134637b201cd44f0d1a063405b830d03ba17840078017009600e476a83ef02ae05bc15980ef129e0c7c3a786ed030209e624d94cc82a707742f082791d76551c0a982b303e509e6a66944f0d4219c4346818d016e0c340ee84ed0bc2126c32182b3063e1d3c376827914220d8c281806884f3063405b830d03ba28e41a486c904f2253a364ca391a6a00e2321d45d03ba4c84321803f2182046ca304643843257f428692971f7e03946f645e182d63042185c14901d105ae6148c2d02d6309c10c846314ba5354615854d13320324617818d016e17e466f860f0f9a1ee418e937d179d05ae608816b18520c2c6c5967918460d0c61694d51856178452e899d1c0905ae52e86c9056630a45c78305185a17ec60894d51b1630ac3218c230bc21534a48858d0f7e1eec37a87cf02d51b26614950300b230b46088c29031a02dc186830b29aa362c61591b118451b1603f89848c8730ac34a8c2c869307741a48a388b57025c246c5ab091a1b1459286db068638143b8879116461b4458b8b1d0d92190c2318b1f0dba2fec370d451080619c43cd46dd963a1b244c085ab091a1b1459286db068638143b887b91646190c594831d26fa2c2236dcb230da22c7404b8463067e2c7a368cb23162e16ac24686c5164a0fe432185eb0d9f11bc9644643aaa22c5a2d5cb23031a2c744c08b1b0d8a1b3c58b8b25091a2c8c6c58b1f012e17e434a83fb1632383c590846309421014a28846f2a763b945948bfb0c420cdc3a286431e0e16ac3d146cf96362c5c04b86cf1646362c58f846316391b3e58b80970d9e2c8c23792c501ea4b22367c6c5164a153451646c9831a2c8a362cb2329aa2c5a0ddc09d03751af6b3980528d77192c00c46b996ba2c145b7850916cd1ab65e982e505e226b22b5cce70ad507860e581e0863b0bbc18e466d92aa336a050c003014102260e780888c77006465e459b80da166a31cc23b0ac1181601d8e9c889f034c7e141c9889e07220dec2ef037917a677193068b6718ec53c4553908658f21fac511162906ee1fa81ba8a270b0c5d5450f80763f8a1a8c00108ea0d421f3c2350c610d46287803b07ce144c1a8818d03a200ec9fb82fd032a50cc00794448a2700ec0c681d1129a32f41a886a70a4217a4bb2958b0e71143e229856089b34cc465e44c7846a02d2229c0010893136401d823b031a074422484c50976519c668849b0566306c64d9343194d112601d958b1d3a063408a84d91eb200ec74e818d022a165c26c97df10b65862073d3dd01cd0f0618283c0884f0f8c83742618a26098433644219da2502495443b187620412200d58324950ef634a85b286d307e465e4325a02a5b048354313a40a5e7497742e18f5a5d2214ec7f31009018e9898062852b0d9ca8b428f8a464eca136d46d00a5048e165812284d75274287425587ea109a119ce7900e5085e07a8475003219842908019006e0dacb52919119da085c00c9282842f006401b836b0a425a946e8919107e2527401f828b2e6a124c29a894d19da08ccb2f8325264225fa0d8c0030032151496c879a824f049c0a79790824f155c2368235024e06c4029806b06d22144b688a3d224106c623682350626155c0a881ad06d22144b688da504d618e43d4828b29550426aff82552e81000e00182950aae1554700826c8007000c14a85570b2e2fe46bb4003852a06c4084823b29aa085c2cb8bf907b2014c4e580110006000403680190b4e511414781950fe656b41de81d920450a56084823524460ddc2cb8bf927a2216c0d8823b29aa085cb3f81950fe60764543800128ae334a12dc2f503f906c6084823b29aa085c2cb8bf926a606c411a837724464f440a381352f2a165c42d801927de05cc527958b2a0207a434485eb053a498438581d3152e3e24002881d263d06c6084821703622a740a841b18aae165c5fc8d77000204240d885110aae08ec2cb954f04b316fc2a941b18aae085c601829515ce0d94a7141098476085c2cb80710212155c5c0836927763a94b8b91ff00da06c41c48c0304b20b4412d954e8363) (q (ReplayFast.packedGroup 6 0x1849d195d301ea383c00c95292a7608ec020980508d60c2c00f80a1082e0de47a690e701761902030c6a1001652f424d854f00c2574cc02846b082e0ea4185953b09fe0064020823b2a52013402280e91f6202ec831406180161a842e085872f2a018400c95292a7608ec020854f300a11aca5e8683093602e402280e9022a043c64f97191921043e08782d302ba1f8c3cc875102f9045660f8c21136e306460b868f034103a60748c19080a305a074c0450cce03a464f8c9113a6096c65040e9821e1014169862919321f8c40a4045881a097c1ff83f71d6a0eea005c00b00020112058cd410d86448a04ac00f07e901862309804808b0254230800b00c2011401b840f00d204f411d85070432437491d8e5b29aa062426892a11e06253a022c04500c2025423080e900320ddc9d1865e808b0184005809508c203a402286a30d361a8400c837708a6515c53c83f30cbe00a4160820d03b2134405d80b11fc10256022904f012a53541a2800b056608ec2f0809529aa33640b7846d039e57843a487b90e961f3c0b88cdb0312045405b4171801608ec04a94d519b205bc074929b2da20d5c3cd885b0d523b042ed849e82df0254a6a8cc9001608ec2f082b32e3102560b780ef001608ec2f082b3006e114c05b830d012a2b0c18f874b0e921f3c3dc817101da07ca0b8ccd919b6045617a84db04310256074869b274608ec2f08115012a1a5c639416f847617840b7869719b25354639416f82de05c404ad4d50476178404a83f282e308ec0b7818d29aa579c0b794d5007200120b7c235001608ec2f082b302de074401d9467068a2fbc6588747272605c41658b4305ca00120b8c345150e2b845d797d5196a000c637416f82de3c0400580e928d631ba0b7d3b902de02dc005823b0bc200144a782f50ad6336a0b7c005016e08ec2f082f11685053e83381411fa503a607494d501d200e401b80190b7e16f4005806d008a053c8278147043205bc2268f4d21ce02ec1f9416f808a03a401b80ed0142002c000835327ed053ec0280e981d234c400540e98b7e16f4005804500021484827823b029e02840748115032a1554b278644829f16fc005800127ee003c11a8b9d003201140a793e10cf1053e0b88ae881d3002c00093f7001e03a403680450142430408a836f1d2a59fa074c475001503867ee8fe5075e3f6a005c23b04ca5e5494d816f01d2053c130804500c226942f0800b00060064325855f00f257843a786ed04e6188c1b389e500d601c40618431085a2284a2a879b17de0384744810c84e70db4b688461068a5c64142426582de03a40a782610016000c00c854500b201842f085470d76157c72295e082df002c029826500060064a6a864b02dd09961a0837682df002ca6a805300060064236945d0c460dc46c68027003e120476885bf24b9018600c80452059002e02280610162045401b800b02de1e9c0ee827280c300dc0294045808a000c01b826500a659ec14d806100890a6e02293a304ca01140018d710d4602e4b5342658002011400182651ae2165c42d823b08a6515c8978c6e84cb0114001823b2ba65f7ca9893e1000214844e585390a6a48b4aa78013267e18920fdc39f226601fc365418f8d8a5d02022c045000208d40c7807f09e2596c1cf418f808a00041cd829b073e14149d6818f0d5e4a1424385110a0a17b4294418fb00a0114000829b073e14141cd86370a2208ec0fd82ff031e17b400093ad26ba0764ad6826485ff0454022800105360e7c28281ed001e0e6c11d81fb08fe4f2c508429b808a00040fd801101024fdc3578377300a04520fdc0690a0a0e7c89986c4808b01141ce81fb01d2053c4a3829b0992084214dc23b01d21aea0fdc045046a51d40294045808a07ec02985992cf60dc414d40ad815a0f2a152ca87129e011a14dc2ff022909ae13591c0808b4df4022426b8b4e450c80191cf24b24c62132c5a72be64c148aa921729164922022c0e904760064325814f0b4e5e0403c80b7129e01148a19003239e021c14d41fb846a4df411d85bf01ea09ac00c8ef103f60994074864b2e0e47420fdc23504d6148407a823500a614e49fc8e390c4a07ec152801f05150f3666c82c7150d030e65c80788133026406143b188a6053a1c2caa114ce07f4430437f9a2a2a5c621870b0c7a17e46814353846a13c21a4c3cd045d0c6e989805285ff1a842e040b580fe02d203ec07d138505be0ee816e85570aac989420796ba26bc10342a384ce1ab2143c0070b0109e603f8684843f55642a8407980e6477c8029781043e01e42d884bc843f146425e4079a38245142b4807926a21ec43da93250d9a087cad389ed05a645fc6b788ba837f3e047968f79005a3d742b48f830b363dfc1518f7a82df047401c814a82574f140b797930256060600384d1053905be11d85de825704ac1619348825700e4238889c820328241b840ad8202083c1dc408d83962dca01cc00b02824eac0058039011a05040c6912f30064ff2046c001001500e6005818d007202341678561050e5444014894f10fe579a046c00b0072050407793ab020a063415981dd011a09e4056408d816e1784046874b0e562cac639815902b62f7c63684ed18ea33ac17f40ad8bc202dc08283f32dc21a643fb403980160504c02400b8072002ca8180ad278a) (ReplayFast.packedGroup 6 0x545cb1690fd00aa00f4153942706c1023e25f84b50c9e023a001c00307b50ff6001868686d3000c1b440678006019a1fbc003092501d60018074820b000c08243f580061f820f3c00303cd0ad600182b487e7000c27b43ef80062772066c003019900fe001803e8523000c14841b3800606ca1f4c0030cb10f9e001866c87a7000c21e43cf800633b21e5c00327610eee00192828763000c2d943af80064a9a1d4c0030c650e6e00188c6871f000c882438d80065ef21c2c00320350cd6001833486ff000c30d43578006182a1a9c0030bbd0d3600185c8868b000c2e3434180061712198c0030b410c7e0018ab48637000c299430b800655e217fc0031de90bf6001853085a7000c29742af80065b7a14dc0030a550a1600186608507000c293427b8006147a139c0030a3509be001894c84db000c27d426b80065d92132c0031361098e00196f084bf000c58340438006010a12ec00309d1096e00184de84b3000c2b0425780061a9a11dc003132108de0018ad0846b000c5a9421f800630e20f9c00306990796001833083b3000c4e241b180062da20d0c0031731063e0018c6082fb000c5bb41798006316a0b8c00317b105be0018c5482c7000c57c41278006095a091c00316fd04560018af28213000c4bc40f98006313a074c0031689034e0018bf08173000c63140b5800634e204ac00316e1023e29180010a96065c008877a80a7000c65e404d80061732015ce4f0d3e0b3435f401f9c0247d200cc52327ba179c005c523001609fca25400ba7ba17b2001c003003e002c34d885b1d820f5c25c943f00221d84509400384760134a6a804d0032014c00583d71dae007c94d879b07a2132c243838f000600ac07c83e70d9500ae026801900a6002c1eb801f07a2132c243838f000605243578371009e131a00cc053001601341eb8ed7003e4a6c3cd83d10996121c1c7801900060ddc1b696bf0e4a140c28685e700560254026800b003e0db41a183d106f2014c13080031bda310c68a95e10e9e1dd411a95d68057007c94d82b326425d6a00cc0b9001601341eb83d1003e4a6c0298ed709962a5c074838f00320ddc40b807100d651ac9bb86b3011d0066029800b009a0f5c76b801f253602e43cd83d10996121c0018a9724c20e942d3801901f204fc0a2836709ba1b2cbb590e71e0202d401582210456034c1e783e90b76458207cc01f009a000c35e40198172002c00c8a9700a60f5c76b81490282196c19740e9801601341e8805307ae132c1c7838d003e4a6c0d88824817301340058a9700a60f5c2658ed7003e4a6c3cd80f901d2047405c40f98bd6002c02683d100a60f5c265838f00062a5c00f929b01d202e480c82cb055e0944a2e974106e103a62f5800b009a0f4400f979525364c34737827b02120c6c1b840b980a609844ae96ab070902861158dc8812b08d40ae401f812a013400f800b00da535402980f907ad0256005804d012a155c2aa85e8812b007c005804d0006144404a813d00d604c4038814307a2398c5c98985031e0e8c20a8b3904b2024a04ac01f00da02540b780b90a22013400594d50aae014c00183d71dae32ec0508a108173013400f82fd00150256288801f001601340018095026a051c2fe83d0812b14440268557000602541d18017003a16fc2de86b11976284204ac01f009a002ca6a805307a6132caf8862b15d218043124061aade50642ff96d0803f0134a6a854700160f441eb823b012a118400f846d004e0184074847f017103a611d809508c20134005801f08da009c03085bd0b7e0f5ca6a854700a6132c40c95f116c20792030c5bd0b7e002c02683d707a253542aa855700a6018407480f99d2a132a074cee3050502e65b0837e812b08d4026800b2cea01ac07a83d1000602d49cb804d00e2002c1eb83d129aa15542ab80531dae132c1c78ee3071a121cba08dab0c4a300c33585d90825018602694d52d55014e030805304760d42030c00b009a014c1e8800307ae12ec030837706e2074407c8135172638a41d1800f0a0a00040f640618016013402983d100060744035817902622e4c26340538016013400183a502c6014c0308371024e5172030c00b074a058c2c2404d847608d405c8095009a0454030800b08e243dc303852d0c4902e604a80e9022a02e44f240e9822a018423082351e2d025611a8037009a04549fc8052809b013411d8123046a04540b883b10a3a03a404a80610016154494d8fd907a24fbc76b84cb090e18c436593e482e3013408a809500a608d40f481ff002e143c08a809501d2013412e823b00c2132c9be91370fc609aa091c0612d550136074811500c201342a8809502fa048c87b800b2cf62bf425c817082fb013408a8061001615449a4966b0c0e4bec9f28a7d01d505c608a966b00c2002c0b892f907fa224a0b8c0611dae557a0b7c26f001505763188984822b000404a40e987ae002a04ac11500c2002c04a97df2ba648a429093f71d9a385ca21823b0026189499d83d7267e098c1a882370995025600583d107ae057404a869b142612e40749338812b04540ae811d046a05bc9e996db012a152a0b7c15d047611240309457006e36fc1df415d806e014c00583d707a20454030823b2cf602e410f411595d200dc11a826c81d300442a540a1801e272a030c6a10016))) (q (ReplayFast.packedGroup 6 0x2ac492840c5836a000401989cb003a033400d8323005651445ae8a971a2a1534092403f81ae01a42818033028601ac098850704d2115400092a100e2272c1fa82d106320db200ec01b006601c42178817007e01a400085030a0e01ac0c48131028609a40dc8455018a105c20e8cd5003a10a41188ec9052e0572062c01b00e2396c40b85db007e000401980690a0e0624281806b0262050c1348455270e031400e80cb059a4a946e440cb80e2205c217818908520c8c77894511dad0316019888701ae014a01fc01b00e200fc06188171b8a034406b81de807f01c40c4806b003600cc8c888170bb6396c08e8d83284e175c01f81eb2542032ca78403f913e014c40b8d8303f206b421781ed051618642798d45003e134200dc13d026e00ec03582c3006601c46ef801b083e527408694ab0cee031406e85030a0a11547a3803f026608c4b1681df07460e7c6f68e6b0c264742099c67724ee16ba01fc2c3027a3d1c01d8033021a0374035841f018a01c409b813327565e4c193866f007e1264764413380e2077c6f690070435006e0358033027a01c40998053170e19ac0b68ba10586377c01d814507a205dc2678ea9036a1a74247855b0036253a0bbc3d50fda253caf98218828b01ac019813d00e204cc0298b870cd605b45d082c303d65e7c198803b028a132443e82ff259d05160358ba107a104ce0358ba100e20b0c0198ddf027a04dc01d93ab2f2611e4337803f07a2475a01fc033092e0f543f6880d007e0c4c498924a819719c47549329101501c6237814902ee01c414a80532f26001c9f74071819611bc0a2806b026601c4236813f02ee4d5c1e883d703822e4c004804d2e82104c26540cb88de0514099846d027e05240bb836b07a20f5c5c9804d2e82032c0fd828316c2035c1f941fba4c201cc8f98e7903f627ac91b41fba86a3c020c0cbed07cd05de0bb81fb029206041b3813f00e204cc035814508de010c10c82ff052a08441a282c5117603cc11180b684230bfc124825100a65e4c00384d10421094615f8bae8493127450382512e2d05de0fd814903020d9c1b59781136601c4237804305fe175c162829500c65c5c1a2825102ed07ee0c0846f04f506060a4802f00e6060431d822103f647c4b048755264a09da0fdc367030218eca8b836b03f611bc14e8249145626ca14ec3cd0bc107ee14e8367030218eca8b81fb08de2a1a0fdc02f00e6413c1e481fb25aa0024aee429d827e0a7213bd411228d0606bc98180832f1a7c78893c5281d060609f846f0301043ea8b863a809b11fcadc95650a221042025c197050500c60a8810b1da900860e48c2100420d54656402184ee07246108ca7031a276c1ff810510aa1d2c3a787890dda0a9c026834118ea32b40208e0f1942128443c8b3b0042326423184050bf210fc1a1810e80430774235811f2c3a540c6cc833f029a012c0188020854f072461083ff020a21543a687c10e9e1d14653818d13b60a9cb20881b08ee320c56f82cb1c1e4cc46508379191e056c250847c85970a9c0e48c2107fe041442a874b0f9e09dc34c8ca70072366464c8c8f19f632b213bc3ff0392308408282b3054e5904641825904ee2b7c18482cb21f90c260e48ca7031a4ff401442a7995a0cec08242778392082e11080528393041453f81c905660b345d48cad215a17ec2a6861104621f2c9368ade8393072459d8a7f195a0414162854d04b217ac90441c98ba2329a0cec0b92d92080a0cbc29b095a0c6a054c46f221d01ee079829a807b299c5509719065d0026004803700160a2413f80010c9e193401e807f01ea178c2f281e901520c2413b86c1032e167cadc807a832f097c1268a78815300041c4825f28fa014c15e820a8013193c326807f001603d42f185e500120dc41bb86c1286e0c242b6875703923b2c000819c8013002c133807f098a0e9401e864f0c7e02a4184856507121d5c2f98001051251f41308197054e00bc039802d0baa5d8400442a78536096c1ab827307e615344c94197819a065c12d835707e601e445d84312bc9065e0178073005a17542bf8009867a3ed400490cc8153193c326807f001603d425c86c106da142ca3e814502662e4c1d1951700a5002e07a800b00fe53b425c864f0a4605841f190470745003ebb980cc8017566c03f8371020a53b426283a5007a1934327852302c217b40cb85d32a660b84909800b015207b400780a304625d4a051c32d0146148c2f685c30c7e002c9dc808f1db25d0ca0091730006421a047ca4d12c20bac517407f8c9e193401e804908fe4dfc04780f500fe0a9a15ac0b7043203cc59542a7a9da0e7c9be852302c2566c0cb82b52e1254cc170810512e21a4c909408f8bc61794327804926fe11fc239803d0c7e0a2413f808f06a60bfc3ad83930eca1694184853f06e200cc03d408f80e600bc13f800104ce023c8668fb5258246a48f8842b0e4e27fc15f8964811f01cc01683c9043242142b49760809300f4264803b007a023c264864d0c9e562c0008deb00a6064c0f48015045e012426a8408811f53b45bc803d0c0a132201ec4b5097e00f4a7683a100ff00443b0403d897e12d4326864f0bca178c01e83090d8248b201ec64f0eae15b4285808f278a12fc25a8053051207a401e801700fe02043018205054e07740e3403d873a) (q (ReplayFast.packedGroup 6 0x1d3c3a687750f82032c1e4960916861d541e8932506f2504498a8b51016660041fb80970a9a45aa065c17d004e28d4b328096818f05f4013845704620b340678ab8818705f40138457018606fc0658ab90b1e031c2d581cf10aa17bc3a393930fb6083451a40c781962ae406380c302fa009c22b8a35114e033e5828715012d032e11880c3018e0544230817d004e115c2d58855146a332c04b40c788ae05f406385ab10aa1d343e080970d2a2cd40138a350a9a332c9bc949115722d44be3867c818f05f404b869500762cd4061802703b65cec5b385f9146a153406384610c2e1f4c3e080ff26f22d4455c80b31161031e51a80c3012e05f4013845726e22c1438a82311571030e00d8b3480c3006c0df4027812e009c22f806108de032c01380c308b2018402497b527560aa42b7848d039a033c23181fd2e9a0acc06389a70335033e01384aa8197009c061845900c2012425282b10af2117c23784ab08c65b0a061c061004e030c15882d31b16117a061c06108d6009c0308049094a12acbda93ab055215bc24684ad0cfe533425984f90321018622b80278186009c1a28c0705f9009e061802716ba0bf459a97c715720d3c2368b4710a25ddc51a945f0d020184582836d03e20b5c83f402787f2030c1a282fd16de2d9c01381cf0cfa2d74065831107f6033c4c784a10fea1fbc1bc87df26622ae4a4b939f2539033e1888b6f03a200ec510946716f6438c66884f8819710142fc87930f2a1e643c4871b0ea2110c284972b063e069c1a1939f2a2e07d49d38ab8804f16ac00380c316ba19f42d58b670bf22dbc34a898f0942032c5bd80cf004e1fbc0d287930b5a599a013c0c316ce2dbc5ae84050cfa16ac5888e4f08f64b5c01392dd0a9a28d2067c0c316de2d9c33e8b5d131e032c5bd85f90d2a16c430787d50f16436435c40cb894217e434a863f066e17ac26597d71e260bea061c3fb0d2a012406b80d901862cac0108b311c1e17e459980cf0b564eac593846113062cbca4a80ab866e1e4cbeb87cf0155030e06580c301b5032e06d818d01b2383c06b80490bd601042378d9501e22dd45b2898d0bf2118ca6c92eb0e961f3c06540f1809203c45b684632e3201249cf8a3a81e3126c0e78b9b05ea262c231974d12b1036606b804907f20fecbdb8b57167a2d3406c84c10966261c5a78b4b1d460bd406dd5350b5503666ca97b681af01241fc83fb01ae5edc5ab8b3d08ca11a424697b5130e03645a784b329990366a6c87490f720bd43108da71695035e1fd8d8b1656383c59980cf1d0216aa067c04900420c440c693fd1306129c5cd40c3812e063434c831107f20fec0248b49069a2cf405b88131b1653645a0874b0e921f3c3dc80c30431032e2d8977e818717e43248463015716c43074037803600da049c02900060012041c6f108890126a9d98030d3a5144024808301560ba4a5e8039096a024c005904e81570334041869d01560feca2881168157020c34e949b005e5144094811681271fcc82784e501260b6c3448511268d024e873936d153d020e0ee8082811b025c1758bf281071a7427784b50092526c17494510072096404182b51e01020ebd28219020a0ad46368c6b080a1a2a03cc6c104e21102024d53b0d3a526c02480b70ba2600ca2885e1061a1184639823902090126024904f0d3a194c31681b5068e54ec4378d27268e0fc40f580010a4a0fa2024c3472a7621bc024904e80d73174034d37d17b6063c11f803f185a01a44e381c310de3192034c23f031e00fca4d857d18ca30b41fd8c47095212dc966403f8966365460f403389663c6a00ec54d2411006e038801b006601a420780792b3603d49dc82672c6a007445d80c30eaa1d7c99287210e8600fc035863f289658cc0668fe9202640447f9856905aa37042d480cf048e30041ad82f90b9621a2035c8bb01ea58d42918d4b02ea35e47f48ff301b2402a01fc07904ce45f492c80fc8067006c291840f00e201a4046828900660ebc9a481ad093a3d1c08e94f1242a07e4742803f2e82024c28b80091af100ce00d808d051201c420781ad0066464403580cb03b6036c04183270ce619d40a69793278a02ac07a82e700360234144803300e241bc1ca84cd0769032eb55808d00e2006c20782892322014c03580f51b3201c41b68d052b390236acd801a80d34d5c00d403f872e5afa00ec0792c6a22ec0619478803701c400d801d007e0624034867304d6514468a80cd1d5a0c94780817512ca153490482c701ae26f2034c01b003a00fc0389191031201a4c0083f7011a01d47798ead064a0f0c10c804113f605d47804075819a0e6468a83fb00e90236b93802f00e60e644ff80870116119c86340698036007401f807123220624066805900d20db41a180c52e4e0e644ff808d19d1031606682830a7601d6020821880d30f3c10b83bb2a6a0a0a01fc03f028600cc4e581c50002007400d806901ae01c40c480cd00b2014c0e98221005203142a68399188e34744ff807529f61d3c68a82190e8a365425983d106f240d2062c0cd103e218453089650d2a15241808075089e48f481491590e8e16a4078871280d300fc03880690a0600cc4e58ea927ca0314065806507ea5afa065c0c500d600cc1818071007e062400089cb003a006c31f9803040e0a8c1c8812517ea) (ReplayFast.packedGroup 6 0x2ac0318b952c5a374c566406b8592539421a8b95004e03bc25140419b2a126c0c6800d0066362c02e8691015601044df89c70bf2118c202854d0665010602e8621015601442f080331b16383c006818d28a219cc01f8bf908de077434881cb02b61bbc013805326620e2c9bb84a321f900fe3488253031608fc14685f908c601a42a69414801b0d7402885e10066383c6c5805d0156063402089bd109a212c61f8c41188e01cc31d810f039617e42ea833926620d0c3af8379299600bc3c98795010a021c3c486d500b60034088840b088d00ce237803f00ba01442f080ab006630cc61897b513761a4461d854d0bf2118c3078d950faa12cc3a29495186900ce035803f00a21784bda805d015616341fc828d06ba08fc25682530d2215342fc84630c1e215c3ea843b0e8a5254019818a812b00dc1bb406b807e01ac01b836e80d701442f0863b28ba00dc5088017015e20d4422403f80a21784bda805d00d600fc62b823f1876271c31083f9013a129c063879e80d701442f080ab012a01ac25983d680d7062c0358c34812b01442f097b500ba02544dd809f01921b84a3840c9972217ec05582bb0a9a017434887930f9e184204fc09500ba01442f097b51376129c0ad933d080652043c787dd18620c742ed8bd0812b163402e86210156153402885e12f6a1a4403584d3051a12c404a83bd0aea15cc06487950f321d143c887730e7a0f0414993bd267a0d0c06f85f50bee140438683d106f20f84759809f043a0b642ed843a81bf16343d281a9018e0f82064c0510bc25ed4146805d0c4202ac2a6869128e2100c99e82930b260c142fd87a0812b18843e287c10e8a060ca3880f1052501ae2a683f901fe1f143ba8e0506860cfa02ec0510bc201240558203031a3654a28846f1392126c259867118ca31640ad805d18a2362c9f296d1187a06742018343013a0f7ca48405d8156012402885e118ca15346ca84b318b2080c0c689c90396312423794510d1a118c0358c3d033a02748d880df00e64b1c02e837d269901ae02480510bc202ac6248c6508c617e42a68d9509663164a2886730d1a06344e4941500d3101423187850f1e5cac3fa834306f20faa028c04900a20e94064405180a211bc827806908fe5332034cacb0f350146034806b03ba11bc0c68049012a5144a66867301d20fec31d80b3266260042438051077503a6055854d0406094c1ae857908c64b9c07a92ea812b02541fd8254812b1a54055854d01fa03a42bc84af0b6a1ef43dc864726fa10ec04a8bd081fb1a542a689bf137626f42fc949108c65912074c203012a30f2035c049017206340ec84af03e6022c0e5806b0d1e06f49be81708157299c0c68a67009229b414888610d2a112c4af81cb015629742ca857903860f14525937d14ca18840c381bb12da297c99890fd049e1772055ca67009229b452d844b0522045c5328a61015603f452f812314c611a419f9451023e0d0c33880e908b5048e148811714ca299c53080ab01fa297c2c68a5b009229b443086950bf2118cb54846f1da503f652d8a670c760124536862101fa21840878d8b26620d0c5318379080a118c0cf40ab90c2299c0248a6d14c2045c5328a5b05221a5422583f914be362c53185f9292a118c055411794ce035452d40fd8936299c6ca8a5a81d3100c4f140db869e043a06cc2570e11034612280d081af01242f540d181a2009a067d2972bba485410240c387ca09e204cc2ed0f8a1f94a57409785ee3c842bc87e519f102560f086d92921009e04b80c3012a16ac01386a528a2041204bc0c3009202542d593ab0bd611bc12c830b25a5025604b80d701b603640e780c30092026406781230362033411d8d8b095a0bd4a6c823509f21d3c04a86d703c2035407440cf8132036c06c81cf0186012401380cf16da362c5ab858d109228ea067c02701321a5c06b80d9039e033c0d18958819f045c01380db01b2030c17a94d90e9e1d243a687750f721f040678219168220ac41684ad1b4e55543248d8b270203f4332861d0c3e11dc2ba8085013a1ada067d4d90e921ee43a7874505ea030c06d846f28a2365433884b3019e5554a388d7516b1033e06c94d90e9a1f043a487b905ea009c06180490bd6036c5ad8b651b4e362c9648477019e2d3a08bc0d701b60364061857929f6045c4c58d8b130d045e01380d701b2073c18880c30092163441f884912d902662fc80d70186012404c8123019a08ec23187d1273e0a4204cc0d701b60364061809910aa1d2c3e7811702522624a7d82191b2a12cc5ad80c7033104a62fc84632c6d045e06c809910aa009c061804916c6118c6658a3a8133026401380c3009217ac06d84630d9d03f606c81cf046a156459e40db81b628ba078c4032679036e06180490366025c06c81cf020a009c0d140d981b60364a9780c281b70eb404b81e5004e117406d857b0871036e11880d98b56025c06b867f0b5607940618049094a1a4401381a30759035e0c680c2819f118404e85470c1a20bc1ba888c81334e7c519405b80b60262065c5fb057e15348bb40c786f20f42061c0c70b56030c9cf8a34818f05f422b8a35018e030c013809704622ae42c7809b19ea1f143dd86d72726554a063c4570396001c4c740c382fa115c51a8b350186009c039802f018e16ac31d88550442)))) (q (q (ReplayFast.packedGroup 6 0x1082025c31b00962fb402d89e080e7014c0ed811d00de0c9c33882ad006e09f4453406f80de00dc453406f80864dc424e800707d901ae003897680c72b8402986a528a22b4a02aca2700aa06344ab405580aa018c00640698ba2009a031ca270d4a514450d4055862218ec5138049145253643a7874508a20a44a7d8a1d07f2287c50d8d8b1c1e288c51294951509013e022805508de013c026813f008600ec085810323ae1324a3e937d00a6221c36f8d25209e0a9202ac04f008a010c02a846f00c6019ea3e91d680c70a44029800d150e0cbc1ee8a9101664cc469286de80ab0504021827d008a11bc027804d027e010c03180532772475c0c981b500aa08ac05982ff04990156264804303d6014c09f83bb06e20154155931326620e4c90a4063808a11bc02780432772065c8eb405d9a2a003c0488bbc80b7016c50782bf1341016e02d82ef17960afc69d405b8756302202bc1bf21fe0834904404f808a010c081810b027604bc0a0804d027e0b0c1e8837101f6109c7578485009e51ec35a404d828200be1e78045027e010c01a82c303d611bc142802f02ce441a017c2c3008607ac1d78035008a0d9407a813f0076040c236925704d60ea4b8b947d050e0e94016c04d005e0554039802d067a1d648b7923721f24b52026c29b04b60c6c1d8804d057e0dfc1778dbf065501360df91d1202a453490582ef27d501160268259008a010c01d947d099600844ea838f00520bbc9be8be4809b04140a08045027e126c021846101de014c006803b1b86098436f8157057a06fcb9883bf13aa0e3c652874f18f61bb41c14045809a01240218461020a0084856803b0282174419f803900a600342599517057a09b4022808910aa1d2c3e780572aba5d3453a405784ba092a026c141278a014c23590728087009c02180490bd605049e2800d015211bcbb380208087010c031805d0282015c02d85030a1614342a185cf0be2009c238886306b2097c985404380c601740dc804300764dcc20f805708da0f441f280c3009a121471482311dee39ac12b406380ba06e4021803b26e6107c02b806308da3a441f2876306c5018e02e803b083e015c03183e50ec61572031c05d037200ec748804280bb04ec01d88b0808700ec02b813f004e050409d806708da0d941eb87f3016e010c017805d05e205ec2f08fa723da4b2cbc9820f1329017602e92ec8087018c01384611992010c2fc827b058a01a4bc98c2904c25792034c0630bd60602033c3d70fe631bc031c46f07ae00e202bc13f00ae4fec1b8403d90c2003411e803c80af015c09d814100bb00ec9b98035058622c46ef822b08aa139ca36405785864fec02b8141027e00ec7a380532f26130c546805d1ae5015e9fd813f028208c47a3803b006a018c16e95fb0372037402b4063804e0294435805d9ea600a202dc2292da9014614480268083009c09281b51c9e1afa000c001004d00fe34883fb0af212bc04c403387f60142006c00d048200cc0e5807c8067003403e800d18ba098c02080ab0a9a310c120803f0066016c230944900ba30dca4887bf0f8a1f3c3ba8e0506864ef4b68975b0be6184202ec00d1886317402d805d2891016e0068041015631742a68c43109e090401f803300c631342fc806707b201a442e966519ea11dc2c4858b159e01ac3ea878b0dae1d1402d8c1318a652ec0b585770116041c0608407034e020a035c00d0156010462e8063189a17e4131854d0c1d01a62fc82630a9a5912033c5f904c6153461b96452921018e0068c5d0482010401980ab08da018c3df87c50f9e1dd40658b972eee4ef44da8c3680c700cc0068c5d0156010401f949101b630da02ec03f01b600ca020c00d02f100fe0068179001a00cc0558c5d007e0accb5582c5023a009c32e8053001a02ac162802704820fec2f083572a2e4cc40f59436807f003403e8c5d04c602ac2a683570066014cbe38c4d007e33ec621403f801a0d5c12083fb0bc25f1c62694bb18a6168c3e58069188500ce60d800d809200340108c15031a26dc256840d0082016401980ab183e01742f08039007e15e42b1809701da59945648027182e1efc15e87cf02510176006833504b201240108c15031a26dc25680330d221034044805d183218840ad86ef004e018c31d82bd09c1018e006840d01123054024802100661a440c689b7095a096419a805d183218840ad86ef004e010405d806700de1f8c1fa8bc700c501762598e0f00ce4b2a020c037008101462bc8a0c808301040068259066a4ee47e04041801a0cd412c8f49009201040288fc1085617ac7d781eb1af101460068c14808300dc0068335001a09647cf403f87f61032019c105001b0124055800d03e602e4019816f0c4203340c6945103b21a34338866f031e072c0ad86ef004e010401f80f88083076405c862108c6304c751879304ca1e249868509034100fe0c681d908de033402480b902de07cc6c593e5043e100c075947120321e543c781a10e361f74bea831d046e0b7c0b8403380a203542f0400d80a2178402480ab00ba1a440198d8b1c1e00340c681dd1b2a5144237849b0ce219cc01f804118ae312c4e0854d0bf2118c30787d50f9a1bb43c587830f720c745ea806b0806021498680270bd60b1407982f7259227941af8437030a04f405d8fb6810b) (q (ReplayFast.packedGroup 6 0x44e4b248fc08047008c0028001031a00341c7802905e60b94010952317c9008e01181390002099c20f80ef000a00e49dc8035058622c402982d11d52028201cc26727fa0acc13a872b001a1d2c02c4023800a00041598039001a0984133802327be11841c780290c2a32ca011c26700464fd4052809280730004002826700924ff40494023a7fa003e1c78028800b00dc00780070009003e1bb805308de000413382d108da001402181952172562c23081d10c0a358c959816508320dc400783f52a1a017c01e400f84ce010c1fe939b001e05fc24a8a96801f099c02183fd00ca05fc0928495001d0016035832306ee0014000826708de00e403c87610a4617ac00c81610462008c1cd863f2e12019c03f89a507a20bac5f7407fa21601fc98f407980020ddc035846f0072099c021800501060dcc40889fb00f20bdc68b81b5005501ae0008377000a014cb16846f04ce0b44236804308c204d41b8806b06e60a3c01ec03d018a2044139403d846600f45fe80a680f701ec141408b81c6530a044c267016e0bac04680d304261c545c24067874e04840334079858201e40144083824a0c540414087841a3cfa041c2c100f308348864073801a099c17982f12dca0abc27a896d0a9a58b4b2089f4800b000400283770202051c13383fd00a60b44115829905420a7c0fb81c700e6099c021839100a611bc13082b30936003418f874f0e8a01e431f944b135e5134928807f06f2121c99584952b6501fe8369151269901e61f784cb09120d22039c7650bd50016080806500020ddc2378267008601cc0898019135e4c14002856680e7099c32b81252b5a100468a95a3019901aea8680af0631002600a87650012167491f400591e60012034c1e31f55019e05880e080b30c5cb1d81e680ab00dc1e5403f8462005a01cc231006100ce0298031aa6a00c400b8aaf00660b34037811d059a0a44348832f0136001c4b3858f03b60c1c0d7832714a619c40af82ad03de090c9d387172ae500ce1978291155e001c4b386910396026c2c781db148a00cc167803f154a4df4529918b02b200e201fc2910d220cbc0e5809b0b1e18840ad803989ae006cb9d8aa0806729141978291155e001c4b38563150e2f74a0d8861006618845528e6f02d20e1c2f58273246d00ce2fd8291155e1a442c783070dea1f749f8937d2df500c600395350d3e5e4ca3e8861059a009c522832f12ce072c0188aa50c5e3bc49e08a97001212e40b48a871cde022c4428a5280632a5c19781cb148a009c39d8a5301ce393a00bc01700a900be4f280431175005e0188017005e014c0b1830f15ea06344bd803f05ee01a2018c02f15f6012457a402f805e0f1c01784332a6a014a017c033002e014c1fd802f00d600cc2a68017006201640298049031a25f44b9857908de16d49b887bf12de1f3c2fd82bf281900be00b803300a600bc3528039007e17440334039809200e2033c02700a61a9402482f70073514456f402f80a600c402c801700660fec0178039011605cc2a683a5158217ec033802700e601e41758ac7176a393c07a807f076e214a03cc69f074a00a407a940e80e705cc57b8079007d019e0298017006651f41678af70af2404a01cc3a5059a04744539371025651840218067077100be0b98033002e014c15982c5057e009ca3e93c515ee2b0401f81af005d00ce02981052a6a0452018c031022a00c42a68695002e014c003843312ee0fec01980bf15ee1b4c36b97930f9e1f1415985b90cd21842018c031004e01cc1628049002e06341d28083024e04240458a850bd603cc1af803900c204f479e40838062012400b80730af217ac227407380a61a940249451004100c62e88052805f2b1c1778976802f014c02a8007002e0b3c013802f006204f40a0837712e601cc01482f70042012456c407995ee0bdc4bb403180a6005c1678027000e2a140188833009225dc079800505d6006456340639066012416794ed0646076c003803702c200642918655070219ec25c837705c201e40518f8a80632a140298017059e009c1668031102e4d9c86d8227072100c602a801702922a140178053059e009c19182cd03b6001c03183b3102237142ed812500e654d423680310a1a141c1e9822527dd01ce56e854d020900c654284170f5e1dac3288663010e51449f7402f80a6005c167802706460b34003806301ea18e41429535005e05042368a8524ae09ac4e583d107ae58c435f801309161252017c037050a03d402981db005e538c1c0889b150900be00b8053059e4fea00bc05303b6018c039808304b200bc01b8031271a005c6808a10805f014c0ed83270cde01cc142825900c601c401788a7010900be01783d6810b03d406891ff0f4e0b8c4bf408380e603d402981db00de020c02180d1006e052c1429628810700dc03993fb02a101ce0398083010a014c04a889c810f2afc56f8973017a2b12042c085004e015455f8add020a2b6415b80d70039021602180532f26076c02a80710bd61e9c54280d10d8e4d9c5c44083806e020c02985d12f26001c031805503d23cac04295571b9a36ac677897709963ca48078281041e46aa042d3b900af015c7ad820f041244e2041c05303b61744039979300aa564c10086c70a1a4f543d3804f150a4a5c56c807dae765024ac48423041e) (ReplayFast.packedGroup 5 0x6c0118009007e001403781db0f4e3734bc9814b0a8204640688e3100d618d41714023806e002401f8005278a076c3d380352f5200e401883270082046c337802900463cac0318dab00ee01946bc806100b6011a030c0611176591cbaf96352eaa05d46a391fa80cb002400281db064e00fc01897a90f4e0104346815108c24f1403283731712017200bc073002d00c6110803080df099c110806e80670884019404384ce010a013c153004d01c600b8eb1004d01ae133888880cf099c9fd40658516009a031ce89004d017e13382b880b3088437d4053a032009a020c2210d8d00e6aab8026806b51f4013402f845e005a015c27d004d00a60f58026804b040c013402383d2009a00fc10b004d007611081fe802b400c0129003228600a48e792592382504428c95ba80130054004800b004d0026001809500e211bc00a81eb00a63ac4004812f05861b7cb558f0b2f3e02049bb40098006025403880531d6207ac2378015001220d42a996aa8013025403880030f4e014c75881e903d6064c2378015045a39d45e3811d03ee0da430c85150012008c00e894f003e1fccb2696d28047011c8978a86801307dc27980d10012033a00ec00d1aa2257200ac015004e000c00d8193001a014c04a846108de010c01781d500f643f400e802b0a460d2a00ec0cd13f60bc497e40158006006c0c9800d012a11842378261063e00549dc804f17da195c00e83d707cd007655780b5199634ea00ac0030036064c04a846f08da11840298eb1001a22ec1b881d5003a006413f8035077658b47a38015004500d613f81eb045a4c4c06c811d0013002428b401d88de00ac54b8075003a0332015c0d106e62d82011d70703ae096a005c23d0019000e01b8023000e00041338023059a0ecc01a80490646001411880170072010c32a80930006002c073808f00ce0f4402c4003859a099c0da8e4f00820dec015808f0006021c83c40398046000413382cd076600d4024863f000a0414191803901de04b49dc93af21aa3aa472785072832116c02f808f2e923b64031838d0a9a0bac5f44063829e49f47d9976322e5017e01481ab070900e60118231002e000413382cd076600d4024800506464f7c9fa8093011e195401c800b00ce018c02cc353011100e60248267071e010201ac001000a008c133803900b200d402185eb13ee58c40018a8d005100d6011883300460004002832104ce0b3401c805f275e00d42838a490a2604342b88a8d01ed017e166826727be538c04582dd1df9016613385eb039200f61eb8353036d00e6000826700460b341d980052756010c06b89f724c2000c96990752516))) (q (ReplayFast.packedGroup 4 0x33c40338e1301a2004c7184005806e000c00080272f264f1444e802119c64ee4022803c8007000c12c8001806e001407a80110002019c0024001801200fc00d8005000209bc9e28011000e076cbc98025003e00c4193866f0ce600a41e7802b07ee173ca3d85372e2e005c016401b800a000400483f70a6e0a149e280112f260094a1787af06de013401c401780d208242124011800a0a140048001000a076c45383270cde0212004c01b000a00041e7800900ce09ac1058dcd005d00260008005079e09ac1dd820b00e100060028d31000233c4135801300aa00142308009050a00fc03682cd08da11bc01982150f5e125468a80cd0d2a0172004c037000a34c400283510002001415993d904de0a1408e965500120d941e7852119e209ac76680110026082c1fa83bb105206e49fa937d05c6005c6fd84cb101a0ca490f4009a9c60f3c13583ba800b008c01d8037000a008c0218376800b008c0288009000a00fc0188057001200140ed83270ce619bc338803f00625cec011801f004a00d49e280470056130c02993ff003a0104286877d27aa5024027849106f2016c837807d0096016202dc0e5015a083c27e4047801200fc00281db064e19c4b9d8023006a4f14015805327fe010428693d52812013c01ccbed2552345a011c009000e) (q (ReplayFast.packedGroup 2 0x5e4c9e2889d0042338c9dc804517d9001e000825900060014105800900920e3c9039011000e452a004c20b001a000412c80370006064c00281bf004200543f182f500320e349044007806e06fc9f491ee800b00dc001800103260014003800b2f2600fc9e2806f001e017c162887a800f148407a95d30a7a) (ReplayFast.packedGroup 0 0x200dc0018005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37561 : (runProg 6 (evenMask 217) (s37561,get4 s37561 0) p37561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h48 h58 h76 h82 h84 h86 h88 h98 h104 h106 h124
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u94 := (R u88 (R u86 (R u82 Z1113 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s37561 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4024 u106 106),(R (R Z6970 u58 58) u70 70),(R u1 Z3 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5177 u106 106),(R Z7680 u118 118),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2053 u36 36),(R (R Z5691 u106 106) u124 124),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z3057 127),(R Z6288 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4648,(R Z7070 u85 85),(R u65 Z238 65)⟩,⟨Z1324,(R Z5277 u84 84),(R (R Z7762 u58 58) u98 98),Z1324⟩,⟨Z2327,(R (R Z5766 u36 36) u124 124),Z2327,Z2327⟩,⟨(R u127 Z3257 127),(R (R Z6527 u94 94) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4836 u124 124),(R (R Z7343 u94 94) u98 98),(R u76 Z486 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5511 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),(R Z5838 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3510,(R Z6682 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z694,Z5104,Z7574,Z694⟩,⟨Z1893,(R Z5586 u124 124),Z1893,Z1893⟩,⟨(R Z2777 u22 22),(R Z6050 u70 70),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3710,(R Z6827 u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4240 u48 48) u84 84),(R (R Z6987 u70 70) u94 94),(R (R u65 Z34 65) u81 81)⟩,⟨Z1129,(R (R Z5215 u84 84) u106 106),(R Z7702 u94 94),Z1129⟩,⟨Z2137,(R Z5716 u36 36),Z2137,Z2137⟩,⟨(R u63 Z3127 63),(R Z6338 u85 85),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4716 u48 48) u124 124),Z7114,(R u15 Z320 15)⟩,⟨Z1376,(R (R Z5299 u48 48) u84 84),(R Z7798 u104 104),Z1376⟩,⟨Z2355,(R Z5782 u36 36),Z2355,Z2355⟩,⟨(R u127 Z3298 127),(R Z6560 u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4861 u36 36) u106 106),Z7372,(R u79 Z550 79)⟩,⟨(R u88 Z1649 88),Z5537,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z5854,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3553,(R Z6707 u58 58),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z731 15),(R Z5123 u48 48),Z7609,(R u15 Z731 15)⟩,⟨Z1922,(R (R Z5610 u36 36) u106 106),Z1922,Z1922⟩,⟨(R u127 Z2850 127),(R Z6090 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3765,(R (R Z6846 u98 98) u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4496,(R (R Z7007 u70 70) u118 118),(R u1 Z102 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5237 u36 36) u84 84),(R Z7724 u94 94),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2211,(R Z5733 u106 106),Z2211,Z2211⟩,⟨Z3197,Z6440,Z3197,Z3197⟩⟩,⟨⟨(R Z377 u24 24),(R Z4773 u84 84),Z7147,(R Z377 u24 24)⟩,⟨Z1405,(R Z5439 u48 48),(R (R Z7821 u104 104) u118 118),Z1405⟩,⟨Z2389,(R (R Z5798 u48 48) u106 106),Z2389,Z2389⟩,⟨Z3355,(R Z6603 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4885 u48 48) u106 106),(R (R Z7422 u58 58) u85 85),(R u76 Z607 76)⟩,⟨Z1737,Z5553,Z1737,Z1737⟩,⟨(R u113 Z2635 113),(R Z5895 u85 85),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3602,Z6736,Z3602,Z3602⟩⟩,⟨⟨(R u79 Z752 79),Z5143,(R (R Z7633 u94 94) u98 98),(R u79 Z752 79)⟩,⟨Z1939,(R Z5637 u106 106),Z1939,Z1939⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6130 u98 98),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3829,(R Z6882 u58 58),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4584 u36 36) u124 124),(R (R Z7025 u70 70) u118 118),(R Z164 u36 36)⟩,⟨(R Z1285 u81 81),(R (R Z5261 u84 84) u106 106),(R Z7744 u98 98),(R Z1285 u81 81)⟩,⟨Z2242,(R Z5750 u124 124),Z2242,Z2242⟩,⟨(R u63 Z3235 63),(R Z6486 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4815,(R (R Z7172 u58 58) u118 118),(R u65 Z441 65)⟩,⟨(R Z1496 u94 94),(R Z5477 u48 48),(R (R Z7842 u58 58) u118 118),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5816 u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3418,(R Z6644 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5063 u36 36) u84 84),(R (R (R Z7452 u58 58) u85 85) u98 98),(R u79 Z646 79)⟩,⟨Z1815,(R (R Z5570 u106 106) u124 124),Z1815,Z1815⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z5992 u98 98),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3642,(R (R Z6783 u85 85) u98 98),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z794 79),Z5159,(R (R Z7651 u58 58) u98 98),(R u79 Z794 79)⟩,⟨Z2003,(R (R Z5665 u36 36) u106 106),Z2003,Z2003⟩,⟨Z2961,(R Z6234 u85 85),Z2961,Z2961⟩,⟨Z3875,(R Z6928 u70 70),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4140,(R (R Z6975 u70 70) u104 104),(R u1 Z9 1)⟩,⟨Z978,(R Z5183 u48 48),(R Z7686 u58 58),Z978⟩,⟨Z2095,(R (R Z5703 u48 48) u124 124),Z2095,Z2095⟩,⟨(R Z3068 u124 124),(R Z6300 u85 85),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z260,(R (R Z4665 u106 106) u124 124),(R Z7079 u85 85),Z260⟩,⟨(R u82 Z1334 82),(R Z5282 u84 84),(R (R Z7766 u98 98) u118 118),(R u82 Z1334 82)⟩,⟨Z2331,(R (R (R Z5770 u36 36) u48 48) u106 106),Z2331,Z2331⟩,⟨(R u127 Z3261 127),(R Z6536 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4849 u36 36),(R Z7350 u94 94),(R u76 Z497 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5521,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2528 113),(R Z5842 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3517,(R Z6686 u58 58),Z3517,Z3517⟩⟩,⟨⟨Z704,(R Z5108 u106 106),(R Z7591 u98 98),Z704⟩,⟨Z1900,Z5595,Z1900,Z1900⟩,⟨(R u63 Z2808 63),(R (R Z6058 u70 70) u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3719,(R Z6833 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4368,(R (R (R Z6991 u58 58) u70 70) u94 94),(R u1 Z39 1)⟩,⟨(R Z1154 u24 24),(R Z5221 u84 84),(R (R Z7710 u94 94) u118 118),(R Z1154 u24 24)⟩,⟨Z2143,(R Z5721 u48 48),Z2143,Z2143⟩,⟨(R u63 Z3140 63),(R (R Z6347 u58 58) u85 85),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4754,(R (R Z7118 u94 94) u98 98),(R u79 Z335 79)⟩,⟨Z1388,(R (R Z5305 u84 84) u124 124),(R Z7806 u118 118),Z1388⟩,⟨Z2365,(R (R Z5786 u36 36) u124 124),Z2365,Z2365⟩,⟨Z3317,(R (R Z6566 u58 58) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z557 79),(R Z4865 u36 36),(R (R Z7382 u58 58) u104 104),(R u79 Z557 79)⟩,⟨Z1659,Z5541,Z1659,Z1659⟩,⟨(R u49 Z2597 49),(R (R Z5858 u48 48) u124 124),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3563,(R Z6713 u70 70),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z738 15),(R Z5128 u36 36),(R (R Z7616 u104 104) u118 118),(R u15 Z738 15)⟩,⟨Z1927,(R Z5616 u36 36),Z1927,Z1927⟩,⟨Z2860,(R (R Z6098 u58 58) u70 70),Z2860,Z2860⟩,⟨Z3787,(R Z6866 u104 104),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4520,(R Z7011 u70 70),(R u65 Z117 65)⟩,⟨Z1257,(R (R Z5245 u84 84) u124 124),(R (R Z7728 u94 94) u118 118),Z1257⟩,⟨Z2217,(R Z5737 u106 106),Z2217,Z2217⟩,⟨(R Z3202 u58 58),(R Z6448 u58 58),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4780 u48 48) u84 84),(R Z7154 u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1421,(R Z5454 u36 36),(R (R Z7826 u58 58) u104 104),Z1421⟩,⟨(R Z2396 u106 106),(R Z5803 u48 48),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3375,(R Z6623 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z611 76),(R Z4890 u48 48),(R Z7429 u85 85),(R u76 Z611 76)⟩,⟨(R Z1787 u36 36),Z5558,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2652,Z5918,Z2652,Z2652⟩,⟨Z3615,Z6745,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z757 79),Z5147,(R Z7638 u94 94),(R u79 Z757 79)⟩,⟨Z1943,(R (R Z5648 u48 48) u124 124),Z1943,Z1943⟩,⟨(R u49 Z2929 49),(R Z6143 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3854,(R (R Z6890 u70 70) u94 94),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z174,(R Z4596 u106 106),(R (R Z7029 u70 70) u118 118),Z174⟩,⟨Z1289,(R Z5265 u84 84),(R (R Z7748 u98 98) u104 104),Z1289⟩,⟨Z2273,(R (R Z5754 u36 36) u106 106),Z2273,Z2273⟩,⟨(R u63 Z3241 63),(R (R Z6494 u94 94) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4819 u106 106),Z7324,(R u65 Z450 65)⟩,⟨Z1504,(R (R Z5490 u48 48) u106 106),(R Z7847 u58 58),Z1504⟩,⟨(R Z2501 u104 104),(R (R Z5821 u106 106) u124 124),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3452,(R (R Z6651 u58 58) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z657 79),(R Z5070 u84 84),(R (R Z7469 u85 85) u104 104),(R u79 Z657 79)⟩,⟨Z1854,Z5574,Z1854,Z1854⟩,⟨(R u49 Z2707 49),Z6018,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3663,(R (R Z6791 u85 85) u118 118),Z3663,Z3663⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z5164,(R Z7667 u104 104),(R u86 (R u82 Z907 82) 86)⟩,⟨Z2022,(R (R Z5670 u36 36) u124 124),Z2022,Z2022⟩,⟨(R Z3013 u124 124),Z6246,(R Z3013 u124 124),(R Z3013 u124 124)⟩,⟨Z3880,(R (R Z6934 u70 70) u85 85),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4160,(R Z6979 u70 70),(R u65 Z20 65)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5189 u48 48),(R (R (R Z7690 u94 94) u98 98) u104 104),(R (R Z991 u18 18) u24 24)⟩,⟨Z2108,(R Z5708 u36 36),Z2108,Z2108⟩,⟨(R Z3093 u58 58),(R (R Z6310 u85 85) u98 98),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R Z271 u22 22),Z4676,Z7099,(R Z271 u22 22)⟩,⟨Z1350,(R (R Z5288 u48 48) u84 84),(R Z7777 u104 104),Z1350⟩,⟨Z2342,(R Z5774 u36 36),Z2342,Z2342⟩,⟨(R u63 Z3266 63),(R (R Z6544 u98 98) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4853,(R (R Z7355 u98 98) u104 104),(R u15 Z525 15)⟩,⟨Z1606,(R Z5528 u48 48),Z1606,Z1606⟩,⟨(R u113 Z2534 113),(R Z5846 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3524,(R Z6696 u118 118),Z3524,Z3524⟩⟩,⟨⟨(R Z720 u94 94),Z5112,(R (R Z7596 u58 58) u98 98),(R Z720 u94 94)⟩,⟨Z1907,Z5600,Z1907,Z1907⟩,⟨(R u63 Z2826 63),(R Z6068 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3735,(R (R Z6837 u94 94) u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4416 u124 124),(R (R Z6995 u70 70) u98 98),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5226 u84 84),(R (R Z7714 u94 94) u104 104),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2151,(R Z5725 u106 106),Z2151,Z2151⟩,⟨(R u127 Z3154 127),(R Z6408 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4761 u106 106),(R Z7123 u94 94),(R u79 Z344 79)⟩,⟨Z1393,(R (R Z5310 u84 84) u124 124),(R Z7811 u58 58),Z1393⟩,⟨(R Z2370 u48 48),Z5790,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3321,(R Z6576 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z599 76),Z4870,(R Z7391 u58 58),(R u76 Z599 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5545 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2619,(R Z5862 u124 124),Z2619,Z2619⟩,⟨Z3577,(R (R Z6721 u70 70) u98 98),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z744 79),Z5135,(R Z7622 u58 58),(R u79 Z744 79)⟩,⟨Z1931,Z5622,Z1931,Z1931⟩,⟨Z2871,Z6108,Z2871,Z2871⟩,⟨Z3810,(R Z6873 u58 58),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4540 u48 48),(R (R Z7015 u58 58) u70 70),(R u65 Z128 65)⟩,⟨Z1264,(R (R Z5251 u84 84) u106 106),(R (R (R Z7732 u58 58) u94 94) u118 118),Z1264⟩,⟨Z2224,Z5742,Z2224,Z2224⟩,⟨(R Z3224 u118 118),(R Z6456 u98 98),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u1 Z415 1),Z4799,Z7160,(R u1 Z415 1)⟩,⟨(R (R Z1442 u84 84) u124 124),Z5461,(R (R Z7830 u104 104) u118 118),(R (R Z1442 u84 84) u124 124)⟩,⟨(R Z2400 u106 106),(R Z5807 u48 48),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3392,(R Z6632 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u76 Z615 76),(R Z4898 u48 48),(R (R Z7436 u85 85) u94 94),(R u76 Z615 76)⟩,⟨Z1797,(R Z5562 u48 48),Z1797,Z1797⟩,⟨(R Z2670 u36 36),Z5960,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3619,Z6767,Z3619,Z3619⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5151 u36 36),(R (R Z7642 u58 58) u94 94),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),Z5655,(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2943 113),Z6152,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3861,(R Z6896 u70 70),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4612,(R (R Z7033 u58 58) u70 70),(R u76 Z182 76)⟩,⟨(R (R Z1310 u18 18) u58 58),(R (R Z5269 u36 36) u84 84),(R (R (R Z7752 u98 98) u104 104) u118 118),(R (R Z1310 u18 18) u58 58)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5758 u36 36),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3249 127),(R (R Z6506 u94 94) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z466,Z4823,(R Z7330 u118 118),Z466⟩,⟨Z1512,(R Z5499 u48 48),(R (R Z7851 u58 58) u118 118),Z1512⟩,⟨(R Z2505 u104 104),(R Z5826 u124 124),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3460,Z6663,Z3460,Z3460⟩⟩,⟨⟨Z669,Z5090,(R (R Z7478 u58 58) u85 85),Z669⟩,⟨(R (R Z1867 u98 98) u104 104),Z5578,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6027 u58 58),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3682,Z6812,Z3682,Z3682⟩⟩,⟨⟨Z922,(R Z5168 u48 48),(R (R Z7671 u104 104) u118 118),Z922⟩,⟨(R Z2028 u104 104),Z5677,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6256 u98 98),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩,⟨Z3884,(R (R (R Z6945 u58 58) u70 70) u85 85),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4188,(R (R Z6983 u70 70) u94 94),(R u65 Z25 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5211 u84 84),(R (R Z7694 u94 94) u98 98),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z2131 u106 106),(R Z5712 u36 36),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3097 u58 58),(R (R Z6324 u85 85) u104 104),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4696 u48 48),(R Z7108 u98 98),(R u15 Z305 15)⟩,⟨Z1369,(R (R Z5295 u84 84) u106 106),Z7788,Z1369⟩,⟨Z2347,(R Z5778 u36 36),Z2347,Z2347⟩,⟨(R u63 Z3273 63),(R Z6552 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4857 u124 124),(R (R Z7361 u58 58) u98 98),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1628 u24 24),Z5533,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2542 49),(R (R Z5850 u106 106) u124 124),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3539,(R Z6702 u118 118),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z726 15),Z5116,Z7602,(R u15 Z726 15)⟩,⟨Z1917,Z5605,Z1917,Z1917⟩,⟨(R u127 Z2841 127),(R Z6080 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3741,(R Z6842 u98 98),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4468,(R (R (R Z6999 u70 70) u98 98) u118 118),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5233 u84 84) u124 124),(R Z7718 u94 94),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2189,Z5729,Z2189,Z2189⟩,⟨(R u127 Z3165 127),Z6428,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z357,(R Z4769 u84 84),(R Z7129 u98 98),Z357⟩,⟨Z1398,(R Z5427 u48 48),(R Z7816 u58 58),Z1398⟩,⟨Z2382,(R Z5794 u124 124),Z2382,Z2382⟩,⟨Z3327,Z6592,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z603 76),(R Z4876 u106 106),(R Z7396 u58 58),(R u76 Z603 76)⟩,⟨(R Z1733 u36 36),(R (R Z5549 u36 36) u124 124),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2624 113),(R Z5870 u48 48),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3593,(R Z6728 u70 70),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z748 79),Z5139,Z7627,(R u79 Z748 79)⟩,⟨Z1935,(R Z5630 u124 124),Z1935,Z1935⟩,⟨(R Z2884 u24 24),Z6120,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3823,Z6878,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4564 u36 36) u106 106),(R (R Z7019 u70 70) u104 104),Z141⟩,⟨Z1271,(R Z5257 u84 84),(R (R Z7740 u58 58) u98 98),Z1271⟩,⟨Z2237,Z5746,Z2237,Z2237⟩,⟨(R (R Z3229 u94 94) u118 118),Z6472,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z426 1),Z4810,(R Z7165 u118 118),(R u1 Z426 1)⟩,⟨Z1471,(R (R Z5469 u36 36) u48 48),(R Z7836 u58 58),Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5812 u48 48) u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3399,(R Z6638 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z621 15),(R Z5059 u84 84),(R (R (R Z7443 u58 58) u85 85) u94 94),(R u15 Z621 15)⟩,⟨Z1808,(R Z5566 u106 106),Z1808,Z1808⟩,⟨(R Z2694 u124 124),Z5980,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3635,(R Z6777 u118 118),Z3635,Z3635⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5155 u36 36) u124 124),(R Z7647 u98 98),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1977,Z5660,Z1977,Z1977⟩,⟨(R u113 Z2953 113),(R Z6163 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3866,(R Z6920 u70 70),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4624 u106 106),Z7055,(R u1 Z200 1)⟩,⟨Z1317,(R (R (R Z5273 u36 36) u48 48) u84 84),(R (R Z7758 u58 58) u98 98),Z1317⟩,⟨Z2317,(R Z5762 u36 36),Z2317,Z2317⟩,⟨(R u127 Z3253 127),(R Z6519 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z482 u12 12),Z4827,Z7339,(R Z482 u12 12)⟩,⟨(R Z1522 u22 22),(R Z5506 u124 124),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2513 49),Z5831,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3500,(R Z6669 u58 58),Z3500,Z3500⟩⟩,⟨⟨Z690,Z5099,(R (R Z7487 u58 58) u85 85),Z690⟩,⟨Z1871,(R (R Z5582 u48 48) u124 124),Z1871,Z1871⟩,⟨Z2767,(R Z6038 u70 70),Z2767,Z2767⟩,⟨Z3696,(R Z6819 u98 98),Z3696,Z3696⟩⟩,⟨⟨Z961,(R Z5173 u106 106),Z7675,Z961⟩,⟨Z2040,(R Z5683 u48 48),Z2040,Z2040⟩,⟨(R u63 Z3024 63),Z6275,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z4005,(R (R Z6964 u70 70) u104 104),Z4005,Z4005⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4028,(R (R Z6971 u70 70) u94 94),(R u1 Z4 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z5178,(R Z7681 u58 58),(R (R Z966 u81 81) u84 84)⟩,⟨Z2083,(R Z5692 u106 106),Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z6290 u58 58),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4652 u106 106),(R (R Z7071 u85 85) u94 94),(R (R Z244 u70 70) u85 85)⟩,⟨(R u82 Z1328 82),(R (R Z5278 u84 84) u106 106),(R Z7763 u98 98),(R u82 Z1328 82)⟩,⟨Z2328,(R Z5767 u36 36),Z2328,Z2328⟩,⟨(R u127 Z3258 127),(R (R Z6528 u94 94) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 Z488 76),Z4838,(R (R Z7346 u94 94) u104 104),(R u76 Z488 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5512,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),(R (R Z5839 u48 48) u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3512,(R Z6683 u118 118),Z3512,Z3512⟩⟩,⟨⟨Z695,(R Z5105 u36 36),(R Z7577 u58 58),Z695⟩,⟨Z1894,Z5587,Z1894,Z1894⟩,⟨(R Z2778 u22 22),(R Z6052 u70 70),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3713,(R Z6828 u58 58),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z35,Z4336,(R (R Z6988 u70 70) u94 94),Z35⟩,⟨Z1141,(R Z5216 u84 84),(R Z7707 u94 94),Z1141⟩,⟨Z2138,Z5717,Z2138,Z2138⟩,⟨(R u63 Z3128 63),(R Z6340 u85 85),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4720 u48 48),Z7115,(R u79 Z328 79)⟩,⟨Z1381,(R Z5300 u84 84),(R Z7800 u104 104),Z1381⟩,⟨Z2356,(R (R Z5783 u36 36) u48 48),Z2356,Z2356⟩,⟨(R u127 Z3299 127),(R (R Z6562 u98 98) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4862 u36 36),(R Z7375 u118 118),(R u79 Z551 79)⟩,⟨(R u88 Z1650 88),(R Z5538 u48 48),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z5855 u124 124),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3557,(R Z6708 u58 58),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z732 15),(R Z5125 u124 124),(R Z7612 u104 104),(R u15 Z732 15)⟩,⟨Z1923,(R (R Z5613 u36 36) u48 48),Z1923,Z1923⟩,⟨(R u127 Z2852 127),(R Z6092 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3769,(R (R Z6847 u58 58) u98 98),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4500 u48 48),(R (R Z7008 u58 58) u70 70),(R u1 Z104 1)⟩,⟨Z1235,(R Z5238 u84 84),(R (R Z7725 u94 94) u118 118),Z1235⟩,⟨Z2212,(R (R Z5734 u48 48) u106 106),Z2212,Z2212⟩,⟨(R Z3198 u58 58),(R Z6442 u118 118),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4774 u36 36) u84 84),(R Z7150 u118 118),(R Z378 u24 24)⟩,⟨Z1407,Z5443,(R (R Z7822 u58 58) u104 104),Z1407⟩,⟨Z2390,(R Z5799 u106 106),Z2390,Z2390⟩,⟨Z3357,Z6608,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z608 76),(R Z4886 u106 106),(R (R Z7423 u85 85) u94 94),(R u76 Z608 76)⟩,⟨Z1765,(R Z5555 u48 48),Z1765,Z1765⟩,⟨(R u113 Z2636 113),Z5903,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3604,(R Z6737 u94 94),Z3604,Z3604⟩⟩,⟨⟨(R u79 Z753 79),(R Z5144 u48 48),(R Z7634 u94 94),(R u79 Z753 79)⟩,⟨Z1940,Z5638,Z1940,Z1940⟩,⟨Z2912,(R Z6132 u98 98),Z2912,Z2912⟩,⟨Z3830,(R (R Z6883 u58 58) u118 118),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4588 u36 36),(R (R Z7026 u58 58) u70 70),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1286 u81 81),(R Z5262 u84 84),(R Z7745 u98 98),(R Z1286 u81 81)⟩,⟨Z2245,Z5751,Z2245,Z2245⟩,⟨(R u63 Z3237 63),(R Z6488 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4816 u36 36),(R Z7295 u85 85),(R u65 Z446 65)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5481 u106 106),(R Z7844 u118 118),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2492,(R Z5817 u106 106),Z2492,Z2492⟩,⟨Z3420,(R (R Z6647 u104 104) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z647 79),(R Z5064 u84 84),(R (R Z7454 u85 85) u104 104),(R u79 Z647 79)⟩,⟨Z1817,(R Z5571 u106 106),Z1817,Z1817⟩,⟨(R (R Z2699 u84 84) u124 124),Z5996,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3644,(R Z6785 u85 85),Z3644,Z3644⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5161 u48 48),(R Z7659 u58 58),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,(R Z5667 u36 36),Z2015,Z2015⟩,⟨Z2998,(R Z6236 u85 85),Z2998,Z2998⟩,⟨Z3876,(R Z6929 u70 70),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4144,(R Z6976 u70 70),(R u1 Z12 1)⟩,⟨Z979,Z5186,(R (R Z7687 u58 58) u118 118),Z979⟩,⟨Z2096,(R Z5704 u48 48),Z2096,Z2096⟩,⟨Z3080,(R Z6302 u85 85),Z3080,Z3080⟩⟩,⟨⟨Z262,(R Z4669 u106 106),(R (R Z7080 u85 85) u118 118),Z262⟩,⟨(R Z1337 u94 94),(R (R Z5283 u84 84) u124 124),(R (R Z7767 u58 58) u98 98),(R Z1337 u94 94)⟩,⟨Z2338,(R (R Z5771 u36 36) u106 106),Z2338,Z2338⟩,⟨(R u127 Z3263 127),(R Z6539 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 Z499 76),Z4850,(R (R Z7351 u94 94) u118 118),(R u76 Z499 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5522 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),(R (R Z5843 u48 48) u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3519,(R Z6687 u58 58),Z3519,Z3519⟩⟩,⟨⟨Z710,Z5109,(R Z7592 u98 98),Z710⟩,⟨Z1901,Z5597,Z1901,Z1901⟩,⟨(R u63 Z2811 63),(R (R Z6062 u70 70) u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3722,(R Z6834 u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4385,(R (R Z6992 u70 70) u98 98),(R u1 Z40 1)⟩,⟨(R u88 Z1161 88),(R Z5222 u84 84),(R (R Z7711 u58 58) u94 94),(R u88 Z1161 88)⟩,⟨Z2145,Z5722,Z2145,Z2145⟩,⟨(R u127 Z3151 127),(R (R Z6348 u58 58) u85 85),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4757,(R Z7119 u94 94),(R u79 Z340 79)⟩,⟨Z1389,(R (R Z5307 u48 48) u84 84),(R Z7807 u58 58),Z1389⟩,⟨Z2366,(R Z5787 u36 36),Z2366,Z2366⟩,⟨Z3318,(R (R Z6567 u58 58) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4866 u36 36) u124 124),(R Z7387 u58 58),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5542 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),(R Z5859 u48 48),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3566,(R Z6715 u70 70),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z741 15),Z5129,(R (R Z7617 u58 58) u104 104),(R u15 Z741 15)⟩,⟨Z1928,(R Z5618 u106 106),Z1928,Z1928⟩,⟨Z2862,(R (R Z6099 u58 58) u70 70),Z2862,Z2862⟩,⟨Z3793,(R (R Z6867 u104 104) u118 118),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4525 u106 106),(R Z7012 u70 70),(R u65 Z118 65)⟩,⟨Z1259,(R Z5247 u84 84),(R (R Z7729 u58 58) u94 94),Z1259⟩,⟨Z2218,Z5738,Z2218,Z2218⟩,⟨(R Z3203 u58 58),(R Z6450 u94 94),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z406,(R Z4781 u84 84),(R Z7155 u104 104),Z406⟩,⟨(R u76 Z1423 76),(R Z5457 u106 106),(R Z7827 u104 104),(R u76 Z1423 76)⟩,⟨(R Z2397 u106 106),Z5804,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3376,(R Z6624 u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z612 76),Z4891,(R Z7431 u85 85),(R u76 Z612 76)⟩,⟨(R Z1788 u36 36),(R Z5559 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2654,(R Z5947 u118 118),Z2654,Z2654⟩,⟨Z3616,(R Z6746 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z760 15),(R Z5148 u36 36),(R Z7639 u94 94),(R u15 Z760 15)⟩,⟨Z1944,(R Z5649 u48 48),Z1944,Z1944⟩,⟨(R u49 Z2930 49),(R Z6144 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3858,(R (R Z6891 u70 70) u98 98),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4600,(R (R Z7030 u58 58) u70 70),(R u76 Z176 76)⟩,⟨Z1291,(R (R Z5266 u84 84) u124 124),(R (R Z7749 u98 98) u104 104),Z1291⟩,⟨(R u76 Z2275 76),(R Z5755 u36 36),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3242 63),(R (R Z6495 u94 94) u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4820,(R Z7325 u104 104),(R u65 Z452 65)⟩,⟨Z1506,(R (R Z5492 u106 106) u124 124),(R (R Z7848 u58 58) u118 118),Z1506⟩,⟨(R Z2502 u104 104),(R Z5822 u106 106),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3454,(R (R Z6652 u58 58) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5071 u84 84) u124 124),(R (R Z7471 u85 85) u104 104),(R u79 Z658 79)⟩,⟨Z1864,(R Z5575 u124 124),Z1864,Z1864⟩,⟨(R u49 Z2719 49),Z6020,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3665,(R (R Z6792 u58 58) u85 85),Z3665,Z3665⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R Z5165 u106 106),(R Z7668 u104 104),(R u86 (R u82 Z908 82) 86)⟩,⟨(R Z2024 u104 104),(R Z5671 u36 36),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3014 u106 106) u124 124),Z6248,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,⟨Z3881,(R (R (R Z6935 u70 70) u85 85) u94 94),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4168,(R (R Z6980 u70 70) u118 118),(R u65 Z21 65)⟩,⟨(R (R Z992 u18 18) u24 24),Z5191,(R (R Z7691 u94 94) u98 98),(R (R Z992 u18 18) u24 24)⟩,⟨Z2122,(R Z5709 u36 36),Z2122,Z2122⟩,⟨(R Z3094 u58 58),(R (R Z6312 u85 85) u98 98),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4680 u48 48),(R Z7105 u118 118),(R Z272 u22 22)⟩,⟨Z1363,(R (R Z5290 u84 84) u124 124),(R Z7779 u104 104),Z1363⟩,⟨Z2343,(R (R Z5775 u36 36) u48 48),Z2343,Z2343⟩,⟨(R u63 Z3268 63),(R Z6547 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4854,(R Z7357 u98 98),(R u15 Z530 15)⟩,⟨Z1618,(R Z5530 u124 124),Z1618,Z1618⟩,⟨(R u113 Z2537 113),(R (R Z5847 u48 48) u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3525,(R Z6697 u58 58),Z3525,Z3525⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5113 u124 124),Z7597,(R (R Z721 u70 70) u94 94)⟩,⟨Z1911,(R Z5601 u106 106),Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R (R Z6074 u70 70) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3737,(R (R Z6838 u58 58) u94 94),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4436,(R (R Z6996 u70 70) u98 98),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5228 u84 84) u106 106),(R (R Z7715 u94 94) u104 104),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2154,Z5726,Z2154,Z2154⟩,⟨(R u127 Z3162 127),(R Z6410 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4764 u48 48),(R Z7125 u94 94),(R u79 Z346 79)⟩,⟨Z1394,(R Z5311 u84 84),(R Z7813 u118 118),Z1394⟩,⟨Z2376,Z5791,Z2376,Z2376⟩,⟨Z3324,Z6580,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z600 76),Z4871,Z7392,(R u76 Z600 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5546 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),(R (R Z5864 u48 48) u124 124),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3578,(R Z6723 u70 70),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z745 79),(R Z5136 u124 124),Z7623,(R u79 Z745 79)⟩,⟨Z1932,(R Z5623 u124 124),Z1932,Z1932⟩,⟨(R Z2881 u24 24),(R Z6110 u85 85),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3813,Z6875,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4556 u36 36),(R (R Z7016 u70 70) u104 104),(R u65 Z129 65)⟩,⟨Z1265,(R (R Z5254 u48 48) u84 84),(R Z7733 u98 98),Z1265⟩,⟨Z2229,(R Z5743 u48 48),Z2229,Z2229⟩,⟨(R (R Z3225 u94 94) u118 118),Z6460,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4803 u36 36),(R Z7161 u118 118),(R u1 Z420 1)⟩,⟨Z1447,(R Z5464 u36 36),(R (R Z7831 u58 58) u104 104),Z1447⟩,⟨Z2401,Z5808,Z2401,Z2401⟩,⟨Z3394,(R Z6633 u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u76 Z616 76),(R (R Z4899 u48 48) u124 124),(R (R (R Z7437 u85 85) u94 94) u104 104),(R u76 Z616 76)⟩,⟨Z1798,Z5563,Z1798,Z1798⟩,⟨(R Z2671 u36 36),Z5968,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3620,(R Z6768 u94 94),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z786 79),(R Z5152 u36 36),(R Z7644 u98 98),(R u79 Z786 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z5656 u106 106),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2946 113),Z6156,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3862,(R Z6898 u70 70),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4616 u124 124),(R (R Z7034 u70 70) u118 118),(R u76 Z185 76)⟩,⟨(R Z1311 u58 58),(R (R (R Z5270 u36 36) u84 84) u106 106),(R (R (R Z7753 u58 58) u98 98) u104 104),(R Z1311 u58 58)⟩,⟨Z2295,(R (R Z5759 u36 36) u124 124),Z2295,Z2295⟩,⟨(R u127 Z3250 127),(R (R Z6507 u94 94) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z478,(R Z4824 u124 124),(R Z7332 u94 94),Z478⟩,⟨Z1513,(R Z5503 u48 48),(R (R Z7852 u58 58) u118 118),Z1513⟩,⟨(R u49 Z2509 49),Z5827,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3463,Z6664,Z3463,Z3463⟩⟩,⟨⟨Z671,(R Z5092 u36 36),(R Z7480 u85 85),Z671⟩,⟨(R Z1868 u98 98),(R Z5579 u124 124),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2755,(R Z6028 u58 58),Z2755,Z2755⟩,⟨Z3684,Z6814,Z3684,Z3684⟩⟩,⟨⟨Z923,Z5169,(R (R Z7672 u58 58) u104 104),Z923⟩,⟨Z2029,(R Z5678 u124 124),Z2029,Z2029⟩,⟨Z3018,Z6260,Z3018,Z3018⟩,⟨Z3885,(R Z6959 u70 70),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4216 u36 36) u84 84),(R (R Z6984 u70 70) u94 94),(R u65 Z27 65)⟩,⟨(R Z1045 u22 22),(R (R Z5212 u36 36) u84 84),(R (R (R Z7695 u94 94) u98 98) u118 118),(R Z1045 u22 22)⟩,⟨(R Z2133 u106 106),(R (R Z5713 u36 36) u48 48),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3124,(R Z6328 u85 85),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z308 15),(R Z4704 u124 124),(R Z7111 u104 104),(R u15 Z308 15)⟩,⟨Z1370,(R (R (R Z5296 u84 84) u106 106) u124 124),(R Z7789 u118 118),Z1370⟩,⟨Z2348,(R (R Z5779 u36 36) u48 48),Z2348,Z2348⟩,⟨(R u127 Z3292 127),(R Z6555 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4858,Z7365,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1629,Z5534,Z1629,Z1629⟩,⟨(R u49 Z2544 49),(R Z5851 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3540,(R Z6703 u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z727 15),(R Z5117 u36 36),(R Z7603 u118 118),(R u15 Z727 15)⟩,⟨Z1918,(R Z5606 u124 124),Z1918,Z1918⟩,⟨(R u127 Z2846 127),(R Z6082 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3746,(R Z6843 u98 98),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4476 u36 36),(R (R (R Z7000 u58 58) u70 70) u98 98),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5234 u84 84),(R Z7719 u94 94),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2191,(R Z5730 u124 124),Z2191,Z2191⟩,⟨(R u127 Z3166 127),Z6430,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z366,(R Z4770 u84 84),(R (R Z7130 u98 98) u104 104),Z366⟩,⟨Z1399,(R Z5429 u124 124),(R (R Z7817 u58 58) u118 118),Z1399⟩,⟨Z2383,Z5795,Z2383,Z2383⟩,⟨Z3328,(R Z6596 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z604 76),(R Z4879 u48 48),(R (R Z7397 u58 58) u118 118),(R u76 Z604 76)⟩,⟨(R Z1734 u36 36),(R Z5550 u36 36),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2632 113),(R (R Z5871 u48 48) u124 124),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3595,(R (R Z6729 u70 70) u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z749 79),Z5140,(R Z7628 u118 118),(R u79 Z749 79)⟩,⟨Z1936,(R Z5633 u106 106),Z1936,Z1936⟩,⟨(R Z2885 u24 24),Z6122,(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3826,(R Z6879 u118 118),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z147,(R Z4568 u36 36),(R (R (R Z7020 u70 70) u104 104) u118 118),Z147⟩,⟨Z1277,(R (R Z5258 u36 36) u84 84),(R (R Z7741 u98 98) u104 104),Z1277⟩,⟨Z2238,(R Z5747 u48 48),Z2238,Z2238⟩,⟨(R u63 Z3232 63),Z6474,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4811 u124 124),(R Z7166 u58 58),(R u65 Z434 65)⟩,⟨Z1492,(R Z5470 u36 36),(R Z7839 u58 58),Z1492⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5813 u48 48),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3412,(R Z6639 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z622 15),(R Z5060 u84 84),(R (R (R Z7446 u85 85) u98 98) u104 104),(R u15 Z622 15)⟩,⟨Z1812,(R Z5567 u106 106),Z1812,Z1812⟩,⟨(R (R Z2695 u84 84) u124 124),Z5982,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3637,(R Z6778 u58 58),Z3637,Z3637⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5156 u36 36),(R Z7648 u98 98),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1978,(R Z5661 u124 124),Z1978,Z1978⟩,⟨(R u113 Z2955 113),(R Z6164 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3868,(R (R Z6922 u70 70) u98 98),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4628,(R Z7057 u94 94),(R u1 Z201 1)⟩,⟨Z1318,(R (R Z5274 u36 36) u84 84),(R Z7759 u98 98),Z1318⟩,⟨Z2318,(R Z5763 u36 36),Z2318,Z2318⟩,⟨(R u127 Z3254 127),(R Z6522 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4828 u36 36),Z7340,(R Z483 u12 12)⟩,⟨(R Z1525 u22 22),(R Z5508 u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2514 49),(R Z5832 u48 48),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3505,(R Z6671 u58 58),Z3505,Z3505⟩⟩,⟨⟨Z691,(R Z5100 u124 124),(R (R (R Z7488 u58 58) u85 85) u118 118),Z691⟩,⟨Z1873,(R Z5583 u48 48),Z1873,Z1873⟩,⟨Z2774,(R Z6040 u70 70),Z2774,Z2774⟩,⟨Z3697,(R Z6822 u104 104),Z3697,Z3697⟩⟩,⟨⟨Z962,(R (R Z5174 u48 48) u106 106),(R Z7676 u118 118),Z962⟩,⟨Z2046,(R Z5688 u106 106),Z2046,Z2046⟩,⟨(R u63 Z3025 63),Z6276,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z4007,(R Z6965 u70 70),Z4007,Z4007⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4036 u48 48),(R (R Z6972 u70 70) u98 98),(R u1 Z5 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5179 u48 48),(R Z7684 u58 58),(R (R Z967 u81 81) u84 84)⟩,⟨Z2084,Z5693,Z2084,Z2084⟩,⟨(R u127 Z3062 127),(R Z6292 u58 58),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z249,(R (R Z4660 u48 48) u106 106),(R (R Z7075 u85 85) u104 104),Z249⟩,⟨(R u82 Z1329 82),(R Z5279 u84 84),(R (R Z7764 u98 98) u118 118),(R u82 Z1329 82)⟩,⟨Z2329,(R (R Z5768 u36 36) u106 106),Z2329,Z2329⟩,⟨(R u127 Z3259 127),(R (R Z6531 u58 58) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z491,Z4840,(R Z7348 u94 94),Z491⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5517 u48 48),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),(R Z5840 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3514,(R Z6684 u118 118),Z3514,Z3514⟩⟩,⟨⟨Z696,Z5106,(R (R Z7587 u58 58) u94 94),Z696⟩,⟨Z1896,Z5589,Z1896,Z1896⟩,⟨(R Z2779 u22 22),(R Z6054 u70 70),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3716,(R (R Z6829 u94 94) u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4344 u106 106),(R (R Z6989 u70 70) u94 94),(R u1 Z36 1)⟩,⟨Z1142,(R Z5217 u84 84),(R Z7708 u94 94),Z1142⟩,⟨Z2140,(R Z5718 u106 106),Z2140,Z2140⟩,⟨(R u63 Z3136 63),(R (R Z6342 u85 85) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4728,(R Z7116 u118 118),(R u79 Z331 79)⟩,⟨Z1382,(R (R Z5303 u48 48) u84 84),(R (R Z7801 u104 104) u118 118),Z1382⟩,⟨Z2357,(R (R (R Z5784 u36 36) u48 48) u124 124),Z2357,Z2357⟩,⟨(R u127 Z3300 127),(R (R Z6563 u98 98) u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4863 u36 36),(R Z7380 u104 104),(R u79 Z555 79)⟩,⟨(R u88 Z1652 88),Z5539,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2594,Z5856,Z2594,Z2594⟩,⟨Z3559,(R (R Z6711 u58 58) u118 118),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z734 15),Z5126,(R Z7614 u104 104),(R u15 Z734 15)⟩,⟨Z1924,(R Z5614 u36 36),Z1924,Z1924⟩,⟨Z2855,(R (R Z6095 u70 70) u118 118),Z2855,Z2855⟩,⟨Z3773,(R Z6861 u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4512,(R (R Z7009 u70 70) u104 104),(R u65 Z115 65)⟩,⟨Z1236,(R (R Z5243 u48 48) u84 84),(R (R Z7726 u58 58) u94 94),Z1236⟩,⟨Z2214,(R Z5735 u106 106),Z2214,Z2214⟩,⟨(R Z3200 u58 58),(R Z6444 u118 118),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4775 u84 84),(R Z7152 u104 104),(R Z379 u24 24)⟩,⟨Z1409,(R Z5444 u36 36),(R Z7824 u104 104),Z1409⟩,⟨Z2394,(R (R Z5800 u106 106) u124 124),Z2394,Z2394⟩,⟨Z3359,Z6616,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4887 u106 106) u124 124),(R (R Z7424 u85 85) u98 98),(R u76 Z609 76)⟩,⟨Z1783,Z5556,Z1783,Z1783⟩,⟨Z2645,(R Z5911 u94 94),Z2645,Z2645⟩,⟨Z3613,(R Z6741 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z754 79),Z5145,(R Z7635 u94 94),(R u79 Z754 79)⟩,⟨Z1941,(R Z5639 u48 48),Z1941,Z1941⟩,⟨(R u49 Z2926 49),Z6136,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3831,(R Z6888 u70 70),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4592,(R Z7027 u70 70),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1287 u81 81),(R Z5263 u84 84),(R (R Z7746 u98 98) u118 118),(R Z1287 u81 81)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z5752 u124 124),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨(R u63 Z3238 63),(R Z6490 u58 58),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4817,(R (R Z7300 u85 85) u104 104),(R u65 Z447 65)⟩,⟨Z1501,(R Z5488 u106 106),(R Z7845 u58 58),Z1501⟩,⟨Z2493,(R Z5818 u106 106),Z2493,Z2493⟩,⟨Z3425,(R (R Z6648 u104 104) u118 118),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5066 u84 84) u106 106),(R Z7462 u85 85),(R u79 Z648 79)⟩,⟨Z1852,Z5572,Z1852,Z1852⟩,⟨Z2700,Z6000,Z2700,Z2700⟩,⟨Z3649,(R (R Z6786 u85 85) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5162,Z7662,(R u49 (R u1 Z830 1) 49)⟩,⟨Z2016,(R (R Z5668 u36 36) u48 48),Z2016,Z2016⟩,⟨Z3009,Z6242,Z3009,Z3009⟩,⟨Z3878,(R (R Z6930 u70 70) u118 118),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4152 u36 36),(R Z6977 u70 70),(R u1 Z18 1)⟩,⟨Z980,(R Z5187 u48 48),(R (R Z7688 u94 94) u98 98),Z980⟩,⟨Z2105,Z5706,Z2105,Z2105⟩,⟨Z3091,(R (R Z6306 u85 85) u94 94),Z3091,Z3091⟩⟩,⟨⟨(R Z268 u22 22),(R Z4671 u106 106),(R (R Z7081 u58 58) u85 85),(R Z268 u22 22)⟩,⟨Z1341,(R Z5284 u84 84),(R (R (R Z7768 u58 58) u98 98) u118 118),Z1341⟩,⟨Z2339,(R (R (R Z5772 u36 36) u106 106) u124 124),Z2339,Z2339⟩,⟨Z3264,(R Z6540 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R Z510 u106 106),Z4851,(R (R Z7352 u58 58) u94 94),(R Z510 u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5523,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),(R Z5844 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3521,Z6692,Z3521,Z3521⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5110,(R Z7594 u98 98),(R (R Z718 u70 70) u94 94)⟩,⟨Z1905,(R Z5598 u36 36),Z1905,Z1905⟩,⟨(R u63 Z2814 63),(R (R Z6063 u70 70) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3726,(R Z6835 u94 94),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4387,(R (R Z6993 u70 70) u98 98),(R u1 Z42 1)⟩,⟨(R u88 Z1162 88),(R Z5224 u84 84),(R (R Z7712 u94 94) u104 104),(R u88 Z1162 88)⟩,⟨Z2147,(R Z5723 u124 124),Z2147,Z2147⟩,⟨(R u127 Z3152 127),Z6402,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4758 u36 36),(R Z7120 u94 94),(R u79 Z341 79)⟩,⟨Z1390,(R (R (R Z5308 u48 48) u84 84) u124 124),Z7808,Z1390⟩,⟨Z2367,(R (R Z5788 u36 36) u124 124),Z2367,Z2367⟩,⟨Z3319,(R (R Z6568 u58 58) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z594 76),(R Z4867 u36 36),Z7389,(R u76 Z594 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5543 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),(R Z5860 u124 124),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3572,(R Z6719 u70 70),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z742 79),(R Z5131 u106 106),Z7619,(R u79 Z742 79)⟩,⟨Z1929,Z5619,Z1929,Z1929⟩,⟨Z2865,(R (R Z6100 u58 58) u70 70),Z2865,Z2865⟩,⟨Z3794,(R (R Z6868 u58 58) u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4527 u106 106),(R Z7013 u70 70),(R u65 Z126 65)⟩,⟨Z1260,(R (R Z5248 u36 36) u84 84),(R (R Z7730 u94 94) u118 118),Z1260⟩,⟨Z2219,(R Z5739 u48 48),Z2219,Z2219⟩,⟨Z3209,(R Z6452 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4782 u84 84) u124 124),(R (R Z7156 u104 104) u118 118),(R u1 Z408 1)⟩,⟨(R u76 Z1426 76),Z5459,(R (R Z7828 u104 104) u118 118),(R u76 Z1426 76)⟩,⟨Z2398,(R Z5805 u124 124),Z2398,Z2398⟩,⟨Z3378,(R Z6628 u58 58),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z613 76),(R Z4892 u124 124),(R (R Z7433 u58 58) u85 85),(R u76 Z613 76)⟩,⟨(R Z1789 u36 36),Z5560,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2665,(R Z5951 u58 58),Z2665,Z2665⟩,⟨Z3617,(R Z6747 u58 58),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z761 15),(R Z5149 u36 36),(R Z7640 u94 94),(R u15 Z761 15)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z5653 u36 36),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u49 Z2932 49),Z6148,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3859,(R Z6893 u70 70),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4604,(R Z7031 u70 70),(R u76 Z178 76)⟩,⟨Z1294,(R Z5267 u84 84),(R (R Z7750 u98 98) u104 104),Z1294⟩,⟨(R u76 Z2277 76),(R Z5756 u36 36),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3247 63),(R (R Z6496 u94 94) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z455,Z4821,Z7328,Z455⟩,⟨Z1507,(R Z5493 u106 106),(R Z7849 u118 118),Z1507⟩,⟨Z2503,Z5823,Z2503,Z2503⟩,⟨Z3456,Z6656,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z659 79),(R Z5072 u84 84),(R (R (R Z7472 u85 85) u104 104) u118 118),(R u79 Z659 79)⟩,⟨(R (R Z1865 u98 98) u104 104),Z5576,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u113 Z2738 113),(R Z6022 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3668,(R Z6808 u98 98),Z3668,Z3668⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5166,(R Z7669 u104 104),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R Z2025 u104 104),(R Z5673 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6250 u94 94),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,⟨Z3882,(R (R (R Z6939 u70 70) u85 85) u104 104),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4172,(R (R Z6981 u58 58) u70 70),(R u65 Z23 65)⟩,⟨(R (R Z993 u18 18) u24 24),(R Z5192 u124 124),(R (R Z7692 u94 94) u98 98),(R (R Z993 u18 18) u24 24)⟩,⟨Z2128,(R (R Z5710 u36 36) u106 106),Z2128,Z2128⟩,⟨(R Z3095 u58 58),(R Z6316 u85 85),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R Z273 u22 22),Z4684,(R Z7106 u58 58),(R Z273 u22 22)⟩,⟨Z1364,(R (R Z5292 u84 84) u106 106),Z7782,Z1364⟩,⟨Z2344,(R Z5776 u36 36),Z2344,Z2344⟩,⟨(R u63 Z3269 63),(R Z6548 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4855 u48 48),(R Z7358 u98 98),(R u15 Z531 15)⟩,⟨Z1619,Z5531,Z1619,Z1619⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R (R Z5848 u48 48) u106 106) u124 124),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3536,(R Z6699 u58 58),Z3536,Z3536⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z5114,(R Z7598 u104 104),(R (R Z722 u70 70) u94 94)⟩,⟨Z1912,Z5603,Z1912,Z1912⟩,⟨(R u127 Z2837 127),(R (R Z6075 u70 70) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3738,(R Z6840 u98 98),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4444 u106 106),(R (R Z6997 u70 70) u98 98),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5231 u48 48) u84 84),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2159 u58 58),Z5727,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u127 Z3163 127),(R Z6412 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z349,Z4765,(R (R Z7126 u94 94) u118 118),Z349⟩,⟨Z1395,(R (R Z5312 u84 84) u124 124),(R Z7814 u58 58),Z1395⟩,⟨Z2377,(R Z5792 u48 48),Z2377,Z2377⟩,⟨Z3325,Z6584,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z601 76),(R Z4872 u48 48),(R Z7394 u58 58),(R u76 Z601 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5547 u36 36) u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),(R Z5865 u48 48),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3589,(R (R Z6724 u70 70) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z746 79),Z5137,(R Z7625 u118 118),(R u79 Z746 79)⟩,⟨Z1933,Z5626,Z1933,Z1933⟩,⟨(R Z2882 u24 24),(R Z6112 u85 85),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3816,(R Z6876 u118 118),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4560 u36 36),(R (R Z7017 u70 70) u104 104),(R u65 Z130 65)⟩,⟨Z1267,(R Z5255 u84 84),(R Z7736 u98 98),Z1267⟩,⟨Z2235,Z5744,Z2235,Z2235⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6466 u104 104),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4806 u106 106),(R Z7162 u58 58),(R u1 Z421 1)⟩,⟨Z1452,(R (R Z5466 u36 36) u106 106),(R (R (R Z7832 u58 58) u104 104) u118 118),Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5809 u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,(R Z6635 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u76 Z617 76),(R Z4900 u48 48),(R (R Z7440 u85 85) u94 94),(R u76 Z617 76)⟩,⟨Z1799,(R Z5564 u124 124),Z1799,Z1799⟩,⟨Z2679,(R Z5970 u85 85),Z2679,Z2679⟩,⟨Z3632,(R Z6772 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5153 u36 36) u48 48),(R (R Z7645 u98 98) u104 104),(R u79 Z787 79)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),Z5658,(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,⟨(R u113 Z2947 113),Z6158,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3863,(R (R Z6899 u70 70) u118 118),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4620,(R (R Z7035 u58 58) u70 70),(R Z190 u84 84)⟩,⟨(R (R Z1314 u18 18) u58 58),(R (R Z5271 u36 36) u84 84),(R Z7754 u98 98),(R (R Z1314 u18 18) u58 58)⟩,⟨Z2300,(R Z5760 u36 36),Z2300,Z2300⟩,⟨(R u127 Z3251 127),(R Z6512 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4825,(R Z7333 u98 98),(R Z480 u12 12)⟩,⟨Z1516,(R (R Z5504 u48 48) u124 124),Z1516,Z1516⟩,⟨(R u49 Z2510 49),(R Z5828 u48 48),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3465,(R Z6667 u118 118),Z3465,Z3465⟩⟩,⟨⟨Z688,(R Z5095 u106 106),(R (R Z7482 u58 58) u85 85),Z688⟩,⟨(R Z1869 u104 104),Z5580,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2764,(R Z6031 u70 70),Z2764,Z2764⟩,⟨Z3686,(R Z6816 u118 118),Z3686,Z3686⟩⟩,⟨⟨Z941,Z5171,Z7673,Z941⟩,⟨Z2033,Z5679,Z2033,Z2033⟩,⟨(R u63 Z3019 63),(R Z6268 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3886,(R (R Z6961 u70 70) u98 98),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4220 u84 84),(R (R (R Z6985 u70 70) u94 94) u104 104),(R u65 Z28 65)⟩,⟨(R Z1046 u22 22),(R Z5213 u84 84),(R (R (R Z7696 u58 58) u94 94) u98 98),(R Z1046 u22 22)⟩,⟨(R Z2134 u106 106),(R Z5714 u36 36),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3125 63),(R Z6330 u85 85),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4708,Z7112,(R u15 Z309 15)⟩,⟨Z1371,(R (R Z5297 u84 84) u106 106),(R Z7793 u58 58),Z1371⟩,⟨Z2353,(R Z5780 u36 36),Z2353,Z2353⟩,⟨(R u127 Z3293 127),(R Z6556 u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4859 u36 36),(R Z7368 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1630 u24 24),(R Z5535 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2547 49),(R (R Z5852 u106 106) u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3542,(R Z6704 u118 118),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z728 15),Z5118,Z7606,(R u15 Z728 15)⟩,⟨Z1919,Z5607,Z1919,Z1919⟩,⟨(R u127 Z2847 127),(R Z6086 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3756,(R Z6844 u98 98),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4480,(R Z7001 u70 70),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5235 u84 84),(R (R Z7722 u58 58) u94 94),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2193,Z5731,Z2193,Z2193⟩,⟨Z3175,Z6432,Z3175,Z3175⟩⟩,⟨⟨(R Z374 u24 24),(R Z4771 u84 84),(R (R Z7135 u98 98) u118 118),(R Z374 u24 24)⟩,⟨Z1401,Z5431,(R Z7818 u104 104),Z1401⟩,⟨Z2384,(R Z5796 u106 106),Z2384,Z2384⟩,⟨Z3352,(R Z6599 u58 58),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z605 76),(R Z4883 u106 106),(R (R Z7412 u85 85) u94 94),(R u76 Z605 76)⟩,⟨(R Z1735 u36 36),Z5551,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2633 113),(R Z5872 u124 124),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3596,(R (R Z6730 u58 58) u70 70),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z750 79),(R Z5141 u106 106),(R Z7630 u118 118),(R u79 Z750 79)⟩,⟨Z1937,(R (R Z5634 u48 48) u106 106),Z1937,Z1937⟩,⟨(R u88 Z2892 88),Z6124,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3827,(R Z6880 u58 58),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z153,(R Z4572 u36 36),(R (R (R Z7021 u58 58) u70 70) u104 104),Z153⟩,⟨(R Z1282 u81 81),(R Z5259 u84 84),(R Z7742 u98 98),(R Z1282 u81 81)⟩,⟨Z2240,(R (R Z5748 u48 48) u124 124),Z2240,Z2240⟩,⟨(R u63 Z3233 63),Z6476,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4813,(R Z7169 u58 58),(R u65 Z437 65)⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z5471 u36 36) u124 124),(R Z7840 u118 118),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5814 u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3415,(R Z6640 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z634 15),(R Z5061 u84 84),(R (R Z7448 u85 85) u98 98),(R u15 Z634 15)⟩,⟨Z1813,(R (R Z5568 u48 48) u106 106),Z1813,Z1813⟩,⟨(R Z2696 u84 84),(R Z5986 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3639,(R Z6781 u85 85),Z3639,Z3639⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5157,(R Z7649 u98 98),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2001,Z5662,Z2001,Z2001⟩,⟨(R u113 Z2956 113),(R Z6167 u58 58),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3873,(R Z6924 u70 70),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4632,(R Z7066 u118 118),(R u1 Z213 1)⟩,⟨(R u82 Z1322 82),(R (R (R Z5275 u36 36) u84 84) u124 124),(R Z7760 u98 98),(R u82 Z1322 82)⟩,⟨Z2319,(R (R Z5764 u36 36) u48 48),Z2319,Z2319⟩,⟨(R u127 Z3255 127),(R Z6524 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z484,Z4829,(R Z7341 u118 118),Z484⟩,⟨(R Z1526 u22 22),Z5509,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2515 49),(R (R Z5833 u48 48) u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3506,(R Z6672 u58 58),Z3506,Z3506⟩⟩,⟨⟨Z692,Z5101,(R Z7567 u94 94),Z692⟩,⟨Z1885,(R Z5584 u124 124),Z1885,Z1885⟩,⟨(R Z2775 u22 22),(R (R Z6042 u70 70) u85 85),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3703,Z6824,Z3703,Z3703⟩⟩,⟨⟨Z963,(R Z5175 u106 106),(R Z7677 u58 58),Z963⟩,⟨(R (R Z2051 u36 36) u48 48),(R (R Z5689 u48 48) u106 106),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u63 Z3037 63),Z6280,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4016,(R Z6966 u70 70),Z4016,Z4016⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4135,(R Z6974 u70 70),(R u1 Z8 1)⟩,⟨(R Z969 u81 81),Z5180,(R Z7685 u118 118),(R Z969 u81 81)⟩,⟨Z2086,(R Z5694 u48 48),Z2086,Z2086⟩,⟨(R u127 Z3063 127),(R Z6298 u85 85),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z258,(R Z4664 u106 106),(R Z7077 u85 85),Z258⟩,⟨Z1330,(R (R Z5281 u48 48) u84 84),(R (R Z7765 u58 58) u98 98),Z1330⟩,⟨Z2330,(R (R Z5769 u36 36) u106 106),Z2330,Z2330⟩,⟨(R u127 Z3260 127),(R (R Z6532 u58 58) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4842 u106 106),(R Z7349 u94 94),(R u76 Z496 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5519 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),(R (R Z5841 u106 106) u124 124),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3515,(R Z6685 u58 58),Z3515,Z3515⟩⟩,⟨⟨Z697,Z5107,(R (R Z7590 u98 98) u104 104),Z697⟩,⟨Z1899,(R Z5594 u48 48),Z1899,Z1899⟩,⟨Z2806,(R Z6056 u70 70),Z2806,Z2806⟩,⟨Z3718,(R (R Z6832 u94 94) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4356 u48 48),(R (R (R Z6990 u70 70) u94 94) u118 118),(R u1 Z37 1)⟩,⟨(R Z1153 u24 24),(R (R Z5218 u48 48) u84 84),(R Z7709 u94 94),(R Z1153 u24 24)⟩,⟨Z2141,Z5719,Z2141,Z2141⟩,⟨(R u63 Z3138 63),(R (R Z6346 u58 58) u85 85),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4732 u124 124),(R Z7117 u58 58),(R u79 Z334 79)⟩,⟨Z1387,(R Z5304 u84 84),Z7803,Z1387⟩,⟨Z2358,(R (R Z5785 u36 36) u48 48),Z2358,Z2358⟩,⟨(R Z3316 u124 124),(R (R Z6564 u98 98) u118 118),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4864 u36 36) u48 48),(R (R Z7381 u104 104) u118 118),(R u79 Z556 79)⟩,⟨(R Z1655 u94 94),(R Z5540 u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2596 49),(R Z5857 u48 48),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3560,(R (R Z6712 u58 58) u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z735 15),Z5127,(R Z7615 u104 104),(R u15 Z735 15)⟩,⟨Z1925,(R (R Z5615 u36 36) u124 124),Z1925,Z1925⟩,⟨Z2859,(R (R Z6096 u70 70) u118 118),Z2859,Z2859⟩,⟨Z3774,(R Z6865 u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4516 u36 36),(R Z7010 u70 70),(R u65 Z116 65)⟩,⟨Z1256,(R Z5244 u84 84),(R Z7727 u94 94),Z1256⟩,⟨Z2215,(R (R Z5736 u106 106) u124 124),Z2215,Z2215⟩,⟨Z3201,(R Z6447 u58 58),Z3201,Z3201⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4777 u84 84) u106 106),(R Z7153 u104 104),(R u88 Z385 88)⟩,⟨Z1412,(R Z5450 u48 48),(R (R Z7825 u104 104) u118 118),Z1412⟩,⟨(R Z2395 u106 106),(R Z5801 u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3372,Z6620,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z610 76),(R Z4888 u106 106),(R (R Z7427 u85 85) u104 104),(R u76 Z610 76)⟩,⟨(R Z1786 u36 36),(R Z5557 u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2647,(R Z5915 u98 98),Z2647,Z2647⟩,⟨Z3614,Z6744,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z755 79),(R Z5146 u124 124),(R (R Z7636 u94 94) u104 104),(R u79 Z755 79)⟩,⟨Z1942,(R Z5643 u48 48),Z1942,Z1942⟩,⟨(R u49 Z2927 49),Z6140,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3832,(R Z6889 u70 70),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4593 u106 106),(R Z7028 u70 70),(R u76 Z172 76)⟩,⟨Z1288,(R (R Z5264 u48 48) u84 84),(R (R Z7747 u58 58) u98 98),Z1288⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R Z5753 u36 36),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨(R u63 Z3239 63),(R Z6492 u58 58),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4818,(R Z7304 u85 85),(R u65 Z449 65)⟩,⟨Z1503,(R Z5489 u106 106),(R Z7846 u118 118),Z1503⟩,⟨Z2496,(R (R Z5819 u48 48) u106 106),Z2496,Z2496⟩,⟨Z3451,(R (R Z6650 u58 58) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5069 u48 48) u84 84),(R (R Z7468 u85 85) u104 104),(R u79 Z656 79)⟩,⟨Z1853,(R Z5573 u48 48),Z1853,Z1853⟩,⟨(R u49 Z2706 49),Z6008,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3661,(R Z6790 u85 85),Z3661,Z3661⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5163 u124 124),(R Z7665 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2019,(R Z5669 u36 36),Z2019,Z2019⟩,⟨(R (R Z3012 u106 106) u124 124),Z6244,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,⟨Z3879,(R (R Z6931 u58 58) u70 70),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4156,(R Z6978 u70 70),(R u65 Z19 65)⟩,⟨Z990,(R (R Z5188 u48 48) u124 124),(R (R Z7689 u94 94) u98 98),Z990⟩,⟨Z2107,(R Z5707 u124 124),Z2107,Z2107⟩,⟨(R Z3092 u58 58),(R (R Z6308 u85 85) u94 94),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4672 u106 106),(R Z7097 u98 98),(R Z270 u22 22)⟩,⟨Z1343,(R (R Z5285 u84 84) u106 106),(R Z7774 u118 118),Z1343⟩,⟨Z2340,(R (R Z5773 u36 36) u106 106),Z2340,Z2340⟩,⟨(R u63 Z3265 63),(R (R Z6543 u98 98) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z512,(R Z4852 u106 106),(R Z7354 u98 98),Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5525 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),(R (R Z5845 u106 106) u124 124),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3522,(R Z6695 u118 118),Z3522,Z3522⟩⟩,⟨⟨(R Z719 u70 70),(R Z5111 u48 48),(R (R Z7595 u98 98) u118 118),(R Z719 u70 70)⟩,⟨Z1906,Z5599,Z1906,Z1906⟩,⟨(R u63 Z2815 63),(R (R Z6064 u70 70) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3733,(R Z6836 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4408 u48 48),(R (R (R Z6994 u70 70) u98 98) u104 104),(R u1 Z44 1)⟩,⟨(R Z1181 u85 85),(R (R Z5225 u36 36) u84 84),(R (R Z7713 u94 94) u104 104),(R Z1181 u85 85)⟩,⟨Z2149,Z5724,Z2149,Z2149⟩,⟨(R u127 Z3153 127),Z6404,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4759,(R (R Z7121 u94 94) u104 104),(R u79 Z343 79)⟩,⟨Z1392,(R (R Z5309 u48 48) u84 84),(R Z7810 u118 118),Z1392⟩,⟨Z2368,(R Z5789 u106 106),Z2368,Z2368⟩,⟨Z3320,(R Z6575 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z595 76),(R Z4869 u106 106),(R Z7390 u118 118),(R u76 Z595 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5544 u36 36) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z5861,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,(R (R Z6720 u70 70) u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z743 79),(R Z5134 u48 48),(R Z7621 u118 118),(R u79 Z743 79)⟩,⟨Z1930,(R Z5621 u48 48),Z1930,Z1930⟩,⟨Z2870,Z6106,Z2870,Z2870⟩,⟨Z3799,Z6871,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4537 u48 48),(R (R Z7014 u70 70) u118 118),(R u65 Z127 65)⟩,⟨Z1262,(R Z5249 u84 84),(R (R Z7731 u58 58) u94 94),Z1262⟩,⟨Z2223,Z5740,Z2223,Z2223⟩,⟨Z3215,(R Z6454 u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u1 Z414 1),(R Z4783 u84 84),(R (R Z7157 u58 58) u104 104),(R u1 Z414 1)⟩,⟨(R u76 Z1432 76),(R Z5460 u48 48),(R (R Z7829 u58 58) u104 104),(R u76 Z1432 76)⟩,⟨(R Z2399 u106 106),Z5806,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3380,(R Z6631 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z614 76),Z4893,(R (R (R Z7434 u85 85) u94 94) u98 98),(R u76 Z614 76)⟩,⟨Z1796,Z5561,Z1796,Z1796⟩,⟨(R Z2668 u36 36),(R Z5956 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3618,(R Z6764 u85 85),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5150 u36 36) u106 106),(R (R Z7641 u94 94) u118 118),(R u15 Z766 15)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z5654,(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R u113 Z2940 113),Z6150,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3860,(R (R Z6894 u70 70) u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z180,(R Z4608 u48 48),(R (R Z7032 u70 70) u118 118),Z180⟩,⟨Z1300,(R (R Z5268 u36 36) u84 84),(R (R Z7751 u98 98) u104 104),Z1300⟩,⟨(R u76 Z2286 76),(R (R Z5757 u36 36) u48 48),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 Z3248 127),(R Z6500 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z459,(R Z4822 u48 48),Z7329,Z459⟩,⟨Z1510,(R Z5495 u48 48),(R Z7850 u58 58),Z1510⟩,⟨(R Z2504 u104 104),(R Z5824 u48 48),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3458,Z6660,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z660 79),Z5089,(R (R (R Z7473 u58 58) u85 85) u104 104),(R u79 Z660 79)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5577 u48 48),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u113 Z2743 113),(R Z6024 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3680,(R Z6811 u104 104),Z3680,Z3680⟩⟩,⟨⟨Z917,Z5167,(R Z7670 u104 104),Z917⟩,⟨(R Z2027 u104 104),(R Z5676 u48 48),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3016 u106 106),(R Z6252 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3883,(R (R (R Z6944 u70 70) u85 85) u118 118),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4176 u48 48),(R (R (R Z6982 u70 70) u94 94) u98 98),(R u65 Z24 65)⟩,⟨(R Z995 u24 24),(R Z5210 u84 84),(R (R Z7693 u94 94) u98 98),(R Z995 u24 24)⟩,⟨(R Z2130 u106 106),(R Z5711 u36 36),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3096,(R (R Z6323 u85 85) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z300,Z4692,(R Z7107 u94 94),Z300⟩,⟨Z1366,(R (R (R Z5294 u48 48) u84 84) u106 106),(R Z7786 u58 58),Z1366⟩,⟨Z2345,(R (R Z5777 u36 36) u124 124),Z2345,Z2345⟩,⟨(R u63 Z3271 63),(R Z6551 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z536 u12 12),Z4856,(R (R Z7360 u98 98) u118 118),(R Z536 u12 12)⟩,⟨(R Z1627 u24 24),(R Z5532 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2541,(R (R Z5849 u48 48) u106 106),Z2541,Z2541⟩,⟨Z3538,(R Z6700 u58 58),Z3538,Z3538⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z5115,Z7601,(R (R Z723 u70 70) u94 94)⟩,⟨Z1913,(R Z5604 u48 48),Z1913,Z1913⟩,⟨(R u127 Z2840 127),(R (R Z6076 u70 70) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3739,(R (R Z6841 u98 98) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z88,(R Z4456 u48 48),(R (R Z6998 u70 70) u98 98),Z88⟩,⟨(R u88 Z1217 88),(R Z5232 u84 84),(R (R (R Z7717 u58 58) u94 94) u104 104),(R u88 Z1217 88)⟩,⟨(R Z2162 u58 58),(R Z5728 u48 48),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u127 Z3164 127),Z6416,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z353,Z4767,(R (R Z7127 u58 58) u94 94),Z353⟩,⟨Z1396,Z5422,(R Z7815 u118 118),Z1396⟩,⟨Z2378,Z5793,Z2378,Z2378⟩,⟨Z3326,Z6588,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z602 76),Z4873,(R Z7395 u118 118),(R u76 Z602 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5548 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),(R (R Z5869 u48 48) u124 124),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3591,(R Z6727 u70 70),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z747 79),(R Z5138 u36 36),(R Z7626 u58 58),(R u79 Z747 79)⟩,⟨Z1934,(R Z5628 u48 48),Z1934,Z1934⟩,⟨(R Z2883 u24 24),Z6118,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3817,(R Z6877 u58 58),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4561 u36 36) u106 106),(R (R Z7018 u70 70) u104 104),Z139⟩,⟨Z1268,(R (R Z5256 u84 84) u124 124),(R (R Z7739 u98 98) u118 118),Z1268⟩,⟨Z2236,(R Z5745 u124 124),Z2236,Z2236⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6468 u104 104),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4809 u48 48),Z7163,(R u1 Z423 1)⟩,⟨Z1470,(R Z5467 u36 36),(R Z7835 u118 118),Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5811 u48 48),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,(R Z6636 u104 104),Z3397,Z3397⟩⟩,⟨⟨Z618,(R Z5058 u84 84),(R (R Z7441 u85 85) u94 94),Z618⟩,⟨Z1800,Z5565,Z1800,Z1800⟩,⟨Z2685,Z5978,Z2685,Z2685⟩,⟨Z3633,Z6775,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z788 79),(R Z5154 u36 36),(R Z7646 u98 98),(R u79 Z788 79)⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R Z5659 u48 48),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2952 113),Z6160,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3864,(R (R Z6900 u58 58) u70 70),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z194,(R Z4621 u106 106),(R (R (R Z7036 u58 58) u70 70) u118 118),Z194⟩,⟨(R u82 Z1316 82),(R (R Z5272 u36 36) u84 84),(R (R Z7757 u98 98) u118 118),(R u82 Z1316 82)⟩,⟨Z2316,(R (R Z5761 u36 36) u106 106),Z2316,Z2316⟩,⟨(R u127 Z3252 127),(R Z6514 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4826,(R Z7336 u104 104),(R Z481 u12 12)⟩,⟨Z1519,(R Z5505 u48 48),Z1519,Z1519⟩,⟨(R u49 Z2511 49),(R Z5830 u124 124),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3498,(R Z6668 u118 118),Z3498,Z3498⟩⟩,⟨⟨Z689,(R Z5098 u48 48),(R (R Z7485 u58 58) u85 85),Z689⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5581 u48 48),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2765,(R Z6032 u70 70),Z2765,Z2765⟩,⟨Z3690,(R Z6818 u94 94),Z3690,Z3690⟩⟩,⟨⟨Z960,(R Z5172 u106 106),Z7674,Z960⟩,⟨Z2034,(R Z5680 u106 106),Z2034,Z2034⟩,⟨(R u63 Z3023 63),Z6272,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3938,(R Z6963 u70 70),Z3938,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4227 u84 84) u106 106),(R (R Z6986 u70 70) u94 94),(R u65 Z32 65)⟩,⟨(R Z1048 u22 22),(R Z5214 u84 84),(R Z7701 u94 94),(R Z1048 u22 22)⟩,⟨Z2135,(R (R Z5715 u36 36) u124 124),Z2135,Z2135⟩,⟨(R u63 Z3126 63),(R Z6336 u85 85),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4712 u48 48),Z7113,(R u15 Z315 15)⟩,⟨Z1375,(R Z5298 u84 84),(R (R Z7796 u58 58) u118 118),Z1375⟩,⟨Z2354,(R (R Z5781 u36 36) u124 124),Z2354,Z2354⟩,⟨(R u127 Z3294 127),(R Z6559 u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4860 u36 36),(R Z7369 u58 58),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1631 u24 24),Z5536,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2569 113),(R Z5853 u48 48),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3543,(R Z6706 u58 58),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z730 15),(R Z5120 u106 106),Z7607,(R u15 Z730 15)⟩,⟨Z1920,(R Z5608 u36 36),Z1920,Z1920⟩,⟨(R u127 Z2849 127),(R Z6088 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3763,(R Z6845 u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4484,(R Z7004 u70 70),(R u1 Z92 1)⟩,⟨(R u88 Z1228 88),(R Z5236 u84 84),(R Z7723 u94 94),(R u88 Z1228 88)⟩,⟨Z2210,(R Z5732 u106 106),Z2210,Z2210⟩,⟨Z3177,Z6438,Z3177,Z3177⟩⟩,⟨⟨(R Z376 u24 24),(R Z4772 u84 84),(R (R Z7136 u58 58) u98 98),(R Z376 u24 24)⟩,⟨Z1403,(R Z5433 u36 36),(R Z7820 u104 104),Z1403⟩,⟨Z2388,(R Z5797 u106 106),Z2388,Z2388⟩,⟨Z3353,(R Z6600 u58 58),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z606 76),(R Z4884 u106 106),(R (R Z7413 u85 85) u98 98),(R u76 Z606 76)⟩,⟨(R Z1736 u36 36),(R Z5552 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2634 113),Z5890,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3601,Z6735,Z3601,Z3601⟩⟩,⟨⟨(R u79 Z751 79),Z5142,(R (R Z7632 u58 58) u118 118),(R u79 Z751 79)⟩,⟨Z1938,(R Z5635 u106 106),Z1938,Z1938⟩,⟨(R u88 Z2903 88),(R Z6128 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3828,(R Z6881 u118 118),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4576 u36 36) u48 48),(R Z7022 u70 70),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1283 u81 81),(R Z5260 u84 84),(R Z7743 u98 98),(R Z1283 u81 81)⟩,⟨Z2241,(R Z5749 u48 48),Z2241,Z2241⟩,⟨(R u63 Z3234 63),Z6482,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4814,(R Z7171 u58 58),(R u65 Z440 65)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5472 u36 36),(R Z7841 u58 58),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5815,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3417,(R Z6643 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z645 79),(R Z5062 u84 84),(R (R (R Z7451 u85 85) u98 98) u118 118),(R u79 Z645 79)⟩,⟨Z1814,(R Z5569 u106 106),Z1814,Z1814⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z5988 u94 94),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3641,(R (R Z6782 u85 85) u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z793 79),(R Z5158 u106 106),(R (R Z7650 u98 98) u118 118),(R u79 Z793 79)⟩,⟨Z2002,(R Z5663 u36 36),Z2002,Z2002⟩,⟨(R u113 Z2958 113),(R Z6168 u58 58),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3874,(R (R Z6925 u70 70) u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4636 u48 48),(R Z7067 u58 58),(R u65 Z233 65)⟩,⟨(R u82 Z1323 82),(R (R Z5276 u36 36) u84 84),(R (R Z7761 u98 98) u118 118),(R u82 Z1323 82)⟩,⟨Z2326,(R Z5765 u36 36),Z2326,Z2326⟩,⟨(R u127 Z3256 127),(R (R Z6526 u94 94) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4834 u48 48),(R Z7342 u58 58),(R Z485 u12 12)⟩,⟨Z1553,Z5510,Z1553,Z1553⟩,⟨(R u49 Z2518 49),(R Z5834 u48 48),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3508,Z6679,Z3508,Z3508⟩⟩,⟨⟨Z693,Z5103,(R Z7568 u98 98),Z693⟩,⟨Z1886,Z5585,Z1886,Z1886⟩,⟨(R Z2776 u22 22),(R (R Z6044 u70 70) u85 85),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3704,Z6826,Z3704,Z3704⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R Z5176 u106 106) u124 124),Z7679,(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z5690 u106 106),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u127 Z3056 127),Z6284,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z4023 u106 106),(R (R Z6969 u70 70) u118 118),(R Z4023 u106 106),(R Z4023 u106 106)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37561 ok37561)
