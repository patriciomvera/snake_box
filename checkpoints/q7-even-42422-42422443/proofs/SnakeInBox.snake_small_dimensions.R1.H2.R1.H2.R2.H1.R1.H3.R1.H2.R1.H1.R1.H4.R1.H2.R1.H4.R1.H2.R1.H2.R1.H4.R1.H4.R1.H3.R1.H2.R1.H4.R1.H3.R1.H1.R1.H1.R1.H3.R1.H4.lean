import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s25881 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 783715955829489692) (lf 90117) (lf 90117)) (node (lf 32439284441139) (lf 8265042150715703230492) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769431) (lf 9150666036628746534988) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 909818389160312868) (lf 2039929) (lf 2039929))) (node (node (lf 9887797105876965343236) (lf 1135014320561684532) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 66524816023605) (lf 1008911876090232872) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827023) (lf 134155384815652) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 8560280133385698639910) (lf 2023663) (lf 2023663))) (node (node (lf 12349341832) (lf 1135019269370642508) (lf 12349341832) (lf 12349341832)) (node (lf 11953832472922519257092) (lf 7379562419573154644020) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500738633) (lf 134155384815704) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162411) (lf 15570108504) (lf 3162411) (lf 3162411))) (node (node (lf 1581217) (lf 9150404794865009737744) (lf 1581217) (lf 1581217)) (node (lf 8634058124478226456770) (lf 9150503897146556252218) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 202318730371182) (lf 945863679390810124) (lf 202318730371182) (lf 202318730371182)) (lf 3408225))) (node (node (node (lf 1597579) (lf 1116982328255512604) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 9150548916650155622428) (lf 1482805) (lf 1482805)) (node (lf 138003407855819) (lf 9298240000213807661152) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956283625) (lf 1098976173398310948) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7600842263877932630150) (lf 878307492936286266) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1531963) (lf 1080976068271767592) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 1004411580500721714) (lf 942183) (lf 942183)) (node (lf 8657838145) (lf 11946098738) (lf 8657838145) (lf 8657838145))) (node (node (lf 1286173) (lf 1008926176385433690) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 7600977391653600460852) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664621465800) (lf 801715506368626696) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3473719)) (node (node (lf 10773348921001831055364) (lf 819740897712603164) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1695823) (lf 8265060184905422045248) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 108856349065236) (lf 16846332147) (lf 16846332147)) (lf 3506545))) (node (node (node (lf 4765048839) (lf 123158389325864) (lf 4765048839) (lf 4765048839)) (node (lf 64324987297813) (lf 1080959575597105192) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332555702301) (lf 778252) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980599003) (lf 14764703780) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161207443) (lf 927847087293972544) (lf 14161207443) (lf 14161207443)) (node (lf 8389140533) (lf 1135030259721961512) (lf 8389140533) (lf 8389140533)) (node (lf 1990819) (lf 1004411581708681284) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 134152767569976) (lf 3293443) (lf 3293443))) (node (node (lf 778273) (lf 6715317483540607893520) (lf 778273) (lf 778273)) (node (lf 48933166964745) (lf 9298276004821570879540) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925325) (lf 1044909887320686600) (lf 1925325) (lf 1925325)) (lf 3195205)) (node (node (lf 22542605918217) (lf 7084360458003596869660) (lf 22542605918217) (lf 22542605918217)) (node (lf 12470512453668770955282) (lf 9298276011418640646208) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250566708) (lf 11945787412) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3391869))) (node (node (node (lf 9731907717) (lf 819754099167117364) (lf 9731907717) (lf 9731907717)) (node (lf 101717107859607) (lf 1008906378532012072) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218701) (lf 127556167467028) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153060609606975708) (lf 801731999043043366) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237139) (lf 963880284506996808) (lf 1237139) (lf 1237139)) (node (lf 11806492703664705568800) (lf 7527172397661583638574) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 14093639762) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 1044942872669519940) (lf 3326229) (lf 3326229))) (node (node (lf 1564823) (lf 963849490866176016) (lf 1564823) (lf 1564823)) (node (lf 1044945627757707400) (lf 9150593966940080570422) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449960495) (lf 91262283989004) (lf 7449960495) (lf 7449960495)) (lf 3539279)) (node (node (lf 1433647) (lf 8264979100320919928860) (lf 1433647) (lf 1433647)) (node (lf 16376365252) (lf 8855446071655795523656) (lf 16376365252) (lf 16376365252)) (node (lf 2023543) (lf 13556596756) (lf 2023543) (lf 2023543)) (lf 878301992559493136)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837759151358033948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92487031319405306755432466) (lf 7600977378459460927516) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1794139) (lf 8265123247394833252438) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 1044926379994693668) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154255887) (lf 900827140072210486) (lf 3154255887) (lf 3154255887)) (node (lf 94300641436780481776877608) (lf 918844280247222312) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 106390194929471084095537184) (lf 1004410480183771174) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958079) (lf 720938) (lf 1958079) (lf 1958079))) (node (node (lf 6107127819) (lf 1080977171206242382) (lf 6107127819) (lf 6107127819)) (node (lf 13758963909) (lf 8043645206227906461748) (lf 13758963909) (lf 13758963909)) (node (lf 66527500509225) (lf 882780298318807048) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326251) (lf 134155988795496) (lf 3326251) (lf 3326251))) (node (node (lf 15101075617) (lf 7379562399781945344016) (lf 15101075617) (lf 15101075617)) (node (lf 8634058124478159274122) (lf 9298276008120105762874) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974511) (lf 13556596748) (lf 1974511) (lf 1974511)) (lf 3514795))) (node (node (node (lf 1409359877) (lf 95668450738216) (lf 1409359877) (lf 1409359877)) (node (lf 7852171315) (lf 9298140883638609985564) (lf 7852171315) (lf 7852171315)) (node (lf 8191345281055680184474) (lf 1004410478170505224) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315284712) (lf 990893079265738788) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1224996691971784716) (lf 927843788759089210) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 138001260109979) (lf 1117005965339246632) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 1004418177570586674) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 945853784188928050) (lf 17249050817) (lf 17249050817))) (node (node (lf 51129237020685) (lf 1080987066810892384) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007083520135) (lf 9298077846437966217268) (lf 127007083520135) (lf 127007083520135)) (node (lf 8255266859) (lf 7305793433487435923464) (lf 8255266859) (lf 8255266859)) (lf 3277113)) (node (node (lf 30239724216359) (lf 918820090991149084) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532717255) (lf 8855365002464456196160) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 120952453365780) (lf 16577880243) (lf 16577880243)) (lf 3309941))) (node (node (node (lf 13355786375) (lf 810743601377476654) (lf 13355786375) (lf 13355786375)) (node (lf 134152768102578) (lf 864790088797028392) (lf 134152768102578) (lf 134152768102578)) (node (lf 15101305051) (lf 134153237331980) (lf 15101305051) (lf 15101305051)) (node (lf 16846250203) (lf 1044950569250865188) (lf 16846250203) (lf 16846250203))) (node (node (lf 945853788618670227) (lf 981890282822516800) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1423205656265392156) (lf 7084360467899201519662) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 7852597349) (lf 14966882372) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 891820484265033796) (lf 3244301) (lf 3244301))) (node (node (lf 516119) (lf 7526974222785304559632) (lf 516119) (lf 516119)) (node (lf 57729259970569) (lf 7527136373262611120182) (lf 57729259970569) (lf 57729259970569)) (node (lf 2072817) (lf 101158828015628) (lf 2072817) (lf 2072817)) (lf 3162439)) (node (node (lf 57727112241161) (lf 7896017197248293535772) (lf 57727112241161) (lf 57727112241161)) (node (lf 16309248211) (lf 9150503904843137646664) (lf 16309248211) (lf 16309248211)) (node (lf 139104664576181) (lf 891813885987192852) (lf 139104664576181) (lf 139104664576181)) (lf 3359103))) (node (node (node (lf 1138699) (lf 878307492533633076) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925158) (lf 864793387331960872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832738461) (lf 122607492284452) (lf 14832738461) (lf 14832738461)) (node (lf 1007727) (lf 101166210285606) (lf 1007727) (lf 1007727))) (node (node (lf 12282159251) (lf 1080973869248479267) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 7084369478396991160372) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 1826904) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 120959567364166) (lf 3490079) (lf 3490079))) (node (node (lf 1318945) (lf 1134986279256391696) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 7896071256936496496698) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194319) (lf 11140382732) (lf 16175194319) (lf 16175194319)) (lf 3424599)) (node (node (lf 11745419407) (lf 7379562406379015110684) (lf 11745419407) (lf 11745419407)) (node (lf 48934106587159) (lf 9298239987019668127816) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986798647) (lf 720916) (lf 7986798647) (lf 7986798647)) (lf 918823943845543952)))) (node (node (node (node (lf 1335429) (lf 918823944650850332) (lf 1335429) (lf 1335429)) (node (lf 133603213615283) (lf 8855355975473992138780) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825608357357895706) (lf 9150666042126304673878) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950943288) (lf 127550328487972) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731956871) (lf 963877534855512118) (lf 9731956871) (lf 9731956871)) (node (lf 136901614297269) (lf 1008916274136809512) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709958095008) (lf 1004418176765280294) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658067569) (lf 8117396152626348228658) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550643867) (lf 981902379597906006) (lf 12550643867) (lf 12550643867)) (node (lf 8412634141899923931268) (lf 9298023803242437673012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835915977) (lf 74772696432648) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506479) (lf 1099005860212703320) (lf 3506479) (lf 3506479))) (node (node (lf 352291) (lf 9298023783451228373008) (lf 352291) (lf 352291)) (node (lf 51132458688525) (lf 8043681241621995257920) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 14764703756) (lf 1990771) (lf 1990771)) (lf 3342691))) (node (node (node (lf 2483134469) (lf 102265520603176) (lf 2483134469) (lf 2483134469)) (node (lf 3825639461) (lf 9150666010240467468316) (lf 3825639461) (lf 3825639461)) (node (lf 1810525) (lf 14966390792) (lf 1810525) (lf 1810525)) (node (lf 1153058410315186360) (lf 107758045659172) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10805715081) (lf 1080966176089964602) (lf 10805715081) (lf 10805715081)) (node (lf 137451705688218) (lf 1117010363385823272) (lf 137451705688218) (lf 137451705688218)) (node (lf 1925351) (lf 1098983324385181746) (lf 1925351) (lf 1925351)) (node (lf 17248952545) (lf 9003056040948131495986) (lf 17248952545) (lf 17248952545))) (node (node (lf 120957017759898) (lf 1135030262339436640) (lf 120957017759898) (lf 120957017759898)) (node (lf 8486430125394151096454) (lf 9298122882434240004148) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925323) (lf 891787498916200456) (lf 1925323) (lf 1925323)) (lf 3375425)) (node (node (lf 127005875364007) (lf 1008892084880736284) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998050958) (lf 8855419045659984740416) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 11140382740) (lf 2007157) (lf 2007157)) (lf 3424633))) (node (node (node (lf 13355901063) (lf 864786796906020910) (lf 13355901063) (lf 13355901063)) (node (lf 31339772796967) (lf 981883680853491752) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353243) (lf 122607492284436) (lf 16980353243) (lf 16980353243)) (node (lf 2072701) (lf 1099005860212703268) (lf 2072701) (lf 2072701))) (node (node (lf 1243022085866012676) (lf 1080969474624847936) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 516143) (lf 8264952088618760306734) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 1099000917779185732) (lf 7852564517) (lf 7852564517)) (node (lf 3440913) (lf 9002920942854914785348) (lf 3440913) (lf 3440913))) (node (node (lf 1319055) (lf 8855139796094808195088) (lf 1319055) (lf 1319055)) (node (lf 12101532535098123517960) (lf 8855301946572114755638) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1876173) (lf 115454224007180) (lf 1876173) (lf 1876173)) (lf 3162443)) (node (node (lf 57728185999369) (lf 9150395794262824747036) (lf 57728185999369) (lf 57728185999369)) (node (lf 16443482323) (lf 8043744296414825070664) (lf 16443482323) (lf 16443482323)) (node (lf 139104933028021) (lf 990893079265738772) (lf 139104933028021) (lf 139104933028021)) (lf 3539327))) (node (node (node (lf 13624270987) (lf 927840490224205876) (lf 13624270987) (lf 13624270987)) (node (lf 1515577) (lf 1080966172666970152) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 122608834625572) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 8560172046994641551398) (lf 2105591) (lf 2105591))) (node (node (lf 14429905047) (lf 1135017070347386952) (lf 14429905047) (lf 14429905047)) (node (lf 680003) (lf 9150404814656219037748) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 15570108511) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 120959835799626) (lf 3227941) (lf 3227941))) (node (node (lf 4362346513) (lf 7379508356586416799760) (lf 4362346513) (lf 4362346513)) (node (lf 50033081278475) (lf 9150449853951027707962) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911055) (lf 11945787404) (lf 16040911055) (lf 16040911055)) (lf 3473755)) (node (node (lf 1433745) (lf 8265006121918684200988) (lf 1433745) (lf 1433745)) (node (lf 103367511432038939215052822) (lf 8265105227498765598796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130775) (lf 115454627168276) (lf 16712130775) (lf 16712130775)) (lf 981891930814890000)))) (node (node (node (node (lf 1335431) (lf 1008895937198424092) (lf 1335431) (lf 1335431)) (node (lf 8929061901273753084066) (lf 8265069172313467502620) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510733439131) (lf 9150666044325327929434) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955257345633878072) (lf 11945787428) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 13892706443) (lf 1080963977066709046) (lf 13892706443) (lf 13892706443)) (node (lf 12953526453) (lf 927853678659469352) (lf 12953526453) (lf 12953526453)) (node (lf 843877) (lf 127556167467050) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 882803389405626418) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627467) (lf 1117010366271782998) (lf 12550627467) (lf 12550627467)) (node (lf 47833655336967) (lf 8265042163909842763828) (lf 47833655336967) (lf 47833655336967)) (node (lf 9150666052579048063176) (lf 91268592222216) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3277107)) (node (node (lf 29139809902597) (lf 8265060158517142978576) (lf 29139809902597) (lf 29139809902597)) (node (lf 13758980293) (lf 9298059838636526469184) (lf 13758980293) (lf 13758980293)) (node (lf 7986896979) (lf 1044956066809085964) (lf 7986896979) (lf 7986896979)) (lf 3408241))) (node (node (node (lf 4630814725) (lf 112161125400616) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864341) (lf 864786790262095912) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718605901) (lf 122607492284428) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389615675) (lf 111056580591652) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570207763) (lf 900827140743299136) (lf 5570207763) (lf 5570207763)) (node (lf 3959857181) (lf 1117012562409111592) (lf 3959857181) (lf 3959857181)) (node (lf 1990891) (lf 12819300408) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 115461069619256) (lf 3162371) (lf 3162371))) (node (node (lf 14765260957) (lf 1135039060579942512) (lf 14765260957) (lf 14765260957)) (node (lf 48933166964805) (lf 9150593965840568942644) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175161549) (lf 120955406614536) (lf 16175161549) (lf 16175161549)) (lf 3506497)) (node (node (lf 1035923583015338118) (lf 6641611578635998052380) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 63228026216531) (lf 9150593972437638709312) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434676557187077582389300) (lf 344084) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3539321))) (node (node (node (lf 40134926016521) (lf 1080959579020197934) (lf 40134926016521) (lf 40134926016521)) (node (lf 93696104730989123407855638) (lf 1135006070465789992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766813) (lf 1564692) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599005) (lf 11140415526) (lf 16980599005) (lf 16980599005))) (node (node (lf 3691175955) (lf 1135012670153392192) (lf 3691175955) (lf 3691175955)) (node (lf 1564847) (lf 7379562416274619760686) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 122608834773062) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 127556503011396) (lf 3178773) (lf 3178773))) (node (node (lf 1269903) (lf 864770297587630096) (lf 1269903) (lf 1269903)) (node (lf 128106595131529) (lf 9298059833138968330294) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211051) (lf 108856349065228) (lf 7584211051) (lf 7584211051)) (lf 3408207)) (node (node (lf 58827831894059) (lf 9150404801462079504412) (lf 58827831894059) (lf 58827831894059)) (node (lf 14765670596) (lf 8265123239698251857992) (lf 14765670596) (lf 14765670596)) (node (lf 16980549861) (lf 945863679390810132) (lf 16980549861) (lf 16980549861)) (lf 89619861667856))) (node (node (node (lf 42332338626571) (lf 1008905283517022260) (lf 42332338626571) (lf 42332338626571)) (node (lf 35737953558569) (lf 918839882200645672) (lf 35737953558569) (lf 35737953558569)) (node (lf 778319) (lf 122609640030244) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 11140792358) (lf 2056439) (lf 2056439))) (node (node (lf 10738647176) (lf 1080976071694614604) (lf 10738647176) (lf 10738647176)) (node (lf 1728707) (lf 8264979113515059462196) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 16376389748) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 14093582418) (lf 3162407) (lf 3162407))) (node (node (lf 10805813393) (lf 8855247882485865283600) (lf 10805813393) (lf 10805813393)) (node (lf 129206509478091) (lf 9150485882748046737466) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974385) (lf 1044936275599491084) (lf 1974385) (lf 1974385)) (lf 3244381)) (node (node (lf 1974465) (lf 7527172387765978988572) (lf 1974465) (lf 1974465)) (node (lf 1108007568553951382) (lf 9298140910026889052236) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781975) (lf 1099005860212703252) (lf 16577781975) (lf 16577781975)) (lf 1116999919636250640))))) (node (node (node (node (node (lf 155653) (lf 810737553593761820) (lf 155653) (lf 155653)) (node (lf 92484965266054652776169490) (lf 8855337961075482624028) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 66526426882121) (lf 9298239989218691383372) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440393785) (lf 11140382756) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9887797112474035109892) (lf 837769597188259894) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 66524279119913) (lf 1080969471201902632) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843297) (lf 801731999512805414) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 12348489770) (lf 2023647) (lf 2023647))) (node (node (lf 1269787) (lf 981897979403911246) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 7527136372163099492404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 74768132964360) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244331) (lf 16375513176) (lf 3244331) (lf 3244331))) (node (node (lf 1843361) (lf 7084387473004291375120) (lf 1843361) (lf 1843361)) (node (lf 8043708269824413548682) (lf 9298077849736501100602) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657395039200723048) (lf 107758045659148) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3440993))) (node (node (node (lf 1597587) (lf 1116999920441557020) (lf 1597587) (lf 1597587)) (node (lf 3825639475) (lf 8265123215508996046876) (lf 3825639475) (lf 3825639475)) (node (lf 138003407855771) (lf 9298276029010826690656) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956283577) (lf 882806686598234148) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1187857) (lf 900827140340645946) (lf 1187857) (lf 1187857)) (node (lf 3959840811) (lf 1117004865827602472) (lf 3959840811) (lf 3959840811)) (node (lf 942187) (lf 12819251250) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 120958225186866) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237069845) (lf 1080983768276009050) (lf 51129237069845) (lf 51129237069845)) (node (lf 118211393167559) (lf 8265060178308352278580) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621449416) (lf 101164197019656) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3506487)) (node (node (lf 88255274414891845003001860) (lf 837755296490520604) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12322920488879339946054) (lf 8855355995265201438784) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16443662547) (lf 294932) (lf 16443662547) (lf 16443662547)) (lf 3539313))) (node (node (node (lf 9597689991) (lf 131952334995496) (lf 9597689991) (lf 9597689991)) (node (lf 134702591025331) (lf 1116988373152940072) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725987057693) (lf 1826828) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 15570108452) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 927848738507571264) (lf 12013756563) (lf 12013756563)) (node (lf 8389140509) (lf 1117024657037197352) (lf 8389140509) (lf 8389140509)) (node (lf 1597603) (lf 13153894463) (lf 1597603) (lf 1597603)) (node (lf 3482023) (lf 1044936275599753272) (lf 3482023) (lf 3482023))) (node (node (lf 221207) (lf 6862891436130552741904) (lf 221207) (lf 221207)) (node (lf 57729259986953) (lf 7527109351664846848054) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980517093) (lf 8560280116893024223240) (lf 16980517093) (lf 16980517093)) (lf 3260741)) (node (node (lf 57727112241189) (lf 7379508363183486566428) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698602707) (lf 7896125307828606435400) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028083) (lf 945853783786012692) (lf 139104933028083) (lf 139104933028083)) (lf 3416479))) (node (node (node (lf 13490004101) (lf 837768497676632116) (lf 13490004101) (lf 13490004101)) (node (lf 135802102669479) (lf 1080963973643681832) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890863261) (lf 134153237331988) (lf 123709890863261) (lf 123709890863261)) (node (lf 1056891) (lf 8560090982201348735014) (lf 1056891) (lf 1056891))) (node (node (lf 1237127) (lf 981894683016511560) (lf 1237127) (lf 1237127)) (node (lf 12953526433) (lf 8855337970971087274030) (lf 12953526433) (lf 12953526433)) (node (lf 7449944167) (lf 14966997074) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 9003056050843736145988) (lf 3359007) (lf 3359007))) (node (node (lf 1826967) (lf 1008885487810969616) (lf 1826967) (lf 1826967)) (node (lf 127556839325832) (lf 7379562422871689527354) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449731119) (lf 801731996492808204) (lf 7449731119) (lf 7449731119)) (lf 3162451)) (node (node (lf 11142328850567594852390) (lf 8855274910680699322396) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1761367) (lf 9150593976835685220424) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 111056580591636) (lf 8121147479) (lf 8121147479)) (lf 837759150552727568)))) (node (node (node (node (lf 1106053) (lf 864780749122306076) (lf 1106053) (lf 1106053)) (node (lf 102816619602099) (lf 7896125283639350624284) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133398278219) (lf 9150566962934502342742) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528305946681) (lf 97859890659364) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5301739535) (lf 918834390481076278) (lf 5301739535) (lf 5301739535)) (node (lf 11511308765289750364200) (lf 927851479636181032) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12987084341976450695200) (lf 1004411579695415334) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1827007) (lf 14764703786) (lf 1827007) (lf 1827007))) (node (node (lf 6107389979) (lf 1117005968225271886) (lf 6107389979) (lf 6107389979)) (node (lf 13490495621) (lf 8265006135112823734324) (lf 13490495621) (lf 13490495621)) (node (lf 108807751488355205487820840) (lf 9126903816) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359023) (lf 990907372917162066) (lf 3359023) (lf 3359023))) (node (node (lf 1335331) (lf 7527136352371890192400) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 7527172407557188288576) (lf 1679437) (lf 1679437)) (node (lf 16175194345) (lf 111056580591628) (lf 16175194345) (lf 16175194345)) (lf 3539297))) (node (node (node (lf 2483101701) (lf 98959536488483) (lf 2483101701) (lf 2483101701)) (node (lf 29140480991253) (lf 8855446047466539712540) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675162) (lf 1004411577682149384) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812360888) (lf 1044936275599491108) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1224996691971784712) (lf 963877535123947578) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 104466155454618) (lf 1135020364117164072) (lf 104466155454618) (lf 104466155454618)) (node (lf 1990885) (lf 122607492595762) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 990889780731117618) (lf 17249018097) (lf 17249018097))) (node (node (lf 6241361941) (lf 1080987068958376032) (lf 6241361941) (lf 6241361941)) (node (lf 127008023109831) (lf 9150512901047276126260) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 107761266884616) (lf 7181262891) (lf 7181262891)) (lf 3277117)) (node (node (lf 88859811084653856798556166) (lf 927827290380107804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813078204559) (lf 9150512907644345892928) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 127550328438804) (lf 16846315731) (lf 16846315731)) (lf 3342709))) (node (node (node (lf 11208351879) (lf 878300895061114926) (lf 11208351879) (lf 11208351879)) (node (lf 16376045746) (lf 900818886352863272) (lf 16376045746) (lf 16376045746)) (node (lf 123709890977997) (lf 14965571604) (lf 123709890977997) (lf 123709890977997)) (node (lf 16846250171) (lf 120952453791780) (lf 16846250171) (lf 16846250171))) (node (node (lf 29139004465171) (lf 981891934036115520) (lf 29139004465171) (lf 29139004465171)) (node (lf 532543) (lf 7379508373079091216430) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 122608700555332) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 111063828348996) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614215221262) (lf 7600761199080276983824) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57730333745161) (lf 7600923349557583544374) (lf 57730333745161) (lf 57730333745161)) (node (lf 1974477) (lf 107756703088652) (lf 1974477) (lf 1974477)) (lf 3342663)) (node (node (lf 31338833158153) (lf 8043591149838238384156) (lf 31338833158153) (lf 31338833158153)) (node (lf 14698569875) (lf 9298077857433082495048) (lf 14698569875) (lf 14698569875)) (node (lf 16443662517) (lf 12348489748) (lf 16443662517) (lf 16443662517)) (lf 3383707))) (node (node (node (lf 2885787659) (lf 900827139937992756) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651925142) (lf 900822184887795752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353181) (lf 105015708942372) (lf 16980353181) (lf 16980353181)) (node (lf 974959) (lf 8117396146029278461990) (lf 974959) (lf 974959))) (node (node (lf 14429642899) (lf 1080973869248479299) (lf 14429642899) (lf 14429642899)) (node (lf 565315) (lf 7379517383576880857140) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 14764728412) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 127556637229126) (lf 3522847) (lf 3522847))) (node (node (lf 2214830097) (lf 6641611572038928285712) (lf 2214830097) (lf 2214830097)) (node (lf 58829979623499) (lf 8043645209526441345082) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194287) (lf 990883183660941324) (lf 16175194287) (lf 16175194287)) (lf 3211609)) (node (node (lf 16040452263) (lf 7527136358968959959068) (lf 16040452263) (lf 16040452263)) (node (lf 65426915254295) (lf 9298276015816687157320) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986667575) (lf 14764703764) (lf 7986667575) (lf 7986667575)) (lf 927831143100301328)))) (node (node (node (node (lf 1597573) (lf 918841536836894748) (lf 1597573) (lf 1597573)) (node (lf 102816619585683) (lf 9150503880653881835548) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825607806998102042) (lf 9298276023513268551766) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 113643749955258445950812216) (lf 828760191729549348) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11745239183) (lf 981884785264377910) (lf 11745239183) (lf 11745239183)) (node (lf 12953526455) (lf 1080973869248479272) (lf 12953526455) (lf 12953526455)) (node (lf 1153045214564941984) (lf 122606687289382) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067553) (lf 8560118010396182773810) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698127515) (lf 1008923975214694486) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 7527172400960118521908) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 9127100424) (lf 136905372803301) (lf 136905372803301)) (lf 3522863)) (node (node (lf 417827) (lf 7527172381168909221904) (lf 417827) (lf 417827)) (node (lf 51132458639373) (lf 8265042170506912530496) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986913395) (lf 15570108428) (lf 7986913395) (lf 7986913395)) (lf 3211625))) (node (node (node (lf 4630618117) (lf 105564055535656) (lf 4630618117) (lf 4630618117)) (node (lf 7852204085) (lf 9298239962830412316700) (lf 7852204085) (lf 7852204085)) (node (lf 53332555817037) (lf 12817956876) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153058410180968632) (lf 1044942872669356068) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 87970662170760) (lf 1116994973108994106) (lf 87970662170760) (lf 87970662170760)) (node (lf 4362559541) (lf 1135024762163740712) (lf 4362559541) (lf 4362559541)) (node (lf 1990887) (lf 1099000916571226162) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 107764488110136) (lf 17248952513) (lf 17248952513))) (node (node (lf 120957017759898) (lf 1135030264486920288) (lf 120957017759898) (lf 120957017759898)) (node (lf 8486466154191170060422) (lf 8265123228703135580212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 111059801817096) (lf 16040943819) (lf 16040943819)) (lf 3408193)) (node (node (lf 127005338427527) (lf 1080949679992406044) (lf 127005338427527) (lf 127005338427527)) (node (lf 1071978770998018190) (lf 9150566950839874437184) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867123) (lf 91265370996756) (lf 68727597867123) (lf 68727597867123)) (lf 3449251))) (node (node (node (lf 13356032135) (lf 878307492130979886) (lf 13356032135) (lf 13356032135)) (node (lf 65424767508519) (lf 1008905279020367912) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832853149) (lf 107764957872148) (lf 14832853149) (lf 14832853149)) (node (lf 8389566557) (lf 801731996492840998) (lf 8389566557) (lf 8389566557))) (node (node (lf 10182836931262867980292) (lf 1080971125838446656) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1581247) (lf 9150395804158429397038) (lf 1581247) (lf 1581247)) (node (lf 6778560549) (lf 1004413780866187334) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 115461874925636) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 9297861653864642740240) (lf 1564833) (lf 1564833)) (node (lf 128106595147973) (lf 9150449851752004452406) (lf 128106595147973) (lf 128106595147973)) (node (lf 2072781) (lf 91262015537164) (lf 2072781) (lf 2072781)) (lf 3391821)) (node (node (lf 10920940896786378440712) (lf 9297969746852769595420) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16443400389) (lf 8265105225299742343240) (lf 16443400389) (lf 16443400389)) (node (lf 16712114405) (lf 1044936275599491092) (lf 16712114405) (lf 16712114405)) (lf 109964249595939))) (node (node (node (lf 13624369291) (lf 927848737702264884) (lf 13624369291) (lf 13624369291)) (node (lf 35737953558581) (lf 1116994970222805032) (lf 35737953558581) (lf 35737953558581)) (node (lf 794719) (lf 1564708) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 108862791794726) (lf 2105583) (lf 2105583))) (node (node (lf 12416376969) (lf 963882483530252364) (lf 12416376969) (lf 12416376969)) (node (lf 1614019) (lf 7084387492795500675124) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 15571083368) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 127556905664586) (lf 3260709) (lf 3260709))) (node (node (lf 6509830161) (lf 7527082309176361648144) (lf 6509830161) (lf 6509830161)) (node (lf 99739700883462732043010058) (lf 9298023806540972556346) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 12348489740) (lf 16040911023) (lf 16040911023)) (lf 3490139)) (node (node (lf 1974447) (lf 8855301932278463594524) (lf 1974447) (lf 1974447)) (node (lf 135804116164807) (lf 9150548943038434689100) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 120952453791764) (lf 16712130743) (lf 16712130743)) (lf 1008895936393117712)))) (node (node (node (node (lf 1597575) (lf 1008913529384468508) (lf 1597575) (lf 1597575)) (node (lf 8929043885775664726162) (lf 8855364982673246896156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003542139083) (lf 9298239996915272777818) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554793) (lf 945853783786012708) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745222791) (lf 1116999922186387510) (lf 11745222791) (lf 11745222791)) (node (lf 16711622837) (lf 963882476215304232) (lf 16711622837) (lf 16711622837)) (node (lf 876645) (lf 860288695843356722) (lf 876645) (lf 876645)) (node (lf 8658034753) (lf 8560172053591711318066) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111115) (lf 1117010368419266646) (lf 14698111115) (lf 14698111115)) (node (lf 56630687948871) (lf 8855337974269622157364) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664621465828) (lf 747672310840082440) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309875)) (node (node (lf 55528894308389) (lf 9298122862643030704144) (lf 55528894308389) (lf 55528894308389)) (node (lf 14832738507) (lf 7600977398250670227520) (lf 14832738507) (lf 14832738507)) (node (lf 8255332435) (lf 91262015537172) (lf 8255332435) (lf 8255332435)) (lf 3441009))) (node (node (node (lf 13221568645) (lf 113260637044776) (lf 13221568645) (lf 13221568645)) (node (lf 3557072917) (lf 900815587817930792) (lf 3557072917) (lf 3557072917)) (node (lf 51133398229021) (lf 107764957872140) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255135803) (lf 1044946171204288548) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570224147) (lf 918839882200645667) (lf 5570224147) (lf 5570224147)) (node (lf 8389091381) (lf 1135026961187029032) (lf 8389091381) (lf 8389091381)) (node (lf 1925315) (lf 14966784056) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 12348751928) (lf 3187075) (lf 3187075))) (node (node (lf 270363) (lf 1135043458626453624) (lf 270363) (lf 270363)) (node (lf 57729259987013) (lf 9298167918430513791028) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974507) (lf 127552476479496) (lf 1974507) (lf 1974507)) (lf 3522881)) (node (node (lf 1035927981061849222) (lf 7527055294175667142684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033618214931) (lf 9298167925027583557696) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250681396) (lf 127550328487956) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3187075))) (node (node (node (lf 9740205152082650513412) (lf 1116988376039227438) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93696104730989123407757334) (lf 864791188308672552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305037) (lf 778260) (lf 15101305037) (lf 15101305037)) (node (lf 17249050869) (lf 990883183660974118) (lf 17249050869) (lf 17249050869))) (node (node (lf 3691175943) (lf 1135014321366990912) (lf 3691175943) (lf 3691175943)) (node (lf 1581121) (lf 7527136368864564609070) (lf 1581121) (lf 1581121)) (node (lf 2007269) (lf 1099000917913403462) (lf 2007269) (lf 2007269)) (node (lf 3195157) (lf 134153572876356) (lf 3195157) (lf 3195157))) (node (node (lf 1564827) (lf 900799095143464976) (lf 1564827) (lf 1564827)) (node (lf 127556839325892) (lf 8265060179407863906358) (lf 127556839325892) (lf 127556839325892)) (node (lf 7584211047) (lf 294924) (lf 7584211047) (lf 7584211047)) (lf 3440975)) (node (node (lf 10994520702000933650442) (lf 7084387479601361141788) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16376365266) (lf 8855419050058031251528) (lf 16376365266) (lf 16376365266)) (node (lf 16980549813) (lf 107758045659156) (lf 16980549813) (lf 16980549813)) (lf 810737552788455440))) (node (node (node (lf 15944059559941) (lf 1008913530995081268) (lf 15944059559941) (lf 15944059559941)) (node (lf 66524816023607) (lf 927847081589604392) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 14965997604) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 120957419880486) (lf 2056431) (lf 2056431))) (node (node (lf 12349341846) (lf 1080976073842098252) (lf 12349341846) (lf 12349341846)) (node (lf 1613893) (lf 8855274923874838855732) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1044950575089516626) (lf 15503777959) (lf 15503777959)) (node (lf 3375401) (lf 120960372670546) (lf 3375401) (lf 3375401))) (node (node (lf 12953329821) (lf 9150395787665754980368) (lf 12953329821) (lf 12953329821)) (node (lf 120410282221707) (lf 9298059835337991585850) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657395039200723048) (lf 1098979471933243404) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3277149)) (node (node (lf 1974417) (lf 7600959364060951412764) (lf 1974417) (lf 1974417)) (node (lf 1108007568553853078) (lf 8855446073854818779212) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781943) (lf 91262283989028) (lf 16577781943) (lf 16577781943)) (lf 1134996725959720976))))) (node (node (node (node (node (lf 155655) (lf 878300893853155356) (lf 155655) (lf 155655)) (node (lf 92487031319406406334308386) (lf 9150485866255372320796) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 66526963769417) (lf 9150548944137946316878) (lf 66526963769417) (lf 66526963769417)) (node (lf 70926621122617) (lf 91265370996772) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1171471) (lf 864791194952532022) (lf 1171471) (lf 1171471)) (node (lf 66524816023593) (lf 1116998268757737512) (lf 66524816023593) (lf 66524816023593)) (node (lf 12987084341976450695256) (lf 1004400584578973734) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2023615) (lf 13153894442) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 1008919577168183374) (lf 3959660571) (lf 3959660571)) (node (lf 11953940559313576148996) (lf 7600923348458071916596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642281) (lf 74769206706184) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260715) (lf 127558113624156) (lf 3260715) (lf 3260715))) (node (node (lf 12953329809) (lf 7527109330774125920272) (lf 12953329809) (lf 12953329809)) (node (lf 8634004080183119200394) (lf 9298167921729048674362) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 202318730371176) (lf 1044942872669356044) (lf 202318730371176) (lf 202318730371176)) (lf 3473761))) (node (node (node (lf 7158066364012550996100) (lf 1134996726765027356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3557187621) (lf 8855419025868775440412) (lf 3557187621) (lf 3557187621)) (node (lf 138003407790235) (lf 9298276037806919712880) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905641238713) (lf 12348489764) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10035172900632860393480) (lf 918836589504331834) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 3959775259) (lf 1135019264605519912) (lf 3959775259) (lf 3959775259)) (node (lf 106994141370981130044981282) (lf 14966734898) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 127555295051826) (lf 17249050865) (lf 17249050865))) (node (node (lf 51129505521685) (lf 1117012567442522202) (lf 51129505521685) (lf 51129505521685)) (node (lf 127007486189767) (lf 8855355988668131672116) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925227) (lf 828737104132898824) (lf 1925227) (lf 1925227)) (lf 3522871)) (node (node (lf 10773348927598900822020) (lf 864776894657396764) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12322920488879339945998) (lf 9150503900445091135552) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662515) (lf 115454224138260) (lf 16443662515) (lf 16443662515)) (lf 3178869))) (node (node (node (lf 10134560903) (lf 136350381572136) (lf 10134560903) (lf 10134560903)) (node (lf 12349513906) (lf 819754091852234792) (lf 12349513906) (lf 12349513906)) (node (lf 68725718491165) (lf 115461539381260) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846315739) (lf 16375513124) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 963875884313002048) (lf 14161240211) (lf 14161240211)) (node (lf 8389042205) (lf 1135039055815114792) (lf 8389042205) (lf 8389042205)) (node (lf 8929278100447367282850) (lf 13154902084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 8560280143281303289912) (lf 3293449) (lf 3293449))) (node (node (lf 221199) (lf 7084252365015470014480) (lf 221199) (lf 221199)) (node (lf 57730333745221) (lf 9297996782744185028662) (lf 57730333745221) (lf 57730333745221)) (node (lf 1974501) (lf 2416082956) (lf 1974501) (lf 1974501)) (lf 3293509)) (node (node (lf 31338833174537) (lf 7527082315773431414812) (lf 31338833174537) (lf 31338833174537)) (node (lf 16309215443) (lf 8265060189303468556360) (lf 16309215443) (lf 16309215443)) (node (lf 16712114419) (lf 97862440861716) (lf 16712114419) (lf 16712114419)) (lf 3473789))) (node (node (node (lf 13490069641) (lf 878304193998700596) (lf 13490069641) (lf 13490069641)) (node (lf 135801968418983) (lf 1116992771199516712) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218653) (lf 134155384815636) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056887) (lf 9002812839971183280166) (lf 1056887) (lf 1056887))) (node (node (lf 1499287) (lf 1008916278633300040) (lf 1499287) (lf 1499287)) (node (lf 17248559289) (lf 9298059828740921819182) (lf 17248559289) (lf 17248559289)) (node (lf 7047274567) (lf 1564760) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 8560199086184591867974) (lf 3408159) (lf 3408159))) (node (node (lf 1564815) (lf 1080943082922639376) (lf 1564815) (lf 1564815)) (node (lf 127556839309448) (lf 7527136375461634375738) (lf 127556839309448) (lf 127556839309448)) (node (lf 16175194347) (lf 882796790993436684) (lf 16175194347) (lf 16175194347)) (lf 3227987)) (node (node (lf 11142328850567594852366) (lf 9150422815860589019164) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587207) (lf 9298167929425630068808) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 1044946171204288532) (lf 8121147447) (lf 8121147447)) (lf 864780748316999696)))) (node (node (node (node (lf 1138821) (lf 878307490923020316) (lf 1138821) (lf 1138821)) (node (lf 133602945179827) (lf 8043699236229295472668) (lf 133602945179827) (lf 133602945179827)) (node (lf 104575551798932480008470554) (lf 8855446079352376918102) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66527500640313) (lf 111055640805412) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5301985295) (lf 918841538581725238) (lf 5301985295) (lf 5301985295)) (node (lf 106115288719541) (lf 963880277192015912) (lf 106115288719541) (lf 106115288719541)) (node (lf 12987084341976450662432) (lf 12819152934) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9445859000902036996286) (lf 15570108458) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 1117005970372755534) (lf 10537361555) (lf 10537361555)) (node (lf 15369609413) (lf 8855301945472603127860) (lf 15369609413) (lf 15369609413)) (node (lf 108807751456828358694338600) (lf 1044909887320064008) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440943) (lf 1044950569250914386) (lf 3440943) (lf 3440943))) (node (node (lf 303139) (lf 8855301925681393827856) (lf 303139) (lf 303139)) (node (lf 51132458688581) (lf 7600959383852160712768) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974505) (lf 14093533196) (lf 1974505) (lf 1974505)) (lf 3162467))) (node (node (node (lf 4630585349) (lf 98966985670696) (lf 4630585349) (lf 4630585349)) (node (lf 64324987412517) (lf 9150593952646429409308) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029609626) (lf 1004413776705437704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315284664) (lf 1098979471933243428) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1224996691971768328) (lf 1008908582051905594) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 137451705688242) (lf 1008923970718318632) (lf 137451705688242) (lf 137451705688242)) (node (lf 1876163) (lf 990896933328093234) (lf 1876163) (lf 1876163)) (node (lf 17249018081) (lf 1044932977064869938) (lf 17249018081) (lf 17249018081))) (node (node (lf 6241361933) (lf 1117015863829921888) (lf 6241361933) (lf 6241361933)) (node (lf 8486466157489772093634) (lf 8265105214304626065460) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1958123) (lf 882780299661443080) (lf 1958123) (lf 1958123)) (lf 3309885)) (node (node (lf 88859811120682653817520134) (lf 963856087935942684) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071978770998051014) (lf 8855401031261475225664) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 801731996492808212) (lf 16846315699) (lf 16846315699)) (lf 3252619))) (node (node (node (lf 13355835527) (lf 819750800632234030) (lf 13355835527) (lf 13355835527)) (node (lf 16376070325) (lf 918833285130780712) (lf 16376070325) (lf 16376070325)) (node (lf 139103322218715) (lf 122606686879764) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846119099) (lf 127550328864804) (lf 16846119099) (lf 16846119099))) (node (node (lf 1243008891726479364) (lf 1008911880586788928) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 516155) (lf 7527082325669036064814) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 1044942878508122180) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 909834882774548548) (lf 3326221) (lf 3326221))) (node (node (lf 1319067) (lf 7895909104260166680592) (lf 1319067) (lf 1319067)) (node (lf 12101532535098123534404) (lf 7896071254737473241142) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16980418765) (lf 108856348934156) (lf 16980418765) (lf 16980418765)) (lf 3424585)) (node (node (lf 57728185999397) (lf 8264952078723155656732) (lf 57728185999397) (lf 57728185999397)) (node (lf 8929206034056095482002) (lf 8855365006862502707272) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 945857082320945172) (lf 139104933028069) (lf 139104933028069)) (lf 3441023))) (node (node (node (lf 5033271307) (lf 918833290969448500) (lf 5033271307) (lf 5033271307)) (node (lf 9076653869361651826838) (lf 918836583665713192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053652125) (lf 107764957872164) (lf 139103053652125) (lf 139103053652125)) (node (lf 115457138689183988937637950) (lf 7453367402570055188518) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159239) (lf 1117002669690388552) (lf 12282159239) (lf 12282159239)) (node (lf 581699) (lf 7527091336166825705524) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 14967079004) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 1044943972181147718) (lf 3178789) (lf 3178789))) (node (node (lf 4362346525) (lf 6715425569931664982032) (lf 4362346525) (lf 4362346525)) (node (lf 50032947060747) (lf 8265006138411358617658) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040943823) (lf 1044926379994693644) (lf 16040943823) (lf 16040943823)) (lf 3359067)) (node (node (lf 1071961176664227982) (lf 7896071240443822080028) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 47834326425623) (lf 8265069198701746569292) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130803) (lf 15570108436) (lf 16712130803) (lf 16712130803)) (lf 927848735286345744)))) (node (node (node (node (lf 1138823) (lf 963877533110681628) (lf 1138823) (lf 1138823)) (node (lf 133603213631667) (lf 9298077833243826683932) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439179) (lf 9150593986731289870426) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643491687329514818043960) (lf 882803388063301668) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 13892722831) (lf 1008906383028650038) (lf 13892722831) (lf 13892722831)) (node (lf 136902151184567) (lf 1117002666804314152) (lf 136902151184567) (lf 136902151184567)) (node (lf 1153045214564941984) (lf 1099000915765919782) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 9002839868166017318962) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627475) (lf 1008923977362178134) (lf 12550627475) (lf 12550627475)) (node (lf 47834058006599) (lf 7896107282434980642868) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835899593) (lf 74772696563720) (lf 136904835899593) (lf 136904835899593)) (lf 3162419)) (node (node (lf 1368227) (lf 8855337954478412857360) (lf 1368227) (lf 1368227)) (node (lf 1495245658989871172) (lf 8855337980866691924032) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 7852679251) (lf 16375513100) (lf 7852679251) (lf 7852679251)) (lf 3285391))) (node (node (node (lf 2483200005) (lf 107215269134376) (lf 2483200005) (lf 2483200005)) (node (lf 31339638464533) (lf 9298275991627431346204) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057755) (lf 14965571596) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 13288128548) (lf 2056315) (lf 2056315))) (node (node (lf 1204243) (lf 1116999922454822970) (lf 1204243) (lf 1204243)) (node (lf 4362559517) (lf 1008926169741606952) (lf 4362559517) (lf 4362559517)) (node (lf 1892547) (lf 882810542673657912) (lf 1892547) (lf 1892547)) (node (lf 17248821441) (lf 8560172056890246201400) (lf 17248821441) (lf 17248821441))) (node (node (lf 120957017759898) (lf 1117024662070427760) (lf 120957017759898) (lf 120957017759898)) (node (lf 8486466157489704943750) (lf 9150566944242804670516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 909801897425715208) (lf 16846250187) (lf 16846250187)) (lf 3440961)) (node (node (lf 819750800901554310) (lf 1116978477548240924) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8781650092016033906830) (lf 9298140903429819285568) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867109) (lf 990883183660941332) (lf 68727597867109) (lf 68727597867109)) (lf 3473785))) (node (node (node (lf 1122313) (lf 963877534318641198) (lf 1122313) (lf 1122313)) (node (lf 93694038668630720082395158) (lf 1080962874132037672) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103053766861) (lf 122608700391444) (lf 139103053766861) (lf 139103053766861)) (node (lf 14020102025499227619420) (lf 882796790993469478) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1243022086335799300) (lf 1116998271643877440) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 1564859) (lf 7084387489496965791790) (lf 1564859) (lf 1564859)) (node (lf 1908965) (lf 14966898758) (lf 1908965) (lf 1908965)) (node (lf 3490065) (lf 13154058308) (lf 3490065) (lf 3490065))) (node (node (lf 1826977) (lf 810727101253877776) (lf 1826977) (lf 1826977)) (node (lf 110514274869385) (lf 7527172402059630149686) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135039063198040268) (lf 97859890610188) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 3490125)) (node (node (lf 10920940896786378424328) (lf 7084369465202851627036) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16443482309) (lf 8855401035659521736776) (lf 16443482309) (lf 16443482309)) (node (lf 136905641205941) (lf 891820483057057812) (lf 136905641205941) (lf 136905641205941)) (lf 734172510832263184))) (node (node (node (lf 111061010333835) (lf 963877534721294388) (lf 111061010333835) (lf 111061010333835)) (node (lf 31339772813353) (lf 1135009369000722472) (lf 31339772813353) (lf 31339772813353)) (node (lf 778331) (lf 778276) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 111061815083046) (lf 2105567) (lf 2105567))) (node (node (lf 12416458889) (lf 981896882039767116) (lf 12416458889) (lf 12416458889)) (node (lf 1630403) (lf 7379535397975390371892) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 16376127604) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 134153975529546) (lf 3309861) (lf 3309861))) (node (node (lf 6510092321) (lf 7896017190651223769104) (lf 6510092321) (lf 6510092321)) (node (lf 99740291179273090748661770) (lf 7527172404258653405242) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040714415) (lf 101160975794188) (lf 16040714415) (lf 16040714415)) (lf 3539291)) (node (node (lf 16174817455) (lf 9150449837458353291292) (lf 16174817455) (lf 16174817455)) (node (lf 1108007568553951430) (lf 8265123241897275113548) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880279) (lf 127550328864788) (lf 16577880279) (lf 16577880279)) (lf 1008913528579162128)))) (node (node (node (node (lf 1204363) (lf 1080953531236483100) (lf 1204363) (lf 1204363)) (node (lf 8929061900174174208146) (lf 8043744272225569259548) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510733373595) (lf 9298276025712291807322) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554745) (lf 97862440861732) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892706439) (lf 1135007172595253302) (lf 13892706439) (lf 13892706439)) (node (lf 16711688377) (lf 981896874993221672) (lf 16711688377) (lf 16711688377)) (node (lf 942181) (lf 882810542271004722) (lf 942181) (lf 942181)) (node (lf 8657969249) (lf 8560199075189475590194) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698373275) (lf 1135024766928781398) (lf 14698373275) (lf 14698373275)) (node (lf 47834057990151) (lf 9150485879449511854132) (lf 47834057990151) (lf 47834057990151)) (node (lf 1080992019110461640) (lf 8117315064743311228936) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359031)) (node (node (lf 10773132748219717271556) (lf 9298239956233342550032) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14832738501) (lf 7896125303430559924288) (lf 14832738501) (lf 14832738501)) (node (lf 7718199347) (lf 2818867220) (lf 7718199347) (lf 7718199347)) (lf 3457393))) (node (node (node (lf 13154451589) (lf 119857706909736) (lf 13154451589) (lf 13154451589)) (node (lf 7852171301) (lf 918829986595848232) (lf 7852171301) (lf 7852171301)) (node (lf 68725718605853) (lf 122608700391436) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 14093533220) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570453523) (lf 918839888039215168) (lf 5570453523) (lf 5570453523)) (node (lf 8389091357) (lf 1080987063388209192) (lf 8389091357) (lf 8389091357)) (node (lf 1925283) (lf 1004418177973239864) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 120958627840056) (lf 3219847) (lf 3219847))) (node (node (lf 270359) (lf 702640709391581200) (lf 270359) (lf 270359)) (node (lf 40136939708425) (lf 9150666023434607001652) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980467917) (lf 134149546344456) (lf 16980467917) (lf 16980467917)) (lf 3547567)) (node (node (lf 8486322024707295297670) (lf 6715425576528734748700) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470404365078690807826) (lf 9150666030031676768320) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724918087124272316468) (lf 882803388063301652) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3219847))) (node (node (node (lf 9731907719) (lf 1116999921649516590) (lf 9731907719) (lf 9731907719)) (node (lf 101717107957927) (lf 900819985864507432) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980386013) (lf 1826836) (lf 16980386013) (lf 16980386013)) (node (lf 17249050845) (lf 7453286337776762372134) (lf 17249050845) (lf 17249050845))) (node (node (lf 5838659591) (lf 918844288233209928) (lf 5838659591) (lf 5838659591)) (node (lf 8657575993) (lf 8855301942174068244526) (lf 8657575993) (lf 8657575993)) (node (lf 1876165) (lf 13556768842) (lf 1876165) (lf 1876165)) (node (lf 3277077) (lf 945863679793578052) (lf 3277077) (lf 3277077))) (node (node (lf 1826971) (lf 918813493921382416) (lf 1826971) (lf 1826971)) (node (lf 110514207752328) (lf 9150503894947532996662) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584211023) (lf 115454224138252) (lf 7584211023) (lf 7584211023)) (lf 3457359)) (node (node (lf 10994736874783047434250) (lf 7379535384781250838556) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16376283332) (lf 9150566955237920948296) (lf 16376283332) (lf 16376283332)) (node (lf 16443547829) (lf 1044942872669356052) (lf 16443547829) (lf 16443547829)) (lf 878300893047848976))) (node (node (node (lf 42333143965709) (lf 1080962877555081268) (lf 42333143965709) (lf 42333143965709)) (node (lf 66524279136297) (lf 963875879145439272) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827035) (lf 122610311200804) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 127554489745446) (lf 2056415) (lf 2056415))) (node (node (lf 12349259912) (lf 1117004870861127756) (lf 12349259912) (lf 12349259912)) (node (lf 42336097181701) (lf 9150422829054728552500) (lf 42336097181701) (lf 42336097181701)) (node (lf 9076870068535266164902) (lf 1098993770618060882) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424553) (lf 127557442535506) (lf 3424553) (lf 3424553))) (node (node (lf 15100813469) (lf 9297969740255699828752) (lf 15100813469) (lf 15100813469)) (node (lf 129207314800843) (lf 8265060181606887161914) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723048) (lf 891820483057057804) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3318163)) (node (node (lf 131954281660560) (lf 7896107269240841109532) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798001593970114710) (lf 9150593979034708475980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 801731996492808228) (lf 16577650871) (lf 16577650871)) (lf 1135014318145765392))))) (node (node (node (node (node (lf 155659) (lf 819744752848519196) (lf 155659) (lf 155659)) (node (lf 92487031301390908245950482) (lf 9298059818845317169180) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1549304248486510664) (lf 9298239990318203011150) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 66528306077785) (lf 990883183660941348) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1140973579) (lf 878307492667850806) (lf 1140973579) (lf 1140973579)) (node (lf 11511056563710617616424) (lf 1135012667535654952) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 12986944728738600517664) (lf 1004403883113906214) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1958111) (lf 1044942872669356074) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 1008919579315667022) (lf 6107144219) (lf 6107144219)) (node (lf 11953940561512599404548) (lf 7896071253637961613364) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129453998121) (lf 747672307484426248) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309867) (lf 134155183489116) (lf 3309867) (lf 3309867))) (node (node (lf 15100813457) (lf 9297996761853464100880) (lf 15100813457) (lf 15100813457)) (node (lf 8634058123378647646346) (lf 9298239979323086733370) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194345) (lf 13288128524) (lf 16175194345) (lf 16175194345)) (lf 3490145))) (node (node (node (lf 872488965) (lf 1135014318951071772) (lf 872488965) (lf 872488965)) (node (lf 3557187605) (lf 9150566931048665137180) (lf 3557187605) (lf 3557187605)) (node (lf 9224371956933029675210) (lf 1004393985495842824) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185273) (lf 101160975794212) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1224988445433233416) (lf 918841538850160698) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8254873643) (lf 1008919572671741992) (lf 8254873643) (lf 8254873643)) (node (lf 1892581) (lf 945860937054306354) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 134152364916786) (lf 17249050849) (lf 17249050849))) (node (node (lf 1946329101) (lf 1135026963804553306) (lf 1946329101) (lf 1946329101)) (node (lf 127008023060679) (lf 9150503893848021368884) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960491) (lf 8560117987306438590472) (lf 7449960491) (lf 7449960491)) (lf 3211577)) (node (node (lf 1368103) (lf 900805692213231644) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339913230) (lf 9298077853035035983936) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 5905874964) (lf 16577880275) (lf 16577880275)) (lf 3277173))) (node (node (node (lf 11208302727) (lf 138549404860456) (lf 11208302727) (lf 11208302727)) (node (lf 134152768102578) (lf 837768490630152232) (lf 134152768102578) (lf 134152768102578)) (node (lf 12839366271999406604316) (lf 14965997580) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 16846315707) (lf 115454627168292) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161436819) (lf 963877535526600768) (lf 14161436819) (lf 14161436819)) (node (lf 1423172670513905692) (lf 1135043453861691432) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 1876069) (lf 13154115652) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 108864805060676) (lf 3178765) (lf 3178765))) (node (node (lf 188431) (lf 7379400270195359711248) (lf 188431) (lf 188431)) (node (lf 48933166948361) (lf 7379562420672666271798) (lf 48933166948361) (lf 48933166948361)) (node (lf 16980517069) (lf 91262015406092) (lf 16980517069) (lf 16980517069)) (lf 3342661)) (node (node (lf 57728185999399) (lf 7600869292068403839004) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430134419) (lf 8855355999663247949896) (lf 14430134419) (lf 14430134419)) (node (lf 16980549875) (lf 1044932977064558612) (lf 16980549875) (lf 16980549875)) (lf 3506557))) (node (node (node (lf 900799099506311300) (lf 864790095440904244) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7010591510958326464662) (lf 1135007169977434152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353229) (lf 122606686879780) (lf 16980353229) (lf 16980353229)) (node (lf 1056879) (lf 7231952430489609371686) (lf 1056879) (lf 1056879))) (node (node (lf 1761431) (lf 1008916280780783688) (lf 1761431) (lf 1761431)) (node (lf 1153027620231119008) (lf 8265060175009817395246) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274535) (lf 778328) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 13288276038) (lf 3473695) (lf 3473695))) (node (node (lf 8191210140627507527822) (lf 1116971880478474256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 7600923351756606799930) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 909818389160312844) (lf 16175194343) (lf 16175194343)) (lf 3277139)) (node (node (lf 11142328850567594819598) (lf 9297996768450533867548) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426915254355) (lf 9150666034429723279432) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986896951) (lf 14093533204) (lf 7986896951) (lf 7986896951)) (lf 878307490117713936)))) (node (node (node (node (lf 1204357) (lf 900827138327379996) (lf 1204357) (lf 1204357)) (node (lf 102816485367955) (lf 8265060165114212745244) (lf 102816485367955) (lf 102816485367955)) (node (lf 104576584825608357357961242) (lf 9298167937122211463254) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950943320) (lf 344100) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 9731956875) (lf 927841589735833654) (lf 9731956875) (lf 9731956875)) (node (lf 12416639157) (lf 981894675969933352) (lf 12416639157) (lf 12416639157)) (node (lf 140752589668572) (lf 14966636582) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658067577) (lf 101167015591986) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361547) (lf 1135020366734786638) (lf 10537361547) (lf 10537361547)) (node (lf 13758931077) (lf 9150449850652492824628) (lf 13758931077) (lf 13758931077)) (node (lf 136905372803303) (lf 74769206771720) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457327) (lf 1044956066809086040) (lf 3457327) (lf 3457327))) (node (node (lf 319523) (lf 9150449830861283524624) (lf 319523) (lf 319523)) (node (lf 42336231399437) (lf 7896107289032050409536) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105585) (lf 720908) (lf 2105585) (lf 2105585)) (lf 3309923))) (node (node (node (lf 1409392645) (lf 98960543219752) (lf 1409392645) (lf 1409392645)) (node (lf 64324987412501) (lf 9298167905236374257692) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956382669815962) (lf 9127583752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531563521933496) (lf 13153894436) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 9731956873) (lf 1008913531397734458) (lf 9731956873) (lf 9731956873)) (node (lf 1126004372998078618) (lf 1080981565829988392) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876131) (lf 1044940128856637490) (lf 1876131) (lf 1876131)) (node (lf 17249018049) (lf 8560280139982768406578) (lf 17249018049) (lf 17249018049))) (node (node (lf 10738704538) (lf 1117015865977405536) (lf 10738704538) (lf 10738704538)) (node (lf 7896134315035445444742) (lf 8855401024664405458996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056427) (lf 108860778528776) (lf 2056427) (lf 2056427)) (lf 3350935)) (node (node (lf 100617059360903) (lf 981870486713860124) (lf 100617059360903) (lf 100617059360903)) (node (lf 999912930287337614) (lf 9298122889031309770816) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 882796790993436692) (lf 16309182643) (lf 16309182643)) (lf 3375481))) (node (node (node (lf 11208417415) (lf 837765199141748782) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 963869282075574312) (lf 1499191) (lf 1499191)) (node (lf 14832853197) (lf 105015306240020) (lf 14832853197) (lf 14832853197)) (node (lf 9298289549712696230074) (lf 1044956066809085988) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1243022086335799314) (lf 1008913531800387648) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 516151) (lf 7896017207143898185774) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 1098986074036666436) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 8560199085085080240196) (lf 3375377) (lf 3375377))) (node (node (lf 1319063) (lf 8043483056850111528976) (lf 1319063) (lf 1319063)) (node (lf 12101460469257547055112) (lf 8265006136212335362102) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2072805) (lf 163852) (lf 2072805) (lf 2072805)) (lf 3457353)) (node (node (lf 57727112224777) (lf 8855247889082935050268) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832787653) (lf 9298086864632337252424) (lf 14832787653) (lf 14832787653)) (node (lf 16980582645) (lf 101160975794196) (lf 16980582645) (lf 16980582645)) (lf 3506559))) (node (node (node (lf 5033517067) (lf 918841538447507508) (lf 5033517067) (lf 5033517067)) (node (lf 9076653868811560468630) (lf 1008908577555300392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9298167940976811278492) (lf 122608700391460) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2105595) (lf 107763280150566) (lf 2105595) (lf 2105595))) (node (node (lf 14429642887) (lf 1117002671837872200) (lf 14429642887) (lf 14429642887)) (node (lf 614467) (lf 7896026217641687826484) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 15570821224) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 13556711498) (lf 3195173) (lf 3195173))) (node (node (lf 6509830173) (lf 7084360451406527102992) (lf 6509830173) (lf 6509830173)) (node (lf 58829979639883) (lf 8855301948771138011194) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943791) (lf 344076) (lf 16040943791) (lf 16040943791)) (lf 3391835)) (node (node (lf 1581231) (lf 8043645193033766928412) (lf 1581231) (lf 1581231)) (node (lf 103367511432038939215151126) (lf 8043744298613848326220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 16375513108) (lf 16712130791) (lf 16712130791)) (lf 963877532305375248)))) (node (node (node (node (lf 1204359) (lf 981874339434151964) (lf 1204359) (lf 1204359)) (node (lf 6863008549520194945170) (lf 8043708243428550230044) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003542139091) (lf 9298167939321234718810) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445145505848) (lf 891810587452260388) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11745222795) (lf 1008913531129298998) (lf 11745222795) (lf 11745222795)) (node (lf 16711622839) (lf 1135017065582231592) (lf 16711622839) (lf 16711622839)) (node (lf 140752589668512) (lf 122608700391466) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658034801) (lf 107764085456946) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111123) (lf 1080981571400237142) (lf 14698111123) (lf 14698111123)) (node (lf 56630687899719) (lf 8043681235024925491252) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803273) (lf 990866690986508296) (lf 136905372803273) (lf 136905372803273)) (lf 3227955)) (node (node (lf 1466531) (lf 9298059812248247402512) (lf 1466531) (lf 1466531)) (node (lf 1495245658989871116) (lf 9150485886046581620800) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 7852679219) (lf 120952453791756) (lf 7852679219) (lf 7852679219)) (lf 3375473))) (node (node (node (lf 4630683653) (lf 109964249595944) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864357) (lf 810743593928343592) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332555816989) (lf 105015306240012) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615707) (lf 13556596772) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422724115) (lf 1135009371618508858) (lf 3422724115) (lf 3422724115)) (node (lf 8389140539) (lf 1080983764853276712) (lf 8389140539) (lf 8389140539)) (node (lf 1892515) (lf 1004411580903374904) (lf 1892515) (lf 1892515)) (node (lf 9482761497348356702400) (lf 111063023042616) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 14765236378) (lf 1135039058432458864) (lf 14765236378) (lf 14765236378)) (node (lf 1646665) (lf 8855446060660679245876) (lf 1646665) (lf 1646665)) (node (lf 16980517099) (lf 9127526408) (lf 16980517099) (lf 16980517099)) (lf 3473729)) (node (node (lf 1035927981531652258) (lf 1134992876326158364) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728595) (lf 8855446067257749012544) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 1044926379994693652) (lf 68727597867061) (lf 68727597867061)) (lf 3506553))) (node (node (node (lf 22541129293829) (lf 1008913530592428078) (lf 22541129293829) (lf 22541129293829)) (node (lf 93696104730989123407855654) (lf 1116991671687872552) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733389981) (lf 122608834625556) (lf 121510733389981) (lf 121510733389981)) (node (lf 16980599029) (lf 909818389160345638) (lf 16980599029) (lf 16980599029))) (node (node (lf 1237015) (lf 1116999922857476160) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 9297996778346138517550) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 1004418178912763974) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 120959433146436) (lf 3522833) (lf 3522833))) (node (node (lf 1269911) (lf 819734300642836496) (lf 1269911) (lf 1269911)) (node (lf 128106595147913) (lf 9150485880549023481910) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 107756703219724) (lf 1957999) (lf 1957999)) (lf 3359055)) (node (node (lf 32438747488267) (lf 7527091322972686172188) (lf 32438747488267) (lf 32438747488267)) (node (lf 134155184259268) (lf 9298122893429356281928) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712114357) (lf 13153894420) (lf 16712114357) (lf 16712114357)) (lf 878287698908119056))) (node (node (node (lf 15944059559947) (lf 981891933230809140) (lf 15944059559947) (lf 15944059559947)) (node (lf 66524279136309) (lf 900825483422728232) (lf 66524279136309) (lf 66524279136309)) (node (lf 778327) (lf 1826852) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 115459861659686) (lf 2105535) (lf 2105535))) (node (node (lf 101165808402568) (lf 1008918479804039244) (lf 101165808402568) (lf 101165808402568)) (node (lf 1663171) (lf 7527109350565335220276) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 16375513183) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 990902974870650954) (lf 3326245) (lf 3326245))) (node (node (lf 1319069) (lf 8264952072126085890064) (lf 1319069) (lf 1319069)) (node (lf 120410416455883) (lf 8855337977568157040698) (lf 120410416455883) (lf 120410416455883)) (node (lf 8855513644349823500462) (lf 990893079265738764) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178845)) (node (node (lf 1581201) (lf 9298023790048298139676) (lf 1581201) (lf 1581201)) (node (lf 999917328870719638) (lf 9150566957436944203852) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880247) (lf 1044956066809085972) (lf 16577880247) (lf 16577880247)) (lf 1116982327450206224)))) (node (node (node (node (lf 1335435) (lf 1080971123422527516) (lf 1335435) (lf 1335435)) (node (lf 8929061901273685835922) (lf 8265105201110486532124) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139035) (lf 9150666047623862812768) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775456441) (lf 1044932977064558628) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13892968591) (lf 864793393975787578) (lf 13892968591) (lf 13892968591)) (node (lf 1116998273120780468) (lf 1008918473160097832) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 876647) (lf 1004410480989077554) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 115460666966066) (lf 8657969217) (lf 8657969217))) (node (node (lf 8043618171440365453450) (lf 1008926174237950042) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 9298059832039456702516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425608) (lf 9127149576) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424567)) (node (node (lf 10773348927599102173218) (lf 810733698323644444) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 120960038027460) (lf 8043699256020504772672) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577896691) (lf 107756703219732) (lf 16577896691) (lf 16577896691)) (lf 3482023))) (node (node (node (lf 1543577607) (lf 123156241842216) (lf 1543577607) (lf 1543577607)) (node (lf 7852171285) (lf 927837185984806952) (lf 7852171285) (lf 7852171285)) (node (lf 68725987057741) (lf 108856349286412) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599019) (lf 720932) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013723795) (lf 918841539252813888) (lf 12013723795) (lf 12013723795)) (node (lf 4362510365) (lf 1117015860944044072) (lf 4362510365) (lf 4362510365)) (node (lf 1990851) (lf 1044940129259290680) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 127555697705016) (lf 3285391) (lf 3285391))) (node (node (lf 270351) (lf 6641530507245635469328) (lf 270351) (lf 270351)) (node (lf 57730333745223) (lf 9298239976024551850036) (lf 57730333745223) (lf 57730333745223)) (node (lf 2072811) (lf 945830694444744712) (lf 2072811) (lf 2072811)) (lf 3178821)) (node (node (lf 31338833174565) (lf 6862999529118679597084) (lf 31338833174565) (lf 31338833174565)) (node (lf 12470512451469747699730) (lf 9298239982621621616704) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936101522781798452) (lf 891810587452260372) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3375485))) (node (node (node (lf 13490004103) (lf 1135002774548742190) (lf 13490004103) (lf 13490004103)) (node (lf 135802102669491) (lf 918834384642424872) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101304989) (lf 122609640030228) (lf 15101304989) (lf 15101304989)) (node (lf 16980549853) (lf 97867675353126) (lf 16980549853) (lf 16980549853))) (node (node (lf 5838921751) (lf 963880282359513160) (lf 5838921751) (lf 5838921751)) (node (lf 8657575969) (lf 9298023799943902789678) (lf 8657575969) (lf 8657575969)) (node (lf 16443547845) (lf 14966931530) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 990899676335767620) (lf 3293461) (lf 3293461))) (node (node (lf 1237135) (lf 927820693310341136) (lf 1237135) (lf 1237135)) (node (lf 1044945627757707400) (lf 9150512902146787754038) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 127550328438796) (lf 7584210991) (lf 7584210991)) (lf 3490127)) (node (node (lf 10994736881380117200906) (lf 7527109337371195686940) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134155184259268) (lf 9298140907827865796680) (lf 134155184259268) (lf 134155184259268)) (node (lf 9298276040563618513076) (lf 108857557303316) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 819744752043212816))) (node (node (node (lf 9887580933094851559428) (lf 1135006073083625524) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737953542185) (lf 981890277923356712) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827031) (lf 127556167467044) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 1044926379995103270) (lf 2056383) (lf 2056383))) (node (node (lf 101165808402568) (lf 1135019267223158860) (lf 101165808402568) (lf 101165808402568)) (node (lf 11953940561512800755778) (lf 9297996781644673400884) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1908841) (lf 1099000918718709842) (lf 1908841) (lf 1908841)) (node (lf 3457321) (lf 14764703832) (lf 3457321) (lf 3457321))) (node (node (lf 1319057) (lf 7084369458605781860368) (lf 1319057) (lf 1319057)) (node (lf 129207314768011) (lf 8855355991966666555450) (lf 129207314768011) (lf 129207314768011)) (node (lf 202317723713640) (lf 13153894412) (lf 202317723713640) (lf 202317723713640)) (lf 3375457)) (node (node (lf 1466419) (lf 8043681221830785957916) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 9298167931624653324364) (lf 53332287348809) (lf 53332287348809)) (node (lf 9150697582724241866934) (lf 882796790993436708) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 89620666974236))))))
set_option maxRecDepth 524288 in
private def p25881 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfc623b83f0874711e41d143a788f20e9a1b9c2ef06e50f0617883c0891311cc244448588e61212243c473090d3fb623e8fec9fc705d47f14fdb85aa3f6a78ec47d1e39125e23d849685cf0b4c1734fbb832a3eea7cfc47f1f3d402e14c8fb0a01305cc7bf4f498d423d227ccc52b1f313e1e04d8f869edb16bc7b64f2f85d63cba7f5c17d1e813cb60cb8f2c86430bb41904f5188fa3d4278cc2d51e3107b616c81ec876b12041da431185e60c42213c47d084d0e2617b838887070bdc1c1438185ee0e021d7c481075d0eb624083ac876712041d9426985ae09a2136c2d704d909be16b826e855b0b5415642ab85aa0aaa0ddc195037506de0ca81b6837b06540de4217832e085a10dc19704350f3617c83cc836b06540da433385ea0cca1fec47f07f90fee23f83fa87f311fc1fc426785ae099a135c2d704d5087e0cb821e8433065c10c421d832e087219ac2f506690cc617a8330865b0bd4196432f85ea0cba1c2c2f707090e1e17b838687eb11fc1fa43f788fe0fda217c47d085d10ae23e842a885311f4214442d88fa10b2681c2f71a05124623d8490891f11ec247449588f612527f2c2f51fd53f1614b8fe48987130c7e24f2788fe3c9a09cc19702713cc616b8f30a00f021405941b989f606e2372c6e50295401601b8304a0073e34182500181723f3a7ffc4d70a363ff625985de8dfb1ecc37e4ffb81ce3f1c07c471f8f661c7a7fcc111025d3fde01b8ff58b7a0c143a287a89fe702dc7e74ff18dbe1ea27f7c5370a8613127f6c11b1e393fae02984fb066918f60cb86430c7a087a7f4c09b012e0092182c2eb06093f9e25a801b1eb93f9616b85f301ca09aa7f1c4730d421222249c45d092508ce08c82329fc3039c7e44fdf8236023c0b34fdd89aa147a7edc64305591236239848c9fb313c428f4fd78ace15942624fd585ae03941334fd38f061ec63d987b09fa313c428d4fcf85d600dc0688f8d06093f3617c82f307b93f2e087812e9f9311fc2fc832707f53f1e23f8b531f7617e41fd4db5830603ea6b5cdb5024e35aa7e2c4b5003606ea157c2d5055d1c2639787089f87343c7db4fc19f723eea7dfc21f004a3ef608c82b09f77011c0dd4fb989f213d434642078326081a7dbc17701ed2e065d28a13056a2e02173c6a905cd1b163be86c49f6b05fc07f4fb381ca09b27d8c2d303020b9a3a8c089059e157c34e8f530b061c2e3a8870a9f5f02240f342b185aa0ac27d6c2d50c860ac27d5c11102693ea6265850c9f4f064403581da9f4b15cc2b784c49f47064403581de892f1ac424b4fa18cf219bc3184f9f81ce0fe27cec14d02ae03e27cdc2d50b4216941564f99832201bc0ef4f978b460f623a2c77d0e893e560a6815701fd3e4e05c803504823ca47c8cf2101a11b7e3be86de9f1f0bac1c981291e5e3ce47c6c7470dc31cbc3704f8b896212cc3274b5389f62d4a7c4c4d509e218fa7c3c67f0cf606cc0f64f8585a61ad40c482e68d871a742af86c29f07157c168808903c93e063e087c30f313dfe239869d09153df638086ec9ef7165c05b80d1040e3de638a86d89eef0bd4240847f06693dbe35a8f6e9eeb187c313868c9ee707b4038809f07093dc603781dc8e2b1eec38a4f6f88f6062424b4101812a02ca07ec0fd029e04027b6c0c70799096616782589e930b2c7a44f6b85ea013404f83348373065402981eb03713da6165869d1e963d4c3988f678f961c2a7b2c15302ca02ca7b1c5e51e8d3d862c18f5f8ea21d5a31fc63f0c7a13127aec19503712d4e0ca8b529eb70b4c1734f5989ae189428d4f57820e10427aac55f0b053d4e2af81a903cd0ec6240809f07613d4632283c908553d3e23981751e92122c7a6c7390f0f1e243c34f4b859e09e47a4c17505c13d1e16781a90abe079c0a3825a9e8b03940c0829301fd3d0e16a864b0aca1a327a0c47b08be124a79fc47d05aa19343464f3d8a2218a279dc5cf0cc104e62d780c7043504de09b814d02713ce611780b701a518ce26681a2864313a402083208c5f18cc338862e85ff0bac17f419f831a067a79bc18d0062069279ac18d047a0692183c2eb060d3cce0bb80fa9e6317f4078826a9e5f133c01b83069e5b16b4326821c9e5702e40694f2989a209040d24f278bfa03c41fc46e382de052c24486e30f961dfa792c2f10b2a02e41e04f2381a63c8637986dd8f2a1b7278fc14b0ede1f0c372461b8c3618843464f1d8c8210aa78dc47b092d3c6632582ac8f4b1c543dd87a4876315d41d84f17890215d41da4f1589020ec23c9c66d0b061f243a8c7cb0f2d1d263dd87508d771aec3a447018f761c023b3c0e702cd1afe35f87668e33139418f46bd8d7a1e4a38bc6bf0e31009e01580271ab51be63dd86f88e071c5c3d687029e2702b474ac7850da71e7c36940ef81d603bc0124e2d81da03a40124e2181c603840124e13811202aa5a9c053037529962af869d08ea05cc24586c38f0a1b0c3ce858094b7296c140827304fe299252dca5b16a609d45424a5b84ee0a0c52d4d0f829e055c09a4d03821e044c1c341a1831a0682111cd03044608c470c42338cee19bc1584229845208cc11182311c4108a66878229047a384a687ce2d044a3a52681ce8f044a3892180c2eb060100a60148d03004e00ac6a24d038052343c0188d02805300a401780351a09) (q (ReplayFast.packedGroup 6 0x7c40fd8b0f15a6295c59e8b1d165704b40958d4e963b157c350849304b61f343bf87851ece1e747aa817f0a0e071c58e81e700ca401a57ec9d116820b0c58781f709252bc669d8d13038634624bdc25b1d2a41da249c97b20e22c3c0b884932166119459c86a1216e2c9c57e8b3d03e6424c52b8ad304b61f343c2827104f21b4c578837501ca01547db4afd92f6124c85990b7164e42e459a8b2b15fa3eae0bb8faa966b119459c81771f8d2cae4bd8493216642dc59390b908ca2ce45958b352177044c81f50b988ca2ce42188459166a2cac84d8afc965740243bf876d0c76042c8308a6508222cac8558ad2a16f11b409b50b58ede1e027a0c17d0d623d02859cb4120e22c3c24982b715fa42c608890af82ee04ba83cc2b71ff22bf2838c1ef15a6295c0fc8b3d092625ec83c8b4108ca2ce40b9869d20e2402483fc431026d41e60fc8b3d03de2b4c4bd808905a2295c249907f0d222ce47c290a905262bc281bc45d091d3e4e04580a8892742bc5a09037161e27448588b27056a2bf47c98b390d4e3eb40a684929f2725ec4e8807d206e2c3c0b586a11f26110483c8b3ca16342bc2a98b40a15f40dc58782c313a140de4e881f9167a42bc5a086a9216240dc59c50b192f63e4c2a98b26a15f25ec0f78ad314ae07e459e89d102d61a4483890731ede2ce2856d067060911963538464a1570d9c1d850a98abe3d4c853c70b0b01043e086810f00493f1e21884331f8d429608981348dcf1b4c37350a38ede1d62850c7970b01427e35a8494a13b141c02c9014a13704447d6509982ee425e7ce812ea12b0c4c1d3507f967a25ec56981fd0d3a05cc0bd907f14ae41c48045093887e15245a050918bea1a32847c369211b158c1d2508b8c8e0abc2d4c5a90d19422628690878d7a1bba842c7390f0e1232841c64b056142061e1842b0cf20fe283fc431086a3f1e7e38134a0fb062483dc6a709253ebe044855f1f5d41e612d878503e641e27c9c44100fa05ac34e8f1300aa3e4c58782c30f9a0ad45a0827115fa3e547d64f9382d601f422090090f0a1b4c05480891f2541e656986d320ef0224054446188c2125283ac68103d941ce221869304b541c63c2879d0da61dfc7b380890abe3d543e481c9015541be35884948ecf11fc3b3506d8ed20fc2810d0210b0141ae1e18f9ea0d31a9c2309024a0cf1bdc3a350659d2a1232831cf670d9d418631d83690821417e04683a6a0bb1934217505b8a8a131282cc3c3085d415e072826aa05f40bc07c505582a2057c07c5053808e3d72232c17d08ca1252828c1130859413e2ae83a4a09b0164055504b89f60cca231c46302fa1242824c1590165411e22d818709214116083843d208718dc208504182fa117c248503f82ee04c281ec11d0c9a10b281dc45b091d161634083fa8aff1614333857ea07305bc12d50378312124a81ac6690b0140ce0c38f1aa0631b5439c502f81ca0a7a816c4d70a3d40ae3ce8582a053157418a83a68f471cec3d150278d721cfa812c1870929408e0c38492a043406c246501f82fa12527e0cfc100cd407612d901b8f0e1e8280cc7570d9d405e2788fbaa02b02ac36b8582a02718dc2075011871e38ba807c0d3000e020a806c15f01fd3fee8048ff59d2a02aa7efc1831e351c263c3825a8dd71c243754fc782262cd27e0c043008a059a004c0090dd13efe2778fb389aa146a789cf1320113ebe05485810daf1b5c3d14f9383de2b4a7c7c4cf1fe93e2626a8fd09ef710c41f04f7382ee03e27b8c32307f53d5e31b87b29e9f022c0554f4b8d26110c2444f3d818e16bc10e4f3b832e3efa371c4730dc529962198a649e7306547fd4f3585ae3eca794c1951f81064e0c98f7a9c270bdc7b947d184fa3d8a3e7c1951f8d1f361658f4e892711ec24947cb88fa3f7a3e4c2d11f5d1f0e0ca8f888f8306347c947bd806e3e3a3ddc52b1ee11ece23a8f568e330bb438c47ad806a3ca23cfc4d11e6918ce0c686328f131a847a5477d806e3ce23b9c5ef1e79122e3518f3a8407064c101419d831a0672170c2cb05c1079616881e483bf06440ef41dd832207721bac1711c25096e239848a835b0b3c12d418f831e06b20d5c18f0355079e16881e686070bbc1ba4257859e095a12ac2cf04a9078e16881e2834706340d141db8322076a0d2c18d034908260c98208840b064c10242eb85d60c0a39ec03706010efe17883be863f0bb418f43bd85e20ef2206c4750819104623a8410874b11e41d246c18e7a1b0239dc73d0e751c9639e87248e271cf438946d78e7a1b5a0a5c78902951d563c487548ebf1e243af472f8f121dca36ac7890da91bde39786f68d9b1cbc36640098efa0022365c77d0d951e763cf879c8ebb1e7c3ae474f8f3e1d3a387c79f0e1d1bfe3cf86fe8ed31ecc3b4474d8f661d323d3c7c30f811dbe3e1876e8ea71f0c3a9478d8f961e323b6c7cb0ed91d5e3e587568e3b1f2c38e47958f2a1e9a3bdc7950ef51cae3ca872a8e531e5439447798f5a1de2364c7ad0d911dae3de876a8e4f1ef439344a58f76129235cc7bb0d711d8e3dd87628cdb1f4433647918f9e19b23c7c7cd0cd91e363e4866c894b1e3425246eb8f221292374c78f0949052e374814a8dcf1b9c0a546c18dd6052a004c6c100111ae635c8008882711d4209440f88ea103a1f7c47707dd) (ReplayFast.packedGroup 6 0x18c2843c345099618340e3850ca093053482450258d5a40920d5c04103553e4627783309a133cac1e087630db133be3208426995b08ec0938f230349329e298838498c7421c0d04c4f84ba06ea622c25d043530ee37080d0986f17f48634c33865a0cd402483648e2f00c40158d0884070464155419d817a08941048f9103490006000849d033e1bb438087150405000610280010e2e1bcc0ce4705806a0a8c05b81df0e0a1c0438b86ed041212740d24203840a080c251800703bd1df66398c4518761df46198225186d3126672834519dd30de01c84d3034a1bd436f8c3318b202dc0684c3389a600e4627823b034a1bd436f80d5025632b41e8913d194d1df663184d3007230dc6198c49016e06942cb86ed0dea1bcc38a86df0f2a08243be9141857a16fa658c4d300720692631cc63189e09046584f918e2a1bb2631c22d0456318a667c0070411333639d87b8996b1ee439d82e0993b1a6c1704b4393ae2d2415a8b42988b31146394c538d721b62622c1ff191a311426984d1193a333c1108243196a314c0df8035199a3e445b34cb9885e11ba622cc591972311461d4ccd816a3332622cc8d007206fc11a81a30dea1b7c88e913d188932e665c911d07ba0b5416b85a50486086289fc1fb0a3944f605c80d0a2770b6416981fc86071b1c3a483029ed30b647b2c2d31eca07f267ec08d1ed1333605c82d505ae447410f85a519f91bae29586eb1f3131b666684cd099631b2666cccd09a631fa89bc4b10aa9323689b8c8ca24f00e48935139a1ee1c2c3e45137a1f6054a89ac4b90bbd444601c90ad0345327616a82d7199e444464e513380d60202898c039215a0682897c00b0621447e264822f223d422626690890c653c8605b822b1e41447e2cb911e8cff19fc0ad83d307aa10aa0dec4fb00a606f2896c5170c51440e18391030e8d44ae03691298dea1b2c0415127a15a0692892c0490665448e0368082a24310045ee511f8c0e16f288ec2d505ae446e06385af043d44662988554a22f0d6488ac03b06210006000800303be1c0c10451138dbe0342888c5a504312bfe15a8afe8de301ac04146c98d921bc24dfc9c1137e0adc4e9510f8c0e124a886c0351e4303447908632a21700d40688f2103453ea619d84e51f5144263ca86f2a20f43fc14f510589a2165c3d5c5bd0f56440e37b81a4a2033a5486b415382c2054c07c50ff8cee1a1431450fd853603ea87dc2d705b243e602381b4a1ef157c2c050f3859a18e43c650f1a1e22c0415b8af4a1e30aec1608b62a1df00e417f9035a0ce06822d4c5ad0b512dae6e58ec1048238925b3c03503391f162e385d91f491c262f184030c1d05a62d8816913b643cc5b8870916da1f145b786b18d623f7a3e2c45d16e611245b586370d1e116c5b284310caa1f1c3e2872f0f3a1ecc1b3836916ce16042af90f08e1305a44ed90f316e20f4421885b10d3240d45b28467089e2dcc5b586370e12260c8778b6f21da4022878c3b115a943be81a854b16c91c265b581fb0c6e2dc434c816f08e62dbc0f88ad505a2157c87787090f2140d60b489db21e62dc434c816f086216c4878898321ee2bcc2ed8b7304b61e043c287a70f3a07ec5b790350ca94236046908ca1ef05a44ed82c50cbe2dca87ac0e701f143c60b489db21e62dc403e90f0a1e7173c2eb8b73058a2bca878c16913b605bc1e884310b621a6412d87830f0a1ec436990f104e203f402a80aca1e343bc34c8613080a10045b18b6901ce0fdc19190d916cd43be2f085e31f3e2da20b4c45f16da11ac5b9845316d616c431b8693086205a487090ed8f021e9c32a4169913e22840b481731f96260c086812f21ca3e72875c17902690d7e27f835ea1d30474326842aa1cf1a8c2e7862c81231ab4316408f811e0244012501f88be1ab480f50e580c2017401244618d4e1182818d03105c1427e0c4909ea1c717ec13750e18d2610d412d50df865214441ad50dd8d5a3c6a86dc6a121ad43660b98f92a1af05cc24650d58bd6037c0d650d38f061e14868c7b10f3a185c867c66b0af543362f281aca197140c55e50c98a062b1a609cc13219210045ee843517d543264fe844317ad304e20283ff181610d460950c781e20ff2862c5e30c250436086812ea18703140608166a1830f2c2374a29887e11042198a28a17f0f0c1fa50bd82220ac285cc469026142ce2ba809f0765401e06f9006a14305ac348909380fa3eba291c78d2141148629084a70a4541ce03e816b20e6422e74a80a8a0f3037c2f5814b0e460962373c6e7015141de1e183f8a0e3136c2ef506f87960f62836c16f20e51d763ae87848cdb037c336506981e20fea392c0e707f519b623b82cd0bd6080412c87250cd9408e17c82f70851401e2f582588eb741b43ad47618d821d825a0c11702cd2cf680c80aa9673039c7b84b3587863c9a593c6cd0e8d2c7635e874082fb05f48374b0f85aa422a0c3c187092d2bf61bb8491091e0534337842c95a71cbc083863702960fa42074a579ece078a4e8c0e501f5124e24989d103ee07c40fd8b0f15a6295c59e8afd08ca2ce40ba907f16392bf624981f7161e27440bc9079168127464e8849303ee2c3c0fd8b3d14ae07c45698b35164e401c59c8afd1f8e124a803c16d08822c727e3c6a720452cd64e8849315fa41a459c816f03ee))) (q (q (ReplayFast.packedGroup 6 0x17ac3ad505188b241428dec20b1e6146ee74683491d0946e6078826ea36f037c1f751b58ce61a0431451b1852a18aa6fcc699158536ae6fc8dab23623942753cea71c8a368c1178e18a367342c6c983491afd46c611782411c3d46be0a6842a8eb71d6c1d3457b8d2e15ea8d6c15704dd46ae34e848c9b5737e46d541ad8e3e06b28d4cd131c5e0d24721474f80720c1a1a8c74f06a1469e078826ca34b00e40d141ab89d206aa8d1c14f07f546866fa822b1d591cce3b78732a33f11a481f519d806244cc36481a0a3370904881519984fa2d428cbca8304f6298a8cac04f0375464e14e8520a3233cf41374fd38d323f4a8c7ce3f1c5e0d1c689518d80a63d723dac0f307f51d3e3a787b4a317430c1e64fd3880a3f4c24651898bca185a7c8c35700923e422bdc57b0c2e461e3d8879aa2c701241984fcf816e3f3a0cec59d03391c1611387048dd70bbc375507988ee41e289cc06b22c53c8601a8f20a1f7157c89c4f29a1f63ca20c9c22f0325384e16c8e129d6313ac758517b818645ea8b9c17322e5461601881a0996f132c65b508789ce421a847c08d211d418608590609ea70b447a942eb89a60baa38bc0390e2d460e22d84908f7706443dd500b8d52402a175c03905d522de8c19185116e0ad44125185856e0b0c4045183913e236415e880aa207134c8815181882a0e1a834c5fd20d145fe27584ed0d19445e26c911684b3179412c4eb18a5a13542624e1d89e60cc26e2c04d02cd369e70e8dc5044a369a70ec23b044e3872694cd291d6246041a18ed89d6345fc6954d299d6245fc6944eb1a3023b1a753ceb1045609047534eb19bde08b46e04df99bf23ac41208dc69bf308b41158df8a3030d2419e8eeaa2ff34ec19d8d2e800345f46468cbf193232bc1518251000145f664681c3037e32fa8bdc15d02b616a410e5005880240128bcc7790ec945de68a8d21844a34828bac2b3056a27322b6c56d09892bf62258afca2e7022484590088f9b1a843e65171811615741d3441d80e610741c351038072440a8b7c6a30c512d060bf87cb21ca11f45a0516182f63d6a8a6c5d70c5d443e2ae914ca18b05cc87050058d3243127fbc03504823caa7e7c597040d3df623d847d17b227fc2218bde997b09041178c68996f0cec80240cb819633a2319c40b07222832065c0cb0c661b161ea8cec8c67126419f80cb08f611fc0aa815d08fa10c431983e50d8a04c464a8bef17e210ec6044bef88fe11f4220843717dd325623d847f08fa282c50e8433143d1b161f2843108fe05540ae8c9502621b1264ac3e508f611fc23e830917a210dc5e946c5861227f2319c0cb07a6338a065cc5d1992132c24c9141191e00dc18287470dc21bdc8a88cb722ae169436280b50172325463c80cb0c66073465e825d1e47090c10d46c58996323c7e7822102c605543624cb7893233248a084cb196e31347e74cb7816a322c65646c58d8a03ea656c0b9016e32a264ac0d5019a088405a80b7191632a463c85a5043608d412e8cbc99270a4c07d4c8b88fe11f4644c5a30799321e2d285de990b00d479181a298fb3e340694c67825631f2626c227047631a2613c43d143d1eb60c687ad1efa1eea362c67d02ba011c12e8c4f09660ac410c44e184ba0a7a24cc49919a9128601a8cac893311fc2408fe5191d001627084e709ca1b14613916118ba139c27286c5184e00142708c8b18ce08ac11a84a10932321a615c3cd07b91b1602a9150894311fc2408c84800b139427380051925016e88481a2800b13942738005192a1284644805b18b9128627284e7000a325465b8c9109c2058c0aa80f9051e45747dd8c8a8933011c627405b8c0e126425083451fed001627284e7093211fc23e800518560f4c2d18c4d19120f341a280b51f9d0016887917118ce139c2728c270696126401581cf03461bd436f86c500b600148b751719922139427384a109c245746458fbb008e313c1278ca118ce02f4103871b0dbe45be62e916d806a0342887c49919120d148008c4c9923058c0aa80fa990b32847f28c84985711fc2408c911fca335a613c47f090230ac7f28c26996f16c427284e70cea1a0c27f8629221e324a643c47f090232dc7f28c8698cf11fc2408c66a2d711fc2409142a2d30f946055141867e0cec6654f1382e63c4a60dca33183610dc6104fe38572450258ecb1d0609319e27384e518ce3f946384c5782ea1a841708f4d1fc5313623f848109ce13946268fe518ad459e509843717f94596502843717c5334e23d847f08fa30546058bf707fe0c245ee4c2d985a457466947618ec20e92832c08b02e6336683280aa991311fc24084e709ca32247f28cc0992711fc2408c931fca336264ac47f090232547f28cda9e6f133479b5163825a020a7f8c7b10f1d0c7e02084e9063d3cae2ca8ff11e553f4e7e98616a2c301247bb515f8dc203328aec47f090201241aa832ea2b712e41e64c3b98761d1a8acc5a50439455e23f847d1ed940d601c9035060d45562ed86609fe33fc42df515382de452c12d476b9f1a03323a0c76b0e8145460b1815501f1453e34f855d02e240ae81582e0a29b1a74804914ba036160a815d02b0e6d2ab6201840515593db617c8f6ca29309040d1514788fa12048a2c5310701450e024832ea27b193408e82b0a097014c82550c78d56) (ReplayFast.packedGroup 6 0x4a2e53589a7056a29da944c9a5150e0af45345229856e28ca905d22924154a1e34e8693177d473e5f28b93058628025aec5070afd15de2bb8b5c9fef13447fb43c58bea0f125dbc697176d471e2c391cea38b17d48e2505f8ac6417a8d3c5f7238d414632090508c3317d430c518d8bfa469a889c4fb23192b4e23a8ad28ec311e43b050a98172444a6b6c2d121512d762ed824c96af35b45ae8b5717492d7613c828516b92d5e13e8b4894bb29745ab827d050a2d1a558caad15612d5e5ab8279172d49262c39248a50b1414284928397c22f6c21b8a02a5034a040e681c71c094a0672681bf1cfd49fe27984c4a4fb3afc73481c31c493bde76f8d97071e3bda93dce7d037e390a93cc1c7039a381a8b3c3931ae52fde8b38bf69cd739ac76281c31c5115de0fd8576a4ef13ac26c851ca4eb074c8f5c6fd0e6947a68f489a896ff2e8c5bf82b5142147a653682b514f115de2bb925f24d615c42a78553222a14b48f4824323d547a62ed824aa04347a479345778ce640cc2bb46899dd63b1c19f8ed88aef4084340926b249248fc92f8e1d0e4a23bc07985530a9e445492f86811c3a1c9434480af03e215dc5a085db24e70f747b6824aa043497c9358e1d0a9e154c88a9249067619cc819828f24d6492433d925f0ce61a1c79481f70d0248fc9378557204149c676a83931b1d38760248e1ca4df38fc73c81c31e013bae19c83451dd549b66c78eef071e3b528cece3f1cf2363c7448f01099a070c8ce526b80ca497a934c32320d1499e21b8b90a4cb011c927526382ae10aa930c38d1b1136be5b081271b0b367c6d781c31bb9359601b80391b45355e7178e6f03863b625b0cd651aae070c6c2457b8a0a15ea5a7cb4f04f20a145b0525f82fe497691680f8a4ab0ad45be4d179a2e49540e781c11d0113d627a81b6a03b1a7480e8580a4b714146fa4a5d94ee2a5413d8a5c9a87350c91c525984163f6a922d24515053fb653b87cd152135b65518a7904f6297a5dccd411a36070c68a4b4f977209f45a74d5f9502298413d8abe9a871e8c91b4d1d9fda329a68bcd1d1a2e070c6a14d0d9abe07046b64d079a0e070c68652579abe07246a952559c9e072470350ad9962134c01c90ac9ca3133c72852539962419c1755251849a0974125524f89ea3d72926c4f503d63d72844c1c3211116fe2cb85bea49716542df4ccd8a0a3332924c4eb248f135428e524594e20ad44d952439a6e073c71f5241a32e2b0a68cca8113620ad45374ab1952a2a442008a8c955b2ab455841c5a482071468c8d12838b07140e58e02a48339a471281c11a452bc691e8af09a3306fc68c5021952a29dc5498a910d3605d4810523f8ba245ba600c5090a0e300291ed23d0392073c701523d9c86070473e51bba376347a91dc0371f1d333634d8ccd05c1452e8d58503229548e634f82e0a1df134c87752378d3e160291ad01b0afd48ce8428f48a4631a74810522f8ba218b2916c14f02be02ca915c2f505e60d72914d229056e0b0c4f05229970a0ad45175227818e0f72912c637020e10f42075223843e092a902d07708dd2e2608b920493cb2e2415b82c313c92e2651a82b51711488626d8c86a43f0e3c75b51cd8c32473290ec43f04b526464a18990a437055c0af80751c413336666861493072644162896e831f01040c749439286251415e89828b931724125521985720aec4fb470f8e1e1c828f2d1e5174d250e15b82c31285485e11d8dee9d833afc3038ec0a42b3aec78186091e01484e296855495bf10d44f74ad595be2b2415d8ad4a423153c26251f1841647c415751a3a3463c6a4bec97d05820b0c49f497d92a60afc4be520f829a1252615c44f18553abe1e1846e9bef37dc727822b1d5d48361008b5a8aef12dc25e8576a41727c45b682bd1775481e9038a1524130adc4ef520785860ad45c149dd856e2772902c3cb085d480e2d2821a982302541d74b6f98222c345b782b913e52ede34c869b176d2ece21b8bb2a4030f1c1fc4b17963e2c6421a8b16a343468472651ff9eda0f6a773c9cb139a10d44e9433d9a6e3b5419e8ee6a3fb34dc76a83491e01306621b8c18a3f713cc19651f9977e27cc15e8b6ea3ef27dc21b8bb493cf0acc15f82c113cd47d62d291ea91df23bc48ac91523ea100447048ef91de24ba8fac405122928861ff8a2091df246c1ff88ee922b245420188e6971f10142008b8e845308a424951cf89aa473a8f9c445087a2fd2608cc11139e0ad457d4c11857e0acc4f145338a660e125f3c8b9101e0afc43540a1801600340504ab1957e0ffc55847b5a2c61ed25eacbd518220ffc5f34bd5880a10045ea51f182ae09aa8f7c3d907c2168c2ef51ed85f20bcc1eb51eba3920f728f4c0f1239209ba8f3c437020e1b8a8f2c43d173d478e227842aa3c330cc1ad51df83524352896c6730d0244b23aec3150eba12328eec4eb0a391d763ae905ea38f0a3c8e351db896612e42bb51d984d609a40768f5c878b0f141fc51d786120f828eac3c906ee109a8e9c469026d4746275851aa39f13ac28c456d8ae215b28e6c4c523970be417a83f4a393065c17c85af0989471e10690568ccb16bc1ee4619878a3e7a30ac6190cca18528e2c3c507e9470e1e28f26a38305bc4a2433b9e023b5419d8ee6a0c341848dfd0a3211d1d6e04680df062a)) (q (ReplayFast.packedGroup 6 0x115422688bf119e3c4e03e8f12a74b234c9d282f305ea4cec1ad53a5a7424e9446153a18aea4e829d2c055218a035446753a3914218dc82e88caa18b022c0b980ab0da61e1480490c520da10c4465902310194e8617a82f7013e0ed2998c5690759408e08990229e2f027c78b524d84164cc2076c2950be60b5c135826902c603b4926868ca73f0a5c4e8539d8716440a57fc2c3137d279e4df89e715fd4e6e8818eb2a6d7197432c868c820b04149b553998586269a9cbc9a905862a929cac4f70bfa44929c9c2931fa94e46149918ca71f046403a538d89ee17c4892538b8a5a14bc3465389858624f2898c4d32261408619385fd20414e1e90c8168a70b15442a084c49ddf2a1453982b7158d3a267818de91dde38fc3d68e88a707195c32c83e0a667196c32e83e0a45317cc87351f99a120e6c1f04b8787624cca4f1d1f92452278c1618b86a4530ad49145135895244d29c0c235222148062f89200a6ff1a043398630a6931abc9a4537d85b2025c039816683273c240c98ea496e70b145b9537b88de10541ee5379971211ba8e1c2f5064e470c262537785ea0c9c30c84c492af256413d8956999f2a0413d8a6083bf0a8c66781dea6eb0e6c88c511189a6444263ec0b718f94dce32f9310a6e317c41fc536f82de10dc12d536d888240729b5c63b21692ba613e8ae89f0319547c0857ca6d303948ca5003a006000a8dcc5fd23714cce9998fe4801b00540068066883714d420d8386a6cf12cc2558518a6cb1b7c001535fa6be48e29b1c15f02a2018c07c53618be64b429afc7370f3a4d7634f92d6a12705ac8494fb18d5e3ec285ac16f086e3dfc85a840ea6b71eb47464f979f2e177a4edc3d5026526fe4df89e72432276a9acc06d025a0e440415357873a445a848c47f21214d562d4821ea30312ac2aa4d0987c246041ee40ad8172128411d849d1a11029e053813f0159434634b873521a21cda9a9c5b50ca94d460ab82aea69f10cc1b4934a967b05c40458b3d22e14d2e12d90b50821078e2af81a92696078a91ad23520114c3e357930ea69b3d7c84741358226116409a534b8e1e095a831c1a90112157c3e4906301554d2614a93478be618c29a2c8bf117a00929a1c50503a5081e05e8206a68313340cf5011a02238da99fc531070d487e6b9921f1d654ae695c839e9ca3132c728407f80620694364807ea67b13542aa84b10952146a99dc4b5095a146a99cc4b7095e146a99bc4bd095e155299ac4bb095a1552999cf2716a54cc62f9826aa65f136427783530a3d4cb6087812ea657070c7905329805e049c0415327857a2d923adc5630eb542fe2e890be964f2c9c180532588fe12041a9832ca64711f424083992289016e268805b24954c8626e9118822f045c064531f8846107c1ec4f4da58e3d3491c46e781121b9a98ec5d30b8a131298dc2d90ae61a32196c4ef06594c5e248814d07a64c5a98cc5a31f3d4c5e215866f091d471608d91c4a62b039c7b9531388b64bb2988c4db0aa94c3e14a9160a61b4bfc262837d08594c2e08e93098c9a0aba7d8c29d1f613dc62f88f70a60f0e6c96152f785ee136c97b5305a5c2168c2cf816107f14b2e339867125954c0e33983aca38b045c01250bf8d460a6c316437f8786471485f83f70cf217e40ab80ef098a0dfc21753018ad24772961d2c3098940de3539036a0bb047482e52ff8c8a192426252fd8ad23c5297dc095076517d627685f509894be62978531084d4bde29884c4a5eb00c43cf52f388924bb2978c03b06aa4a8a8bcc6ed03411dde09483bd22f2111a3a4c129088d0ef623a847701720ef21b9c3730e921dda977c5f11f3d081e2ce82068b9b01747da41e7811a079a2e1c5c30b9a15b2975c2d70be61a3282dc53b20b5014e02992eaa5db060c24845138a26143c26252eb89f60cc2974c5f907f54b9e17c83c71fd14b9625884a90a3d1eae26887aaa5c716ac2d3868c87fb17d434685ab07f94b862d0859f0d19475632291d4a09b05c482652df8ac606a43e452338d4248ca96ec4d50a314b6e34f923382ea48ca96cc5ef0bda1312908c53f24214b5e2ae8580a06305c481852d582e2022c34f855d20294b4e14d8520a5a30a5c79a52cf8be218a2966c4310f994b2e1918f7102be0eca964c517218d40c681880aaa58b144496252c78d3a435a65ac699050232d480252c58a2a18fa867c32321651c2e282869701123d543858f528c1f1a5c86b87830f0a1ec43ce90cf0c1d4b0e00f8386a583170c8b752bf8be20fea336c2730cd94af6356848ea577157c044909ca57314c41c452b7865a47ec95ac4f70d194ace8bf8518a11b43c484652b19f3a04c2957c50314a94a560ca81eca0eb41d41374c8987c232241ec404d809a0cba846cb9905662dea0f3c563211a4a540f352ada06202a2955c505229d4aa62d2821ea54f019c021804907654a961968333009a3c52951c04900cd33361428ccca5430a648b051918cde19e4316514b8d2e452a078c0f120d23c9c8899190a53f0604173529d8cf24a6e2e7916ea10b1a6c0ba8f49080a421294cc5130a1e18fa94bc0e504dd4a563af8710a527032c67940d583064372067c4d30172442a001c0d50006033a948c4ef06ae1472947c4d5096214bc7ba851aa2a71a748a949a3856e268a946c4dd073a155293fc2f524fd) (ReplayFast.packedGroup 6 0x4e17482f305ea0cec1748337005a006c25684b50026130a143c2cf05960a1a261d13f00cd1216269903485d30ba417982f724d911b60fc8020871b2bfc4f3431f9dee0e3476683911b050ba671f846d05d20bac242823b063e43bc261846710260afc0108fb103f223f499d925b11f5130e11d8231003612b425a8da71f9a373c6438c4f0c4a36cc0e18df4890b21bc233880505e60bd417b82f911020af4161886506be008482e884b10ee0b442618f6f10f613a48818ec9090a3b72274c69323cd130e044808d0fba198c439448585ea0be406b83ed07ee21d218fc2f31bb50bae17982f907b10ba671f82f305ee0c7c1748ecd05d61d1c37b8cb10476378a18fc2f305f23b7417587470dee32c411d8df085d338fc236848505d211a443742e9831a12fc01182e905e60bd417b82f9046208ec2348ddb1b4e373c6ef84d305d6087410d873f0e8a417461b825d0d7623d44798db3077213a418f836f0dd1121617982f720461214205839f11e912161798edf05d61d1c37b8cb1047637ca236c46d044242b471f446d85e63b521c6c38d0726362a016c2f305ea0cf40164269841609a4133867926a100b691584ad096a00b42618d3708da163428e446d88da20dc0e0ce7f03823932236c83708ab073c0e48e04805b34dc016828f24563aec41b81cb1c7d00b691582f3005a34b47188455106e0bcc0e784851dc11156179886b097e008c10d8e990456376a016d22b10d612fc011802d0436369a016d22b08aa00b4435846d0a3e09fc41b451f9e8a0082236ce2705f2391c17b8e3910d620dc28f82b308da102c471451f895a12d41af80211fce0a54702851f03923932236c86b05b60b0462b8be711e211944734455a45600b44358455044a11b222ad22b005a115489881cf039607042428ec304ba39fa242c4ad096a147428f81f325a111b625684b52262073c0e08ead1cc214740f98fe688ab12fc011821b08aa20dc0e084c31cc11156112886a805b48ac43584bf00463454016821b1a4100b668a84551a4a134c016922b10d645dc91582f505f230dc47082f71a6a34fc69887d3097e008c174825d043a346c150804111c60eec182873f0d761ae41b8831e88ab48ac43582351a2100b601680391a29103e351922e831f13a40c7417d88664182010c485119e103c0be88db0046006c01080130cc6230c32a93450f661154406816f2755115622a802105e611b495c47b382fa236c00d80130046008420786630caa4d1422a82f308624ae222ac45519dd198e17a82f7182119560be88db0caa232c2288cee8cab121446188cf02fa236c1af885308660da484790610eb21d5c450876f0efe195484d880c8cab1ecc331936e890b103c0be8fc711b5103e1af81fd02fa152446d43eb81120d860b980a882fb05f4467869307d62034443835f10a60b4443487e72046232c21a87bf218a235c1b088c7117219543e387870e5e096c242813b07cf0f9c20748b98fce0bcc17c88b88f7f1a4c23982f305f21e343df8655117316c41eb47e7a13a22fc0be88cf1e3e234c17982f505ee49b480c87e71172235c879c51706b5422e845825aa13b0fac84e4f1f82fa233c78f843106be214c2af8693110e16043cc87a70caa16c47e64f1f8af2194417982f7073e4cd20bec3eb101a118c22f83eb101a19440be933487d746fc1f59313119d221e17b82f90c724e8a1f5c86907d6235c34790c506be214c16882f705f211cc0b784430fce12243bf87870f2243cc9d1486986be214c17a82f70aae158c1d688c28fcf100423088c687d71f9c1af885305a24ec446784730d2605bc2218361118e21a446581070c6e221c80c8ad311721e849d688c30ac61e441f383eb1e3e103a9d6c2f305ea0bdc1ad83ad09fe145c2ab858311a5221e1b088c706be214c16891e701be221c968c5f31fce4b423f3c35f10a60bd417b8089011a4eb43f34869a37e0bcc17b82f920ba113c43485d707ad21a645082bb10d14ec68df86ad207546fe45f835f10a60bd417b82f9057a228482e91bf11864ebc46990a118221f9a8dfc8cb117e11141af885306d246fc7ab53af85ea0bdc99853ad9822230a9d5c54711a6157480e435f83e20d7a9d4c69720294e9e369878504b54056045855d0a0a40529d2c2630375495e0b9901c91c70bdc17c88a320ba238a686d257039e34328f6c14d1eb5472e8e5892f0d3a24d28e5c6970d3224aa8a5c1732461443e0bd82e686bf07bc1af4cef85ee0be467750a3a09e428c3d950c585ea0be42f285e3110e30dc463435f83e60d7a84ec4691019406617c840507fe235c97788c6906b10148a5446185ea0be4226c0e707ed0d7e1af883486c317c48e5435fa742230c469855d0fce022c17982f520320d8446d8691089a4314467933508c202ac84e86d511721e841af858288c305ac231880c889b406423087e686c3406446987e706c2232c226846180b248ac45c4361a032234c3f393a111860bcc17a846100b222e481b88cf06c213fc99d910f086247b2230c8d32742230c2ae808b08c1406646987e72742230c2ae808b0036004c02a8067274a236c22688cb08c34e9c46784650306118440688bf02d60da40559019209d4e9e0b9869d01561b4c36a87850f4240242c184310a0a235c8f6c5cf23d9113617b82f920a2190440684270862)))) (q (q (ReplayFast.packedGroup 6 0xbce0bb812f052b055c07d41878e820c02059c5050f25008e14c8f5a80430be417983dd00460a5401080b3030e197c1c5933505ea175c497846d12660b0c331881a85eb12fc17982f521e641c2011c295004202cc1c5818707c6008c0ff82f705f223bc7e288970e061d6443d8201115e4174858846e852b0084059838b030e0f8c01182f305f20ffc14a88ef06be0e8c32f83dc874707fc7e2888908de102447182010eb221aa1afc1ff1f8a22240bb875910d63fe410088a2852b02cc25684bb07160a543818554816702cc2c6835f07460fa21afc0b3030e00841af88e70b1a4ebc483831505e60bd47758ec686bf0a54059c3e9030e008417982f506be02cc1d1835b07c623bc233846912661b9440d43a380420ffc0c383e305e60bd41ad88ef08ce11a447886e5101d0d7e0c380211256100449a846708d224e4372881e8167061c1d180b310ae13fc1f4802105ea0bdc1af8c11120e023420687a107cd103617a82f71822241c179875f20521d8447343e787ce15f4348846712650d7e16884ff0fea0224218857f08ce11a422787a11266206c490816b15a502ce0c383a307ce13fc01093a106be241c34f80b30fea022c2c192d50f4201543af922b2052239a059c093095a12d40bf80b300ca14721f3c55d0abe241c9d08856874713fc1f48021004607fc218840d246a1a74200847708620bd417b87f91f8a119c234844f0fc21ff43eb87f1059e037c2f5816f0c6e041c1d187ed075e0eb4042855707cd0e8e34e855d074510363d984c287d3061c010802305e60be447b840111fa19a448081ff1f8a22341f4846f0eb205dc43782011ff2229a1f4c2f705f2417422988a7057a204a0c3c18700421b9c1f4840308b6035447e43e988b62372010c46100410e8e3c8878726dd0a5617a82f30b1a0d6a0c3c6b105e612d417a80d51f660d6a010c0210e062472010c2950042061c40a802303fe0ba4162887485d30a641224295830e205438182c31239061e011846b123a061c3ac8875058200849878891040222ac088817b025d061e48e84bf095a0ba2011c4bf095a11840c38023102a11ac48e829505d305dc0978fcd02ae04442ef80fb0caa22aa14ac46b123a1d6420688748047061c174829507d2198c25f84ad004624ec0bb8fcd025e177c0ab811101f6195445a402387d2061c17482950eb2008c44081771f6204bc0108111056e2192011c759097e008c1d1821b02ee4e7a206c2c108191d662eb8fcc8cc712fc2568601080224cc0bb812f1f9a055c08885df01f622bc32ac299056e00821f4c18705d211ac14ac2f305f2206c2008823052a19a441342e988b6117432a429585e60be47d88021058220142eb83dc84d30a647c2418784d20a540c3840307d2198c09382e90dcf11741c586558d624cd2174c45b08ba21bc48082c31f9a0ba401082431f090fa615f8f6f004109a614a81870806100423b846105ea0be448a8655020e09a43b78663057e1d641af802107ca0fa442b81f7187e1fd40b586e68edf01f43d987f484d3100447b8467126610042018601057a0b1416188af10f6198c1af8021024e215c7f38299108207e4134892b2676225c28281a91b6d061e14a8461030e24543b788f30c020bcc17a835b0a964cea3b7c12105ee0be41c58703123a11bc82e82bd11551c0e32f8fcc830f061c22e891c830f194422d88f30e061fbc0c393348e071c0c48b90a105860d7c42a4703858611b2261c4ad096a44fa1d1c2e90476130a14ac29508b61174381835f00420e8c7d888fd10ba07e40fb893521421fe21d1cfb112750a5623082f705f20e8c14a891120ba114445582bd12390a561d182f505f219541ff82950cc61d641f28d59047635323accd5d04763542331c2f305f2198c1f28d5d215a3602331c2f305ea35f48568d58852b049c1ff84bf00460bcc17a82f705f2198c1f282e91b423754269912704420afc118821b043a008414a8dc88cc70ffc09384bf00460bcc17b82f905d237646d290ad04420afc118821b043a00846e68295a0ba0a54492465585ee0be4490905d08a222bc15e893287470e8c32a892f120e3ec401093a110ae0b0c499846711ee1524495869f0cc6424c3fa465588c2041c1d187590caa1dba3d9c0652455195632a87028edf1a840b78431121a198c9d087f910ba0b0c49d846711fa01f44bd475982de0bd417b835f00421dbc7d8885d121a198c0c082d10eb202243d993031eb51ece138829320f2226a3b7c7b300411ba603e91728747118421883a308ce1ba4381835f00421dbc3d9cfb112351dbe0fc81f70eb2022c7d8816f020e217449a91cb12760b442b1863707ce0fa485a476180ca0d723accfb10ff11c0e16182bf127622042eb829b04991ba649789330dcb0b0c20643e788ea052c37287910ede0f9a1d1c40902421184218846f074624bc32ac5cf1f9910367d8802087470bcc17c83a30cd223f21d1c16f020e0e8c010840d1f62195448d43a386d205bc08386a104b61dfc3b686e90eae0e8a374c2f305f2246c334c5cf07b910361af80211f6221721d1c411081a19a41f283a28cab0da4168908f0ac602343ac87610ede0fa4206451f86d23d5a261c2f505f2386c1f28e1685d30bd417c8dc307ca36fa104c15d0d1902f626991a4805b02f415182090e063e6200dc1110555) (q (ReplayFast.packedGroup 6 0x221416188068faf20cc16187fe8f8f10c421a84951031006e0fb801a8ed7065c0ca82ad055619e48d643a5803202246b683a50dce1d8632a88068dcf05ec85243a58caa224a00dc1f91f620e9432a86e7108e006c41646e7895e13042ef87610dce1f6a3b0c1971d4d1b9e00c887d09261c2c4304655832e06549c9401b832e0aec162883100361ffa28dcfb10a35160e2828582874b065c1744023851e065c0ca8fd4803f039c95f40198032008c00f81f10fb1007e00f8019004607bc419401f8046006432a808b003e008c00c86e7056a0adc2ae88470ffe1d841d287570f2e4d723b0c36720a220f41b4855310711b9e0f98842803f008c00c801e8cab1d8441d401f8fae20c200cc02303e6008c0f881970032088c00f83350dce4ce219ac655032a0cd493e46e7832e3ec443385d7048d0cd60ca927a803f006432a801f066919560ca84ff24fa071c0e68e02866b00640ca81971faa226413c87f4803f06540cb81c51faa01540118761003e09e43ef92d5111d007e16d80230fae1d840cb8e8f1d061954151914f115100663f58019052e4ce200cc01900461d8425b8197032a1fac8dc83350fc21f7413887f5097a007c3b5838500222bc491e806701e60a4c147936104de0d6c33c87f31d4e276c1e983d5084e1b9c460855d0fd91b9e3e380230ec21b9a3f9c2710046204c40a87da8fd709c43fa80230fae1f1c3b0819503de1ff491e880d101e204c400829b0dcf20543f987eb0dce1fda40ac69f0ec205c48188805010a242c94a85050aae12b2409c7c700461d843f288c1119a219c34e81730536405446a480f8442200444f8201110920360cb81951cbe38640e18ea490031a7c40088050fc60acc3ed4805811640c23fec27100461d8425b84ff26723d6432a829b0ffa453c400c8a9056621c23fec1971d4e219a3fac02303de1f1c494876b11f2008c3eb84bd0ec2007c1c287f511a21f342208433103a414449146558f8e008c3b087f30fd619543f2476b804607bc3b547f186120d6a3b5c76b00461f5c2a988b68f67206415a88ac8ed71fc43e380230ec21dac2a987f50f6623343fcc8ad056e24c23d9c7b30fca1f8c15b87fa8f67065c0b987f904e2088c12287b28ff31fe43fe88c10aba41fc80e47fd9a860adc2ae890e8ff322a49af889e8feb234445882b7126d1fc60f880228fdf05d480e47ed8f8e234440588c9119a10dc0b7901c8fcf05c491c47e1832e06540a7815120e91f760cb819502ae056483a47c78fba0654011867303da05448c187c68fbb40ec3e347d7832e0aac15681590cf64a523e3c02303e61f1a3e9cd0d1a0e34123e3c4af097a40dc2aa47bf82be07b23d9c86710fe0adc431479180b234ea3b0c09f0aea4a523aec3692145008e0cb87610f221d74427802304962122011c023056621423c8c0230f2221423b0c02310a21d843c8c85f05860adc400876b109d1dbe0cb827104891dae0cb801a8ec3008c42881971fb6213c15985db109112d60a78f5a8047008c4278197096a1d8442481f910b220a47d8829310b64ce442685050402387c11d8dc68ec30a6425ac197096a091442444b58046213c15c82bb1002443c42f4023832e12d4155814d055a19bc01144b5832e006c40088491fb60b1442f411d823a12d23aec1971fb51d662b781ec8e831a6c818470381ce060414e80fa8dcf141432a46e58cf219c48f682ae87df0fbc86d45338aea14ca334c96712c210044b146638026173c33c92c522dd19560ba855d095919365f28a01087a2f62324d04b272a3cd22cec0370b3919162f784fc8b3b1dac182437d96321f34580433d8076019a18fc33d06fa0c7c19c8d2e82cb0594287c15102b204ba25fc6a1206105a6009905a82cb004c0b4856902be1204355816525de4b8c95f832b052e0a6c09c85f10d1a05642a4850f097e416a287c53b09870aac32744bb858228521d5c46f191105a62a4854b02d10df6695831f86820d1c763416981aa05a42b4809d01320594240831f1eea145c2878333075a14d41c3431f802603540b481590a8a14ec18f867925b20ac41d5431f802615a404c86ab012a14ec1c383ad0a8a0a5c14d816502be05440ac84810d1a0c7c32382ab032e086c262800f064a4a9c07c431f8d1a193c970862882d3152c009837d097e12ec26186790c921914289829b052e1934355829d04e218a418f89bf0862482c3e68169270e15f615e8b10863f004c0ac84290ad2027c04e81b520b613f41e98325137e482c2be831f08820e346b5928915aa06a45a383ff169915f61c68b0324322d92261c01306fa12fc25d85690d56027404c816502be05440ac8481085a1a342a5849726f200949b180f9271a0eb225dc159097512fe1be8159096a0eac25dc64108a210b225ac19726110eae14e88b686fb004c2b486ab053a0594240837d07561a342f785ed0a8a1524262913d116d0eae00983ab0ad2027c14b809d036a0a7433c86410c9a163427e8545116e4bfa056c127015912b634f902a891313542aa446d8abe4d3491b44618cf61982206c6af22c10fbe74a837487d31a4c24443e787de050c80943bb8bca09ec30943a382164d3a18dc31b077600221afc27120090be60ba8cb485ef082c12240218ac61d72009c02100250bae13a91de8043008417542f5852e48a2016c59d0059) (ReplayFast.packedGroup 6 0x6c2328928823b0b7c09f80d90046006c0cb8fdb003235b4232813f003248dc3cb8f6703ca0b7c0ba814105a2065c0ca88ad112a0a9c072826f0bc2148a06cc0230012006c0fd81f7032e3f6c00c8843106220cc2af82b3105a1dbc6a1817501b1036e0cb819504e23f544428275048a219a004c19d023a002400c819700363f6c3f188b110621954441870b1f6222ca004c01b0046047435492a1023a091c004884301b6195444c40db8032065c0ca8201035237f411d8dac8013047400d8023221e091c00c8197032a12dc00487d90caa1f7c10081a91bfa08f47328f591cc614147d887f680130064011801b023a05ec09a8247216e002432a88931116299423288948013004c00c8089098212dc25784bd2586006c011910f04e208040f18255001220f441c8a6501b3119441f4009840200641688197031606540d48f531906394c6fe8e5d0e1a1c440ec81d7054a066c0cc82ef0e3e052c12b80db01b217a42f3800884ab0064044801b0046443c138813d074a06a47a9870f04a90e967d8884483c717940f183a5003211d4385883c83c7006431d82a703c620f21d2c5e50d2e00642af82d10f1a1e5c87b424780321f6c43e811d105a1954430870b1f62124a040d0370035008e00c81e10046067404081fc8047006c7e38022823b00640f081fc8103006c83e8023832e006c7ed8023010222b440c82b9201621e2040c081004606740cb801b1fb622c440e82b9201621f2040c69d0032157c389802305b6006c2a9901d01021ccc408812d1f5d0206389802303ee00642af901d08621a7422084330faa0e943ff40238046006c4668713033a234400c855f0aa6146c80e4023833a008c08e819700363f6c00c82d10f6611cc38986a10aa60204404881d054e0acc2af88030a4617842f290bf1041020600c82b51162091c4524023832e006c7ed80230102118c0fc88851016158444f40818046065c00d8fdb115a206444a88cd0572020443c44638046065c00d8fdb0ec2118c458889911a20ae443e8081851a0202231c0230ec204740cb801b1fb600642af8705113e0a8c41984630a36454c27f880c8e0b065c00d8fdb0caa220c80587048ec31d8440540238036065c7ed876b1012201c159802310051dae00d81971fb60ad415f88830046218a399c8bd03ee1fa2389c17502e605bc40581f70fa9146e40584411179020600d81970101047608e81f9023a006428d883f108607dc2af869d0fb2429c7c1451b8a360472382c8070572218228dc4af032a12dc7078e590386146c746411d8032047440588cd02de067423188d1048e22f22b0c197032a3f5414782b910cd047600d8549023a0ad43ff82b31006207400c855f103205d46a182790046201a295c22d2209118e2a9801a848f157c9b6411d832e006c7ed88ad032e006c7ed8809023a00640f081fd033b152400d411d832e006c7ed889f003207ec4588831023a154c452411d8abe05bc2208f7f22a61f343bf81c714ad02062ed824680df044c229903e803701bc040801b116e047400c81e11e8207f208ec4af097a07ec2318554810301bc04087f90102006c45b84af097a04740ce8431003622dc2a5852b086610fc85d89268a5723fc15b88a4823b020408e852b0b1a1f3413883348a57006c45b84af097a067208ec847056e20c2040c01b116e12bc25e88d9119a1a4c040811d03f606768e98554823b20cc00c81e1032a1f940fe808902e6163412d923d1fe9020600c81e1086210d421f88c9117a044c2a590eb03f901be00d8197023a0ab4155876b0c6a19bc081814d0222067446c8847113a249c412827902da01bc2958081082114ae3ba873b1e9248e44988497126d02062188437092a24c2037c19d108e1dac44e8197055604444128367003206a400d88d9029a04740ca82bf00de37ec6b0812d0102396c36587f30dea32c472a406f833a006c0cb82ab0222209415088470ed622741b38019035206547cc852b00de1c1c365856101021c146b14081895e12f401880810aaa23fc0fd807d0ff515860ca84139aa6049c6cd419d8036065c15581110fae1dac3ee87e11016006408e88170352053408182ad0cde18d4150819d06ce1fac24a8819086a1e243999042833b065c0ca819d0fea354a0cec80b0582006440b8197032a1fb43fe80310f8e395c72e806b1f46126c2b0819d00fe104c3e487130ee91f1e01881951f3201b43e38e5b0fe63954658838f22511f1e3e388168ffb06546fd8f991c011fb640b81950e0e1c0436586ed0fda1fcc3fe87c71c0d1ff625784bd032a00c479b80810aaa20442c684391d011fb638086ed0e0e1b2c25784bd032a1fb40188cb11e6e0204738858d0aa91fb60ca8dfb1c021fb46ff47f3897a0e74946849708dd1fb61c780330de11f8600c801b032e0aac08887d70ed61f740d482ad0c6a047415081950586232421e87e10fd61fcc6fd8e011aa63e643f68707073a1b2c6ff803301011fce0cb81950fe61fd66b18d611ace14ac03787058e0a351a3f9c2c3058a006401887ed0a96020446886cb0abe1a4437a8f370f3e3e023f6c4af097a22f42aa807d03f61f92040c01903c206541c5854b03fa028c899808100da395a3f5c013098212bc25e84b7260d1f86161811d119210f400c8197055604443eb876b0fba06a40ca8d6a8fbb))) (q (q (ReplayFast.packedGroup 6 0x9ba405cc6f2656327a404c1ed03f9201e0e190ee900302cc1848337071610c46258c6f18f2319c05c87fd806e034c7c683008e7b02cc1848337071610c423f847d191202d44008c4b18de00dc39e87470dc21ff41108c6701a520063de87fd81660c2417686250862135c2a98f968f7b11fc0598309086211f464480b507b2455c11087bd18aa327c01a812b01a61b6436e87010e2a1bcc0d2849b093a077c64b47bda73a02ca372c47b08fa19347be8437086a281a336c0310f550bb67bd843108fe11f417691ff10110f7e23e847f10123db44058c5e85db31dc0598399061219b41ef84d50b1a10c41ed818d05da11fc23e851d09660f3405a8c4318ba323c66f803100da45b40208c528cdb0f7c336932519a919b63728c7101660e2c66d8cc108620f5c8ab866d19411b961ef80b3086211f424084ef1eee005495c466d845a440a2dfc4d1045a16fa264c40508022f5a1efc3df191d02f63a7906701790f7e67984c907be31dc059830919e6070c336867508f611fc341862915623402336ccf3038619b462e8241006a068c37987950dca455c61c911f188d1b9621883da8cdb33cc0e18c5d025200c412081a308e34d9437a43df99e613242188471038619b46688c3d18ba04a412083df190a455c400466d88e233cc26480b3071640d2238c431190231bc61a8c5d0f7a0f7c8ab8c6887073db41ec42cd8a06141c4da421d8dca281a100cf2f006e30ea0f3c035211103b665483e5194102ce21880ed0cfa05540ae848b026633a4059880708f611f43fe840117ed03b60598807086205540ae847d0266204a059c807086211ec0aa815d01662df440a815d1f5902ce23d8807103a2c8c2408bed03ce26640768bfd01662b9c0f781f3153e2e845fd82832555079e23d81f705662e82076c47b08fa201c5fa863b103a2c8c2408bed08fe2fc40598ae703de07cc54f8ba117f609fc34f855d197619b414b8b5a81670a84059847b100e2074591847d17ea12045f681630d06338c2058cdf03ce0e041c181a70972007410e881b194902ce23d8807103a2c8c23e8bf508fe2fc433e847122ae207c5be863b10420b345d081ef03f22b9c5fd8a9f0abe02cc6528bfd040203b45ad40b38bc61a5c059482188f6201c8ab881f16fa20741598b22903f19f40ae82ae903b10c40aa815d103a20560998814903b19f433a9154903709bc9064817954a10d454e4815900e11ec23e881317fe2fd421e8a0e9027203c50a84351419203e21b844317f12036655822b18f5202e67f824118f120264048c65189608b46284809997a32cc1158c80900f451c66f83911885200e23f847d081645a2400c0b7193d1ffe3fa8b3a899313242668c808ffb2fbc64a47fb887e1f3212ad17d04a91b964ee89e8896b17ac8db426b851a1b948f8826b0cde12d23fcd11320d11fde89e821e8feb273421e8b328fe71cdc3ce869121ed1fb62f8862c8fd705dc14a903e8fd3015407e47e582a23c6a374c4410dd11f8e1e183f68fc3060c07c47df80a237123eec5150a22118a0bcc69d207104c63549154821f05e4234810f02611f6e0bb8f95025d1f660d38fb909e24a4a3ebc2630bfd1f560bd81348f8f027401247c5851e27423e1d0e7253617347ba47b3a2260ec4029477582e63fea3b7c637086a1e343bf83e8833f08c40cf476b889212540a790768ec310fc80e475b89e64ad2009c01327091cce00992108e27004c98e471180264c32387c01325fd0dfe009837e8beb004c2fa470580264712375c0132659043e009810e8cab004c962463f80264a622f4c01325b1170e00985c28a27004c28945e78026486a2b6c0130ad917860098b408b9b004c75845ab80261f122bdc01321c9023e009808e8ac7004c7d2456180263fba295c0131fad147e0098f3a8a37004c3e144c5802618fa25ec0131c5911b60098e2081df004c077402580260092231c01309890e961cd9144871b16ac20b83cc866b00d429542ef83f6019a16fce8d0386383a152c2a511da239420088de854b0a9420283ff12310a964968403122509d63388f1a84cf019488a425780660c0212acc8d18fe071c635420982b6082206cc4ab01b1091e21c851e83cb0b6c1c640ed8d5e03b20f1c47f260907660ba8f4c83af022c826419d87fe1d6a0cdc291249906662698e508323038c2e6418b87324c820a5c5ed258104fe3509286823b113c8ea41018026078400c8fe881b730ac1f040d9896647d2010c3ff004102060c886ea80470b3c83c401b85664862004c0230102002400d855303f6028c0cb8fdb0032229439988f90566157c6a1876f10d9008e011801b08ca002406d9051010203640fd81f702f2065c7ed84af023a052c0808c11012a4a442ab8577066a09c409f88b111a20acc43e413f9a86233409f88c8829700644848905120605062af813f8866407208ec19700363f6c00c8563011a047409f88cd08da247a09fc0230032065c0ca869d203a35b421884331a1e23244498d4304e2099a08ec019116224a40be8922812b025478a40db8026006c0118553098212bc25e84b71a064b0c22c90ea8103006400481f703f60474468855f01b2036c09f8197032a020434e8d6d110a46e4072936104de231446a85e1080215ea040c00903ee0204466411d803205d40a0855f02390506011800903f6) (ReplayFast.packedGroup 6 0xb6404984990fe90086290902509e24d847c8801f096e043c41380c5161a2c2c34e8020818b12dc08785211f22007c25b84b306f6031415581e486f7023c01283cd0e0a0dec03a40c182fe0302010cb0b160e2c045828ac902de0082416c29d0d5e18b2060d19107b603ec06083cd02ae11b41bd842c9053008c41084f109d612dc2598359067a00ec0bf911707a60f540fd852126c218942e780fb02ae0584070846d08b2086c21482031f1510a61bd8428904f267c4e089bd139e271c4dc8cfd1399008e1ac833d0046175c0fd852080470d6419e803b104212dc27884b302fe008c29092d326c243f48c8846d01c23ef410f824880470d640114825888610d44ff4823822a0092410c359067a136489f481f82720f6a400c4d906b24c0401d8800903701cc1c3468989aa4dd219dc6890675204e0a8900c901b0b5c0728166901705fc04981669007074c8f58f4890034bec953426b841609aa3fac3cd02021c140b347dfa32e0a148cc47d983061f0e07380fa8e9f134c3a747bd820207b2027c04f0096059a3d2c0c70b5e3112074d0e301d20f323adc5f323611d2e12090ac8a37146c244473f8be218c239ec11902cd1c6634084f7012a0cc2372ca5b148a124c13d8a48800b00143ef46c5800a1d6a35dc0050f851a36002937c8d1700149c54687800a4daa341c00526a919f6002931a87fb00141fe4675800a4aca30dc00525c516fe00292e08b53001495b45a7800a3f022cec005251d151e00292ea8a7300148bf450d800a16a224cc005218512060028b0e88ff00147dc447d800a3ca223dc0051ee91166002861a881700147a143e5800a1a320b3c00502cd0f7e0898459207d0e0e00292e323150da62f4862c865b2a2c5448a3b152229ac0be8a8e864300140ca86570cb614f47dc8462860b28a440941ab8966169c0b1d05304dd048e2658304800b33a4091816319e61264002834518ee00140d581c32221058e8a884811f223352091c0050672001462e812309a631da002d151000a33b433a847f0d0611f42408163199245741d2839d26ae0f3c679862919f2335466f8ce919c6181c1f28bf318160da4602407f824e01fa186c4b30956147217fcb1908022c520b1c1631991048e0d5800519da400467183d122ae33e40918ca485df13bc1ae4123899e048a176c28513c908be003932883cf318c28641ab98ee08ec62e418d868a44c20b1c0050d8905561a3913082672c2458584351621048e1178ff281db1fd42218435139502f611b9102816716342904005992200140d38499000a19f4345867501da1f640d3929308fe12047f280bd01660c2426b86251fa20d740f9905281db10c405991d7017b058c0aa80f9017a00140d38195016610c433a847b02aa1a0c23e8047024633cc949862907b603b41f083b7061e0cf41ef8a4b021e2c5c2498547250903b60aa84310166001409180ed19e5048e09183e109ae18947ec4123a02e0c349cf8fd881db0cfc67440cb89e2147205ec005034e0654059868b0cfa19d406587d9252617742eb85cb0179032e218847f08fa47fc12540bd88c614e47e8408d9f9e1e942df40418b1a3eca002cc77000a33a2011c1fb067900160468133000a33cc05e82ed0c4a11ec23f847d054a454406592e50a420f4c020802319ae102c5ec912117a10106671847f08fa0f945e8840b0081032e059843108fe11f42908c89001e005c033810f0a8e1b92046c133000a33cc05e808d19d2332419c8cd4817b11fc240832c811b33a40028cf3264a0bb41e9862501660e2c23d847f08fa010405e8cd70816334c201808c817b338c23d847f08fa0f942058803011b10146044041a646337a011c05501660c3c23e8481185a0e2400a82ee800b04cc0028ce9067e0d2c618916b19a9001617681330046032c0e1816302aa02340208004811b11f4547400585da008c1e98ce305e20bb40998c5d004602342d280b3061a065c34384ff0d0613f42318525006a133406581c3000a063405e83b9094a45e205ec47f151902361e98035019611ec23f847d195a4cac655808d01da32845e88bd3064210dc8af874a811b058c0aa8041a2ba03e2011cc5d05da032c0998271086211fc23e8481017a0f646449157016a005c197880b006a13340e180b307160bfc888873f0e8e08ac35d86f90dc232840668041031e06ac38c8321024604940468022817b317417680cb038604cc26680b3071610c41ec81e722ae02f41a2880c83cf450423f8481199633041a59143185105768b28bdc826704cc300873d19e6323c19b81e718ba02cc184843102ba0f648ab8c4c83cf33cc0028c5d0476079a0aec0b306120cdc40091570b3904ce3de873d191e02cc1c1855303f233cc218847b02aa057423e8c5d0266206c0e18c67103e208421a8a2b0a0a28b2410ca350a0a28ca40fca250a0a289a40dc43108f611f440d8c67136e26c440ec435135d206e095823b133d1ef639e8cf301660c2419b82ed0442090c62e87bd0b3b02cc1c5843118de31a463384cb05fe00dc63e43838e7a323c67980b306120cdc2188383044231742ce81c318de319c2658815806e400a2cec2ed04861cf462e822119e602cc18483370862205464587bd016a31bc63384cb0b3920564008cad099a04ac642438381660c24218816308fe1a0c23e829f0706)) (q (ReplayFast.packedGroup 6 0x15da494ce6f1ad20e3c73a45778aee1a1a493c697212524965368a79056e2a92254c4b109521472332c66501b5248e881889f8066227a490c031006a352a314c6790cde18a248fcde9024e363a413c127104d24761ee83e101b60f34228848892370b0c5b148b58d4622d2166c2cd146214244d949199daa494c71f491795122f242828bc6922b141c2818a84922728442828a12922305ac9d4490f89724602486c3e107ba11241e6490b97022dfc28291e8921308ec1128dc6920f38541138d9e920b0974286852a920719e429549019d9e38ec8568e3b1d3a08ac6f248ff8c3a1a2c38948fd87ba092c06387f7079921b610582ac829f053c097454d890621b2190c54d064101fe11d807e8dd70024375451b8a5e146a0d5c5af0355203e220880e87771a6c1dd46478b4a1fda06cc4b901b1084632382108d1f1a5c347480182de3d2a010c801004110a62d28f228237046c21442a98b5a0aa247dc0eb2401150e2a185370012118a23fc1a708fd23e634b90d291ef14c48fc47ef8aba1fba47ad02120d123ce34b9352815b00d405640f18bfa03c22cec177256114b6296859c8a57151400481690a5613f2478cadb14f206a45a448e19e6206c48e44115822a0ac2410c82116d5237e46f88e105820b0c4e648ef974e110c4f548ed9de236441c78ed691cf239c476828108aa2a8a476ca7905062e92473ca4d08aa2c0a472c45513820a0c4fa48e3824e2702470cb0b058a27c246fca2f17760afc59d48dd88de10641ee48db994e451400e8f2c821f10bc1e7810e82fb2b245798b09161605f458248d98186059a108c2110559235e4fa827d13a9235652682c11549234607388d10e49231690388c491a31a141fe48cf91a2233a469c8d311aa2c2c15c8b6c91ab45d415f8af891a727c48ba89e091a34a2416182b514e9233e4db89a3134923369388efe8afb15f4579401b80362dca45bc8b71f3d232e10e82c311930ad45bd48c794ee2b640d48b46918b2d944f582bd174d230e1ec84991911230623783d8871b0e341f048bf93862c041618b1e917b10fc22089f684b71a4c876825a8ac3007c0738f9101fd13162a186a50ac21314848484d909a0f9245cc5e92535202e9b4817f009e202c7ae456b8ad613d245bc679109922d62f488650cae0f92459d37b07c104460898110916305b4170486182321d9a22ac27f050a124a0e0cbb908aa0702088c15b0412044443048a99152217608a857a80e72034039857a904b069c0db847f991a11fa3fcc6c510b9159e3fc91b88acb159c2b2464d8c9a2094503843717bd22be454857a915b2a5c5488443134d107e25988a9083e009408a8f8a915710cc22089ae914310fc45042a98552030c10f43358562045419a82ac9153046c08c864e897b0b5c25e802502ce030c13748a787aa0d6a452c24b1ff2087a429c20b10a5228e55a843b1361228622289b091232f0c4488bc887fb0ff49748462913f00dc6a2489d8bf213f243ac0eb10e9226e7338e2303863ad244cc1c7039a37fa44bd0111ab522568b38ebc9127137488a489188022f12447d39714f11b9652d86e4911b26d44d0827b1349222e24c83dc911305fc42d438980e61c141c4488788da03ea442c021265e2002211ca8915c22e2c5e2842316a9220e16b84630bee14348ec45978b2e39120ceca5f153e2a6451e819d153522068dc805320d121fe0db81b5094e44ba372c6e509260a14574487d94ce2a1c13d8ac6871b0e341ee483d8b7e14341254821907a208411b8dee90f717dc82b487982be21de0a880fa90eb0f1c1fb48738a723d62438c6970c2d1a3e34c868f184121be2df861b07b921b660d8443086a2892435c6810ce618b2434c4ef25d10fee342816107f5219e75986091db521962f4862890c7110c56f48618d16193a39fc6af0e7d14f62a6853d0bed217e2df90708acb1594389912c8eb71abc3ad485d800a0cca42dc04f036921662fb83e490af29dc9cc8a9690ab4de40124853851e415a428c47f0375213e297864708c5213684885f908c5212e22189c49093365c3068d98908f35d43038d7886631b1419845f78bf617dc231456f83c200642b9856f0e2646d2422c61d0c460f92315c5e90c55210e78a80531a51210627c93a484cb069c646850d04ca1a2c231483f950a100453e483d9042368a41dd26713d120e61078024906f172c12648338cb616fa0dec25d037920c6863862f09b617a2416c15902be0322414c7050855209e01786df0d96403a410c2350472391240fc4d1006a4522401c0c1092514d63898368845b38fc781822d1d4100869ab8020866b143410d404599ea328c639833518b10086010805d0089109621285348b17162c8ee45358a6a0e223face0f1c7a38640168e36808b163402244f1a4ea0b82211c2790352200a022c3590042011c0228043002e3e4426c803b0a42147493b801f084613c2387c12d137d108e27684b30a42189414e80f50c4e0f6c0fe867d079a0b6421185a689e320240c080fa821f1c3c21640238c82047a010c82106b2043c9ab8829004613c42c6852100424d8417fc1391d4d043e9ab882907b5031679e903d1ed9030617f840508062cb2049c38307b5008601d8359104220a488b833d0046154c2768521105a13c49b08f91003e12dc259817f018203cc1ed881f0042) (ReplayFast.packedGroup 6 0x7b4574936325ce3dac1ad40858a8215442a9838b01ea03cc0048c1508d20e6c46583d1010a0a7c9108a6520e23ffc16d81ef1f7618647cd825b0c6a104c4834635892624644bd850514be2402209cba106021d1c3668413164e2ff46a2441385720b142098ad714ea06a45a2425b84b6124c48c897b24a614143968e8705463a6a12dc9090476201a042c5b1001209c414e85e90c4a188c38981fd0ade19f431a88bf086201544ec81ed010a237c4a281730f9a1dd412d8bbe9197002407980f50aa615442a08c150736113c234843100aa09c41ee82ff027204fc16982e503de3ec487c875100c6017c4658c37127201023a8caeb1636292c58c8971159627c43a848cb80aa154c2188469073604fc7d884930a8215441c5800900c6017c1ad9377186e24642a9838b119625ea48ccc05123130de00482ad0556107c427413f83fa2d1c1d8813f161930561f091ef073e0f64311861d0e260a740fe82d90d1a19f421092b9013e42cc19588c297fb1bc4041806d1c192e86490889f120d2c9e11d8227120e35545938e0a900f08946d688071b7928ae30e8a2a85ff0bfc1ee4b27964e1bc2342c6790d021a144264b879892331240dc53110352cfe8598b5317ed2bee5fb8b531e2d108e48b84228a6714c4709868d0a6525ee4e78b3f057a2bea336c66d047f2e1c722823f1b4519b64bd92530cd9276680b8b5306b521b610588530cf20ab2325cba124aa283a011c64b10d900560db847f0c86069c64681b7036a216c23f8015002e008a446ca47133e0ad452443338666223246bc9a500fa2562199c8d7050a09e44ec40058666005400b800497e30b0c53d4ae797fa100c5f84aa58bee3cd2240c81303d9101e2408406947f3e1c197439782e6121c3c087850ea61b4c1cb8a3f06c20d9c0428f14930731ac1128c9a87d31a4c87683e892fb25649c48968928b25f44c18944917f2b9c45f48d591aa29e2536caa513520af4536407180e2059a21ec43d18292076221881c986b163429d883090733ef441c82ac986307cc88945d98b8e17642314a3f86c243640448a3e98572a4453b89a718562a3a616ca9f14f226a454e8c2b886e1f3215dca4d14da0aec5524b9397260a145f14b7193ca2dc2614c3d5213d308646c821a9837039c42683fd0d024c6493f4c118bee06c479a427794c22afc13b8a528d6706043598f5a92af255c4b34c05949e124c2008a52980311545cb828316012fee29c846297f313647e84bf78aea027c0f64407a106118a0c3c187080d299e5338362823f05640f64005823e00122e0d11b07b516ee2e0849d0b752fd696b8f5f22e1211e4238d7a839f3afc69181cf1c492fbe7938b5307ea0fdc27c919497db157c9184be789de14725efc0c3056106160c28bd98d5e3d6a44ac8951d652f5e56f8d56960f2c1c44b4bc196aa08ec1138e18946715b41d6472d96c236146d782c7904e1cb416348cb9aae14149298e42918f232c46349e3919e278c519850516e12be657c82b716752dc65878b71057a2f02573cae717320b144f44bd3816e02e4754422b9d5637cc1158e4a9683188c2df8b40979307ac1374bc397962e2c16189f897772e5c2828b9497733b848818e4c97072e0c5d382b514292b9e16082bf140d0cce573833296db0d147214b5196da0aec5dd4add96a22a0c0d48adc95d343c48468b1e9467233c4f1850513c912f651984bc8d93494c57486c916c23614994806d1d9e070c7364b87847a485a564c97b134342b433648ed91da2b244d04b7d8e66158c27e466d9afe3b6c3368e2e96f704043ac4ad3a4a62b4a33dc67b03d92dce44580da96d74e3c01245978b2e38625adc4b11f761d625aacdb11bda070c6d14b4d9df63a2c778802d1d4512ee25d8b03138a0b0c5944b418c9e2112586cb0d16821f340458b04968f273458582c316752c365a0903116161dd45864b4192de1f344bb4b3381b2087a519c01d1466059a497c53f125d12ee25d8ba7058a27aa25dc2bf09752cb6088812e962f3b8c7678e870f5a377258ac897215a355c4674b0f93ca27d2583d0ad1aad2bfe33981ec95d324840d245c9841a1722573cf8b0d892b7e8568d5b0726390256cc65b0cae216256ad3110d6e1a2a569cedb1d963a143d68dd695930e4c9304a9b864a0de4231414f82ae053a20cc3e108320f7253ec23b1961299e5c3911294cb129c7fe4a5f9c3e38440168e4891b302fc46c4a5b8d5a4d1a49ccf8b0a71245648a893894af374c715822b1d2519160d8864483cf13340f34a3384de04648ac4a2b8d162772512ca492466294a20ac3dd07c2342420a915a93e3124c4f88a4b0a0a2c6a4f8c509255d245e48b8c011542140c551441988320f324f3d3730cbe44d2486c3e108ba243c48649e18362004a4eec5cf2621276e8ed85be93ab113c83749af87a24ae24d1d135262126866bf83911d95266671288212735215676c88551de522d68a191250ae202520a5c14b0ac622d24bdcda31c8a48ec71748ff894e44da2c2c62311fd0ff62c283fc92c73be47818e3f123e3fdc6f449618a9e18aa490c039124124ee2548488922b142448a8bbc9273245454149378d4618aa49ac6a30cc1216616b8858926736440938dea926310b42374855871e364a216c705085a01d442a492f8a9e22d2496cd93024e37b2495c53f0bee))))) (q (q (q (ReplayFast.packedGroup 6 0x23fc48780b1051e09a447e824b078e06ac057822e83573eec07a81fd17ee06ac13a87b48357018c02f851f020219ea058c04303d206ac13780b103bd09be1f0845b206e24ec47f844908be0f7407a8055001a07f447b826f052e0b1c753849313e20ec442a8178858f0a5c270825f1eda2fdc3da426fa1ba0a7a0b1c16312da3d8c4b540a780fa029a12dc973165229345928acd15da1a440448d6c83d3010c1f0845b07ba40dc07a80f300aa018c02f8065035607f412d8297058e3a9c24983e108b64cf40fe82d908be002478d86710cde09bc15681e91116243401290cf0d1a05e44f18854858f002491384e11e7a04040128533271d096e0d5804303bf035414f41ab9ede010a0bcc973149a2c9459089111389058e4aa9093146d01163d1857e8087002402182d7051e02c4022833705260034079829703fa058c26d817882c723dc0fe81e1066e148411f8e89029627c46f68f0926b63bca058c28f05ae00240f880b1015e03cc14b85e10356136c0ef865f226a321c53285f702c5077e26d82d71f2e230c999808520d106ae40682d711160f742bd81ab023203c420c404580860a3c16b8009008a136c0798297052607f40bcc13f226a321c35b885f0bee2f2209fc4db0a7e16ac56c404587c210c4021829303fa0a5c147805504e20114006823f11ee2c6c58c849307621a5c586404587c2010c14980f5052e03cc16b800900c6017c3758045108207ac0d886870d6e096c4378012808b0f841ee82d7027e096c2a7853f08a2011209fc5510a82113c022c8f50bee3db413740438012010c19b80f301ea011414c829b25a605e4057805d045e0cec5c384db0bb6172c35b813f22321c6456a413f82ce01740308541002649fc27b86c5027e107c1ec417980860cdc02292d305360a640fe81790486136c2ed85cb0d6e0cec004856305b201245a98bf703da458c8a1833102b212c445b83c3098505e60228043066e0a640fe82d903c20034969829b044203d41f0824b07ba23dc91380d90fee3db419d8afb114a0fcc8b18e1d094e12c4343855507163a24097814b96da38ba097d103162e375c6bf81270599011602180f501e60024022812f03ee02bc14f86250c4618742e285cf06762e1c2c285e102ce1a2c36284f311522d0209fc167093222bc1f2412f80860114004812f03fa0a7c3ba85410b9e189426d80f501e60cdc19d8c1516a60f445fb92ef228504be19b800905a60b947d891930676021453290710c324492042c5c70cae1b14399404580860cdc07a80f305fe0f741f08139010a07dc057806100ba0a7c3758601025e135428e8869061a12a448e8045111504be21883370c520cec156938d22de2d1c5b789bf111a05e480d8b5c810b010c19b83e108620bfc07a805504e2003447b808503fa0a7c16c8afb025e189c30f84d523ba0c343438b2d027d04be19b843100aa0cec9c6916322de23fc234813e810b010c19b81ef1f62464c24989f1010a215431a40858716154c2348bb90d1e10145298ad1139a25dc59b816b2575010e02a8009008607c40fb80b1015e43e4079806500c20174375812f04420a6c969822f0486136c2ed80852622446490984230a5e3c6404a8b0703bd02161c58541029630dc9ba8085118e278c7044085810a215a0a5c2c71ab638bc491814a858f494c6ab8856845f002412583dd244e036488e821f0e7a15ea097c04303ee02c4030805d0dd60194138829f025e173c45f41df885a0cb2097c2ff07c22c049668b18810b494c6c286c916c2209c24d849d099a1c1c38d8e9b03be3a1a021c08501ea0a640fe8043071608bc26d85db262244645ad852f11da05641e8812f197108be021838b010a0a6407a829b044209c4125922701b20b1c47e88a50fee00342908f39267e2c1c6154043810a0a640fe82d901ea03cc14d8221001208bc12184db0bb6172c2b186b706022fdc0f68159012e04bc0218ca7262223fc99e8ad5178614bc8f0835b20b20fcc460404383fa002426d856300850c0616c87cf008e2d4c0f489d908fa42cc0b3800d00ce4c7c212800f079a1fd49298e851d2e0c04765404380122fdc0f681590086025c155872d0a42215c6ab925313c6390a396c063004a27544d780c8845f0a640fe822104e20f8412583dd0862489c06c911b11fa22943fb82a11e722fdc1d2822f058e2e2c3e68bc4845f07f40f080090aa6004c7f0886910ae2b4c8e78b551ab61f341174301805a3b4a163c00904960f741f080d9223623f445287f708de1ccc7d681571f9108be09382c682970c043a386cd0296049c11787fc8297367489c8da8810b02140a5872d0eeb0b640f7829f0c4628aa396c14b09b6021400481fd21f20b4c1728fb113ce47bc1ec853f0cae04e42ec8c1b0a721b141ad87511b4e2f04558470b94aa294c4aa8a370dd2267a0a5c2ff010a03d4079800902960a7c24982d305ca07bc87c875100c6017c375825b270618d4385853900811c2e9c1853f0a9e00241ad93770d8a30cc399886f075249b45838c048c6b2b345768973149a1c2c592425b87c20f7447f933d21822374237835b004a059c1e180991865052e17f80850012180414e81fd05b2096c351854f0a7e4e0c0a585e90cfa14743ee85911591096e16c829d07ba04e447f8fbb04b6104e296848884b7002431491b5055a) (q (ReplayFast.packedGroup 6 0xc040d5891a83b701440028f6f00860d9482088bf25da11240c190f524e506e616982d5003506ae15082bd043906965ca8be903330b0c501411d97d60b1450240b1a0e24c4c487403d97de1f5a002c0051f6200f204dc2271b4500f602180b1066e00f4311831e807b02c419b8043000a34a408e803d24be07f201ecbf70ade07b404d832f11f600f43de411d9a520a5c5a940b18086497c058401b823a26fc0f2801a8163002402180051ed206640588051082613540fe81a50b1607b40ac815121720a6c45f41a5808600147b481990a5a014420980090fba16443128601071619b2058c52d0c4e135431280cb06ba1f7488981b901620c8c30d851b07ad0666002805100860a6c1b28ae9216222fa097c4d50195047e88981b509ea012c1da411d83ca15f44df40eb82720f62058cb5323863f92002c1ab000a13cc29080b10a8215440288043001204bc2e5803d0026497c08e8d2916a60a642e580090a4234a493f82430d6e07f42d487bd023e0f7c32780eb078e045a08ec043000a02c48e984f300a206642908299023906660218f69035606640f89049111106660d58b5301620024002812f0b96004c021803d0486474c279852100a20a642a0855103fa42cc0d98199186e20220ccc9e3125a0872097c005044213cc29080b10716010c0cc91a923761c5c21681a50dea1b2c09780a3226646ca097c4f30a42010c0cc91a9000a02c414c91d3044214841c581fd07c207841cd812e8333001414c80430162001411084f30a420e2c1f0839b24be07f40f08ad31b46356c7178127033220520d5c28f000904765788856800b13cc29080b10a82154402880430012076c8e981ab14ca41c42cf8f9b239a0a7c16982e303ee0b940f78707036e04740028d290e360e6c42041ab816213cc29081db23a60e2c028804308460b4c17181f705ca07bc0d58d292352444c38b842d15e2068437a8745060e16ac76c823d13e106ae3a887c70ea206ac578471b873e0ddc41341ab83563a9a211c4f30a420a7c0edc04324be01440ed907105261adc38d41db852602c42a8838b09e6014402181fd03c247bc1cd8469117e16ac8c7823d03b502c605882990086497c02180b1007a3da4147805111fe3ecc48784f30012222c26d931104862b5497b92130a5e17fc87a93151f3a108c0a89059108611bc4768bc291170a3c1f088fd07ba4c5475740b180a223fc7d9890f09e6010c838888b113a0b8c0fb81ef052606dc0588219227a3fe423740b195e23a9c24980b10ea21014529489d911601442798043053e03947b9829f08de2cd4487907111fe3ecc11f89f110063c02445c051121e41c41f04841807a1e8a413c5210ea2193468b87c7952e0b144d3470f9a2e1c3c3e384ba901344f410192b88f8f237c89e8a288e1f345c38787d28847002417485e7084603e23b9c10d11491a3e34786930d3a309204cc0990f8d1c6e0fe82d90b3e172c2d287750b7d1a3688485ba87bf2fdc51f405180863da41ef80090a7e153c02885e92536162c9c1847a87bf002429f854f00a21a8c2e78043066e198c3b9848b0e6611442c8835d093a0f7a1d4cb0313d60ae45b243a587520e921efc60105360a5c7d8925f03fa2fdc1d2866d112e0bfc4d04051a06e13cc028865b0cae002429f85d908fe197c2a9804307be002429f80510bb2196c32b80430b533da4439871b1a510f7e7b4887315e216a45488a890866110454783df134d13ce02184f28adb15b434645ab9e123b6c1a48d3c8b533b5c270d1311c81014681b8050878b0ecc04c933e80a3014414c805103de07dc02184f30a420f14694829305fe1d421e2c04300a20f8432c846b03de0b940fb84f30a42154c00491130e361ccc30c83c523fa138455843c58a422bc42d540518086497c02184f30a423da4004827103fa201c0288d2907c2114423586590cba30ac57881eb08fe21bc399405180120f8432c865d0d8a0cc42d4873300a20f12403cbf721662d4c0d8826120960f1439944618ce61182341c8d90d051ff645588a28f6b2e2c15f89f889fb19cc27e47a38bce03e23bac1fd03d61cf694b829e8e3713dc362867d1ec91c1e16981ef13b51bc60e08a248d9334748a2468d8656227233dc47f0e650fe634283f88c4713545f344e18012153c29f86590cba13822d5c5ab1511146e2778f6b09aa07ac7f2849d1e2a0e6c28d45ab92b62a4c4d38a95124e28ea279c3651f7e0d72276c4ed0d0d076e8d991a923761c5c2169103034a01ac37686f50de61c0436587950f7607740ed86f11da2128c7f144e1893a2bc2261c2d70a9e24aa077c07501dd12765a981b910b1117e29c8fb2885b066426884cd1dc5109695e82ef9f660bbc290442382a2202220fc2ad055619bc9074419a1922b12180c8c9173109d613a8b5105820acc5c242c7808a48e2154d2ef1e4e0a7a0f4c0e707f219c40f4427595f22c2a137c5050afd047e00482110556158c08f422f8a0a23e20f4c6790d0221320efc21b01c203e20d5c1b710b60aa423f40b194aa294c4aa8a370abe452a021c0430162136c07a90370356117c1e8845b26ea4dcc47f8f5901aa279c110828f04d2090c7dd8f191e3619c47cf81e900ca22d40ef41e983fa2bec8f0916303bf0cec5e18b07251506ae02180f5092102c602180f301ea40dc1ee83e108b6) (ReplayFast.packedGroup 6 0xd541fe4015802a1374021888523a2117c82a86410cb2024a021c493084a18d4385804300aa49bc20089c915de2cbc567897502de418a021c1c100861f4a148c299018d077e8f9859e822b0c9c1fa40c780b64104063931300b503464c88943130e0ad44a940c7800a031c26e911500b6034481b8555121e060c07c80e503be0e8a063c0050612016c06a8291053e001418580c709ba15542979213052207f41d1825d0f7a045400d422f845e37a2148c05b000a03441ce92ec81a307f40f0828f05360014063818b00b613742aa88ff121e4cf4068908302ae05645ad87e081a30a3c11080090522179c3f0824b1f76446c3e380d1119d0a460079222845f3be405c8e3f1b1e17d478041b39bd237bc3038dec832747944f5410f90121f5c4fb40c7a06e016e002805b018e137409b814f073a44547b940c7818e09c411f8193021e006c46f913d03662cac77341b39bd636443e688e2821f064c002805b047e031c00484dd0aa614fc88a8311001e08bc0d988b909160c34311864103fa0f34087815f0b5106ce138849303663e747d641b386ba234c20281b2845f064c1ed41b3976e234c5b7850311f2435c1174193800a016c0638009073a0cd400284dd073a44541e7823f0ca214fc32c8963032622e49248f6908f5064e401815303d104061a18ee8818f0a6c00282910316092c02d800909ba1adc16f83db018e16bc0c9830f002607f408085630f7a49440d98b6b2235064e12586b709ba155488a819322363e7484142df83160e74946846f121e14bc0c98b890fed0a46002805b09ba154c188800f222a14fc125800905be0a4445c8f690c7a146a16fc00500b613742a9911504960b7c1ed828f1f3a3eb488d42df80b6148400284dd0aa60c4400591150a7e194400483cf0cba19644b181fd1ed2201c19885c910a207a45788ab081db03b4598410f819649240f6405b800a137402d818b021e0c24909855511fe14bc16f81370a1e0f3c0fe82d90eb211ec53382971f750b7e00284dd00b60c242aa830b05be0cd41ed83a3018e1e945bd81fc87473c6400d433588de44f400d42df8536043e0028309021d09d61928571075908560c98218821f043c09b821500b61adc00284dd24261554104801a842b016c35b800509ba15541258193021e23fc7d9852f121e00242e082d50d1617fc18583db10720fcc02f8362841314bc16a8f1903260cd2087c05b000a0e7447f928d0a5e243c26e92130862062c1388209021e143c85e8453047e3c542498bb704ea1f345888b0312de2bcc5848b0502e618e41d1410f8d6e0024237810f2616006a104c05b000a0e7447f928d0a5e243c26e92130d6e062c004824b021e064c0bb877283270b5c12f868a821f11bc0c9810f04be08220c9d379083d016e0fe800900b6064c33189348327064c002855309ba14fc004805b0bd20b64343823f0aae10c413891b509fe445c7ce8fad215e234c5b787cd22a627020c9c29b00b7085414f805b001204dc230853f0aa6001426e81930602384c47a80c507b5064e14f824f17f209747ed8ea709261f1c1eb8b6f0a0a064c6f6421580b600141258461051e08540f6815910d108565fc8b5306c60c2c1ed8047223616bc06386430a3d016e16c853f0012001426e84310cba196422f805b053e17dc42c867d0eea158c0f585752392085411f8493176e09c415482df00aa00ec07a805f161a1bac46942df95e23014378405b800a088432e82d90cb2117c21881e10a7e154c328800909ba09c418582ef08a20f3c14781e900b611f407a80f300be14cc41c8e890f8e034468c87cd107d03465aa80d1017239dc71e81c31df903465aa80d10db21b7438086f3074a1eec16f8e58874b3bd43cf8e3680b70b6400481e903c200a41b19055093a07b41d28e8915e221043348c2d00b601f46ad8d6f1b121eb46ca4873886611044e548699f5a170219ec0470679210e78386071e0921064d889b5080226b208fcb531e2e047a413c93f088225da04ec3b122260272404c43b088a2ed22e4c53f0bee49442e48b7c8faf10e44f747c78f8e00bc01a8d5a8f8f368c0188d4e80b737bc6d1805b1bcd1e6e77d8deb1b2202b4720475194b2267c38dc2c3149118ce09686328ccb489c332430186020a7a38bc2d7220d19d604c83b28c4f04b46ad45f5899a1282042c65b010916ae2fa87248b5321a495f92dc8b3f2ffc21d8c168afb195c439452d8cae196c33a451ba49211ea246c23b044a3702021c401008508be4aa8979045e24fc246897689e736e46e08de1005a379a21ec43d184512360b7848c885b2b1c55f844313690aee38582ba884b124c56889cd166e2c8c493897681d312cc7b680e88847233c4d889b7207a207220fc7f708dd0f7e48788ff09b64bdc90983b4843b243c47f821c87af3f6c753888c82fb05f4581435d95ea2c0415a89c2865f22f447743018bee1cf204ec3af075a027492742ef88d604da0f2d13d04060e1a0edc5030afe461c43841639f3641c2028c57f0f361e5c38f8f6700a2267c4de8f631371014634b807d02c5010e4e4807d12e900160218051000a07940ed8227a3fa089c1a2834b1a55089e76c83471a7508762c2907083cb1094177845b0d5a104c819913a83b7001402880431ede0d9482088bf0356076c121841f1e32116c9b941ab843a))) (q (q (ReplayFast.packedGroup 6 0xb4056937725e23e748578093227a11bc8ff40ad8012007406385450a761634012858f0a921624016830b04960a3c358886503e609c41b188d101ea017c87c86eb0126084448188388127446c1ed843100eb2dc4905822f08021f344f68b69057a2eba016c24b051e0d6c06c937711f9009600e80c70a761514004858f0b1a21942c4854903e60a7c38b80930bee00b4185802501ea017c97886eb120a01d400d8097a27a0aac0ac838280eb0f6c61b801a804b0024432829f0e2e024c016830b10b217dc072836320aa3dcc7ce91130e7a143423183250652236c03a80250426006a016c85910ca47bc1ad886f07ba444c231841701d10076004802d003a152c07e8245106e018c02f809703fa06047ad80fb0f8a19bc0708178812f03f4184855110f2025c2b189d903d900760168009049a0bcc07e8245106e136c2eb85db00c6017c0e0858f03e614ec0fc85890b1a1ac40b48fe1039e0f541e992f1015a43e429586791072087c00e80c308564cfc0d981d185760cca056c24d07a60f542ed85d7106e09141798009041621643278409045e0aec3cd884103a2372c6b98e25015a3ae20e8d20b05da0cba0e7c0fd00be018c12684db048a0bcc110833700120d6c8898325154a073c2f380fb029a054403a8025041e2c545ab8214839f0e148a2801d0c8d070607e806309b6002498888ff242644640e085e701f605440c081fd0d6e2d6c13281ec838f071c721417b839e05ec69d81cd1a2505ee0e881cb1c85031690f8897039a215204bc5510a8209b410689e0805b002401685530aa2025c0628181061203f48f780fb00c60e6c2f340c5812e00b42a8854100121abc2f486310a2214d204bc02d0a9607f404b80c508c201047c484eb02c721e40f640c58aa6058c8e9801a812f00b42a581fd0aa2150400480c501fa018c02f817b0612171438987dd0ac63e841cf87f109f62a6c55281ed07120c9c0af80970e5906f60f6882d0f7905ee07e805f00c615442a083d10736179c07d814d02a201d401280c90b4a004c3ee8563114e13ec0f640c5805a18042a0838b066e002431787dd0b2203f41ac866c805b031401681f91f624a7c4d1402d818a136c004802d0b1e07cc2a4853b0b1216343588c3524422994838885f1106078c67282550dca260c602402d818a136c00481fd05b20d4c4f389a30a7e195c32d81bd08be1b9412d87330ac605ec23f86c51c260d6c1e9802c84b7196c0fe82d90b46169412d4353818a173c06293110a5e136c88c800906a61fac07e80630bce03ec0a682b100350e8e2c6883086a7031426d921303fa0b64988852f08b2446447f83d107aa0ec48f0836526e23c9c0af8b5a84b716fc2ba86c9005b088c01640c5801203142c785450a76163431583f4818b002400a80c50d5e096c29f854f06d1096e00a80c50d5e3e148b081ef0c5e21ac8c885150a8e209488c882104b61c2c0e29117243e225c0df8928818b005400480c50a7e153c3518368818b0054004890f0b3e18bc8c885150fba44641ed83e1026e0d4c1d1832720d203122cfc015001218bc8c8868901fa0bcc0e0887900c6017c49843f7948e296415b8a4881a70aec06940ef81de0fda2b9c5c70cae196c33d455782c6006a299c53f0cba258228fc0512399077e40781de8a3715cc32241158bf2045218dc4830d1d0bc6178831a89e711d43b7407382fe01ca132c19704c91276470918c88fb2d3c6af447b957210dc55f4461849a0fd2198c331145a28d421a8a26887b213c85e426d841a17dc13685630f7d03be0ab815f01dd1096096812b1a91107e1848004805b3a0c75b8eb9005a3a3a198c43d088610dc60e432784362f7c10c42bb965624ca10ace2524a63aca0d9cd731d6e3af43198eb882f7086c10c80c31f5901c640d8071267d005600a81b3000a031c0bd814f1ee60c2c02f86ea81a71fd4279803516ce1bd436f80d3017202dc74f41b383660052104c55f24ad06ce00481770fb63f2c086805b80c6017c01240518ce21a1200ac1b300b607bc193833109ba005448785552426107c1728209042a3a9c15d81ef09261094138830b09ba155416982e50d160b8c0c5890f11fe002414985e70f4617fc12d83550fc625ec514846f0a0a01446c8441f802a4cf40d983f590420fd200ac05b064e005494f43f582de124a198c331000a016c1938009030203f407d80631166179a198c005253e016a0d9c24d0532016a0bcc839043d05be90a841f1d81016e193805b104205bc193805b049a124c99e805b0036251446f84bb227a1d442378873066201f447283f482df07f4193805b01fa017c230882100b603f402a854f0a7e0934249847b07c2221497890b30366485442181790256107c0b7882688f70b64004865d0cb206f4428845f0dca49f2230c0fd00aa09344108a4d14a6255452a899f08823c4a20fc60b0c1a3c221fac7cd13810fce29f854f18221cca1ebc17323810e9642782b086bb219c76c43319092211a193cf6f206e060c48780c701fa018c19380c704990c9e00480fb02be0584072846d05bf3084101801a85230a1413e897e838336d407e80630bcd06f607285f710b207ac136416f933e27044e792ab138d005606382930029024e47a9069037a159a00ac0c7052207bc0c086a90a7e0b4c004800509ba08fc00a80e721ea) (ReplayFast.packedGroup 6 0x5fc83d8651110a00f41ed806503f601fc06980d913e2200c7888df51c9a023475640d980fe01940fd822d1b560a940ae807501d1034e44281fb037a200c5588df70366057203fc19700ea3db2034c4dd007a0f6c14b80f3053a0024032806102fe07ec06490ff0c52122c03483c70af6023c3b38119003501a6034801a80eb05fc1e587cb0af501a609c817f015e4c2c24c8167079a0464260857a807b0f5401e87eb03f6137c01e80fd00ca0324133904707aa0f4c17d80ed00ea176c26f80fd04ce07ec03280c903ee03f4030817f01f60024236811b00d2039403281fb00fe0494198864d01b211f4199844301a60a1443e40d9884a0b34761407f814607447148ec51ba235dc266807e80eb03f4030817f01f60024236811b208e039407380e100ca07ec90180d9253e1b9408b8a5700ea369c074815c81df393c0df8e8081b305fc07d80e101ca480c07e904701ce05840ab806500c201542d881fb14ca177c4058f5101b204943268115250209dc40e8a590832468206cc1bd01b203bc40192791bed049607382a5024a046c23640d99562036208bc9f110063b0a077ce291d223b146e88e6b1e4103b60fd84df007a03f403280c902fe03ec07280e102ae175c2e78fa124060614157801a81932f9c010403d87aa00f42ce803d24d6137c8e991148137123404d8e18807b497c01e85d7053a032400480f302fe02bc0dc801b02ce046442e40eb8ffe193407681330a9a0ffc96d403d87aa4bb409f800903f649ac969829904860884064827107aa0f4c26f85b10d6e497c88a80f301d600f4077812503f6062c5a640ef87a619fc077403d80123394077803d1be63c2c7258f0f017213342508d9681d73e7c22680eb07f103be0bf87cb022e15ea01ec05503f60bec326833101de018402e8009007a482a09fc0c909be177c30c926b07aa05fc09f904718524454817413f83f6137c53285190bbe130489a8c8704e216c417d817f03ee0a7c18082d701ca202c07c815900aa178408a8803156204946fb815d17aa141c282811c824b19341988c130806303c6138c08822b06f4326833101de1ffc8d09285219503be077854c81930f5409b80c881b337cc7858e4b1e1e08ac05c910c81930364064817f20f6176c2e7926b07aa0f4c0fd8521024a07dc14f82a901ca03e402e8061027e0a94401815d022a37da09fc29f03f604fc0de415d956205e4282815c837b148411589f11e1d04962e7926b01b203240bf907b0b8e176c1e984df03ee0a7c15480e501f2445402e8061024a0a9408a82a5053e0b5c190853d0e79049614f85b103f6049409f8da6824b14844f88493166e294c4e68b0b1bea0494666417997c230342018c1e82bb141c5f140eb8bf2458c02483790e3103660bf907b0b9e49ac1ea83d309be028c33f86411e3a109c0ab81591f3a178488a8885096e06541c5837722c61134152919c819305fc83d85db0b9e49ac1ea83d301920c3c0fb80d881d303ac0bc40d982fe07ec06c80f300ba221414f82a9049e057407489f1100637d47868e4d1d5a2f4c8b68f79040d03a613880e9045637dc55881b397aa141428387cd172d057614f813f832e045612e825f015e0b5c25e40ef8a060d4430a40e98b6206cc13880ef01d6468407482f9250a140c54640eb880a100407540ef81de057496d813f022906ce94181b3080a468494282cd086e2ada0d9cc19146105e608a9165027f10dc510411597ba0ffc60540ef976627d2075c9fd086e2f42074cb8f0a424684281883a8193137c0bf911520aa3e7440680c881b341540bf8f9d101a0a7a064c1f7053d02660af80c90131034e43191f68187356c6ca82411a9d02b674b8e2f1cde3b649958dd6812f25bc62b8976812743ec56d40759c520894748405f8ce213f2012c8a1004a26da021c1df060a283c5178439144500f61558203104500b621f8445139900962208ac0803b099443d4015803a00542a5841e802b0074004802505a607bc0fc82e5000a137400a802d06160f4c1ea803d04420a3412185cb0bb6104c98888ff22321a2c0db85ff01de4bc457880d2807b009400e81f9000a00541ea909f026e0f4c172802d03de0b4c004821d0a7e195c2b9857d0b8e176408a8293064e0aec117804317822102016c2d31455005601281f91f620052012c01d04e2002401284db005a07cc2a4853b0b1a1ac401e829b0486172c14784631fc2024c18583d307aa04dc04b805f25e243e42958679055a20a4905830500e9025e09b8f9d06c60aac8898af1119d024e00e802509b600b42a4853b0b1a002401e85cb08c63f841478243053608843588271066e0d9407a806300be2764375809305aa44f41558c3702b2230a049c58d0a92024c4678bd71189024e2c6854908620f4403a403d805a16242a4858f004a007401e885f05ae0a7a01ec02d003a00942c785490a7616242c686b103e618742e28297007a0f5404992f121f214aa049c1370d620d8c889870f057626944cf82c1136d00f600487131fc20a5c1b290df01ea018c375803d07b203ac00d82d5012d00f63758334805b009400e8009000a07f418583d3005a176c2e7813f053d00b616c84db121e23fc9099119043a16142f38243051e06f401e8fbb0fc22b52012c01d04e20024063858f0a8a152429d858d10ca0094358828f0496)) (q (ReplayFast.packedGroup 6 0xdc52c846b1dfd00de52681b302ee00f44aa8173043a121c3c18769006e01e4249877f0eda021c52785e307ce29442298efe810f0cdc52681b302ee00f44aa8173043a121c3c18769006e01e434987b109061f0c138825f04e2124c522829f231207e44f84079a73e291425a8207149d00de090825b00061b7c3d486d9149a00f44aa81b302e6087419b83b70172085401b849325de293c1dc82ef14b208ac2d885bd07ba131c88a9098806f06cc526803d12aa087412d82150172048400186d90ec605cc24387830f6205dc34c8037077e165411b40378366293401e8955043a096c10a882f1056021c06e8143028e1a6405c812100061b7c3d486d902e6121c3c286d30efe1db43c187b101ae0bf435c807906da02948218349006e1c2206bc3ed01ae178c34c84870f061ec43a6834d069e140402a814924960d7c7db408785de048412d80030db21d8c0438f250459021e52c8a4d007a25540d98173043a121c3c187690bc60fc418b83190d32096c05c812100061b743a186db0e4e1b643c087530f621e2c239882f10560ee4043822d0b6a08e2043c2fd196e1ae430b808702120a1c3604149890e1e0c3b4877f0eda0f9c1dc86370e9a050c0a483ed269613cc1a6836b09c6129212fc2931449096e0d98de8847312941b58394846f16641dc8613149e09c43e1422d8242000c36c80b9149a06cc01e8955043a05cc52c822b0b360fa2115c763078218dc1f4421d886608560378a50836706cc2498405041f410452941b3949a06cc52c901f14a60ffc5278177040f1c0c3e18a4904e21fea0d9c4650d46294c1ff85cf08d6293c0bb92cf21ea445c1f041398cf219c423f8138812700241038b83041e028c10a82b50a922dfc11581b317021a5c10e803d131614fc2a791a7154a0fcc0d38092843b081c5c180a3042a0ad40d98549007a0054115852116fe2e2c5c0850316ae3afa10ac2071706083c10a8b810536002410e4215807a085400a8b74842b2d9401e8985045a08545bf422d840e15245c1422b841e081c5c1803d0bb6031a10ec54f0a7e0872051c0a3044b00f44a4421d8bd2103a051c207170615248f489eb040e2e0c0518271050a09e450992291685028e4f58b7f014601142838210808b01143f34215a3d20a143f382138e6e1e745ae4211802a27e2107c3a9041e277c15989c4841f0ad415f8af6836727ac5b282b91606081c5c180090ba2083c32581b30a9224d45bf84310a9e14fc2f4923f09fe084491a898a8423130c2bb82d911e23232107c207206e2e0a0d9c9eb16ca0ae40d98b02841b022434c840500b23362103c207241227aa103c2c3264d080e19d9163044d08061e2914483e32ac49368a6c834708e4100402b89a200ac11b81cb0345078e01e83572545077e2c6862280cf00f403341d18a960012010d2f10041073e2388a7c83830704162871a8383267c16089a4837b005403041b9806244ac8c240e99cd649e40744037806e133c79541938d4a135c32b85370b0e20cc5fd41918322064a0dbc1fb002906ce14d85d72321065e04787e683270c8c96587e50765064619186730d02468a0c2c1850d3a37e20c2cabd0d2e2afa0bfc44907861dac24a8679235d05e630d884d07990586007801700cd05762a480048133056404c410f821e064a09fc32b0a3d04e613181b682672a0c62b8abc824b0f0c021411b86820d2c77241198cd63f4a08bc4d9062104564218efe81e3137400240ef8686361a075c30b06fd018629084a900c21354924893b0bd21a1a070c0e101f5032623d89b4815f197c29940738f6a2c4a032c2cd134e28142828a0280c312dc257851c80bb00241d2403d807a497c02e817f00e500b6030802d01910186594884b164500f6075803d02be02bc7da403d81d605fc4e880eb03ee497c0308009007a05fc0fd806501f6058407080e708da03bc2e585dd0bb603c410f824481e34e3c89e9375118503be1c682491f7a2cca032c0eb02fe1f0c92f806500c2002407580ef02fe03ec0708191007a07ec2f3853101e227742e2837b07360f62078c62f061a2472077c00924be0184075817f01f611b40708065007a1b940fd852101de0bfc901820301e2155c32f889481ff17a487340f19042295c2ab8553121503be29089f11d7d01fe548807f17c503b60df8e7081d700f40fd800481a70cec0d54069a09607b45fb91fa807b00f4034817f01fa0174039c0610dd500f60398069007a0932039c0d300ca03b488a84af0956129c030805d00d205fc05781f703e23d74039907b1e3619c433b8f3505be221a039c06503f601cc034803d02fe18bc07d80e701ca03aa076c069007a0934034817f01f60394073803d03f6034c03280730c5e411c0fb80eb8dca208408b40e981de39aa06cd14322c617e47cf40d382fe01a491680fe80d3497c030805d00d205fc37540c993a6110459d408f8a064342046c915177501fe284850517c101a60bf925d00ca01a403ac39d112501ce26c80c880d30184079803d02fe0f6c034828f001201cc1e3808f0af6092c88e8861223501ce01e83db0496447403f406983ee00240348885007a0f6c0798271053e1c5c1278073011a01d2039c06500c205fc1e3808f0af61d9c03981191e7a03c41d8888080eb00f41ed800900ea019403f8ea725da07ec07580d2811b) (ReplayFast.packedGroup 6 0x41ac021863f25390ca60b8808b100a3d3c3a086670d9e284c3ab9095003d0c9e3588a0e864b093c5fb81a716a6435400f8a0a852b053414a432183020394649431d80aa05ea184c43f1569033634c80cc860730c457841b991222b9c1ff840517e501b603681b92246126c181423d88fe3d72116c1e10032158a008c011045905fe008852282fb00443c9414f80221e3a093c0110d81045e008878c809f013c0dd40ad95e202b2084c4d705aa118a075c0eb021200242e640eba66e23fc07541098612195c0be40eb8b9a135c96e832108c500ce0bf8671029d004662d8127006633841e88c4100220bec23a8473047a33ac09484470ef61d0c0844033988200440198127077a1afc3a184db01d6197c084838f19ba4dd42c68cf10246339a084c74f18e903ae00883bd0eca1de417d8c4108ea11cc11e874919d500466208cc700220e2c62d812708ea11cc1ea83d319d61ddc670401181d6331c0088ce7024e137c19b9115185e0d2c678401181d60cdc663831d024e0e6429881170b1a00440c589dd02110c766638c41024e316c66e83d5063a33aa0a7c66f029d03ae620812708ea11cc6638c5b064e0c94675812901d6280498b89fe81d731046758129024e11e423a80eb06524c5c50b4329988233ac094812708ea11dc0c89317143903ae094812709be11e423a847708e6286440c8a23143e0c8c0754327a0fe33ac192c3d5024d048e1a28122864314bc0be431d80da11e423a839106e611d423983910e9108f66208ceb0726331a093cc4119ee31d497a86f50dbe08f462d812700050a4e14987c8863341541d9407180e223b218bc17125590c2e2e1817882930c342f681488613002408442618c4a14820e3c02f224a4cc2076c1c724f901e644d807901d9071e0e381bf039a39f20e3c1c71c050006000826085670004159430580022dca084c001021101a60008068837b00040de406180020182038c00100e10216000808483d300040f44301800224ba17fc00111850bf600084c485f3000442642f1800220f2176c0010ff10b7e000886e85b3000442f404f8002013a16bc0010d750b5600085be839f00042d3419d80021d9a0bec00108b105e600083e482cf00040b3414fa0ee0f0c931411183064e7a086d0a1058628e2043cf41010d02b67f68a97151210fc548408782ee163c2c485490a8a14ec00480870bd22cb42e28194810f00040bb8ff9215e163c2c4854903f600542a580ad021a45ec42f8ea7010d04360008ff903f600540f9854b0a76340c28792fd02260cb409b85490b1e1624004883d02d204442fd85f90ee62ab40ce83d524d902b60008177026e15242a590af0a76340c28792fd02263fe4086814f0862163c2c481f30b1a07ec00a8545001207e409080f9042a05f4110883d02d2044432785fb09f205e434180ad16aa073c3fa417d800245ec42f8ea702fa11543e68af8811b023448a8a76823320d4281811885a703c42aa42c183fe16c412540cf8002033c07880c72426211212ac16b02da094601e898a840b039479941958a8a14ec355858d001221920adc4db032a169491084630cae196c23f4049807601220a9c43b0eb9033e4d180c68003054c06e8001007a085489d4001998a0b0400080cf000a07ec00a815d05aa056c1698b87215e06aa067c25518d632fc0c68ce480030b04138825518da331416b8c7f00720684376871500020b0463f823104e20954662911d19f6033c6304001846232641388c8d195e000412882a30946081216bc2c118da33143be8c8d00663394843834516390b0616c82d3007a16340fe42b38a7218c2157c69f11610aa62828a96854b049c6bf429f82da3272024c04906aa019a130c26110b50a4e0d6870c851b3d9c38e87d0850f1a5c2c140ff8a42002429f84d501fe00242a9853f050e0a3408b800f09aa077c290861f0d46162c186806107ca0f6c32085ab07990a362a9889302a50a1e4ee8520840f00ec103424184ba10a201ac6f5006a09048544277832a15ca039c55300e503c62a280f084eb05d401e83d684db0c7417842678862108a132d33707bd098e004840684bf0fec1fe425b83f21c1a0f2cf1903c908e622b86e6846f01543ed422d9fe218420f8c1c1150e296415f89b680e703740e182ef00e6070c2a485db049a00f406341c383f22f1c0fb81ef15c2157c7b78bc713262f140b9901d086204dc15d89f882cb174c28a862e82bf00bc2b890551e29054668f834b1d1903b60768e3281f703ec72184cb1c5d03ee26684d31db100be2b88f1502be00bc43b4095812a1a7c34a8c02812b2e8c3488ba6805f00bc2b880951e2a0a741d8816503f903368808360805f15c478a815f02a203ec01785711e2a05641d6832b09ee13bc27d809504ea4bc40ae816125e200140e890af0b1e07e41d58f3f03e2024c42a8897038624a2017c5711e2a054404a83b1092e3dbc0fe4007805e4ca40938007019908ae7a88710843b13741cc80dd222908562a58892841f05dc3e14207808e019a0d9c03b00cd064e06e8892804300f401040ef9a1603bc6c9406989aa471c28c84ed11fd01368258bf7009a01a20a4c6ab0c59050e01e81fc8213136c0c9852c81bb00f400a40d780c61472052c0a5158210e454f40a58866205a043c037149501e644c889a806f083c52681b3043a)))) (q (q (q (ReplayFast.packedGroup 6 0x2a147a487390f0e07ec4b38173233e0bbc0898ac721c22ae20dcc2c3150906564da8a8505862b1a07fc1ef1485008e1dc826c8017002c0fd80150045033e09b81d88047137400580090a76021c03182bb07aa0f3c0ca891f0d6207a40dc400b89ba00f400a91150622002c07f893b11fe1554297820d03fa08440dd802302f60a3c0674023924a008c46a42118eb2056428782b10125083607f88ff007a005449d84dd0622002c88a81ef03863dbc7ae8af112ba2a8451e8a9f02e62fb42028fb1154503fe26e803d002a0c44005911500120bbc07f853f00c608340f78f6f0d520aec21886590cbe08f44328af1122e25745509235153d083617780630a7e00f400a80ff09ba445400481fd041a09dc0638937049a208448b88e7149a0c74693420d97ee0aec578843108ba2a8453c8a9f0fde2a620c7ce6f031e3b1a0fad11911d9079e49081e683d70a6c8a641e7913e38ba0ecc2bb00c5072688984f5076506de27281e6813328cc1d785a30b4a026208ec1810d663e147d8811d036e03f40c0803d052a073a0dbc2f3036e03f443c82950a4200ec0ce8ab10676412c076411d85e604720dbcfb10d66148408e891f059a3c0208ec1811eb60474070866f052a0c8417488370562087a08ecfb1253e04740c086b31f0a3ec494f81c9007a1f0c0db41c9963e270c58c8b1b20da1b0c0f78aca836f06dc2db82c51402251c4fe80651406100430741b7952e2f9414184c91d75047608e8492835f34e41a58f04835b15fc36b80a68353060c87a4033889200ca0cdc0e7210106464f885211e01040669c81011e0902960528a9d06122aea0bcc6a70cbe123a0b2c9570522259c4c78279130103ae07585c7121d028e0f5926480c7018c05189eb02ca283c0bc9232814707e405141658d62028a031c0a302ca282c0318401064d028e0b28a0b00c628440518403080227e45079037142a3dbc4f592ed08920ca431b8a0c8147018c30089a9122628440bc81651416178c43887b70f721e1c39d819113d6028c4a4832f1ede283a051ca1102f2018c0b28a0b0bc618044d4891310e21ee439d80a3032305e43f3822482f306440bc89d68323018c13e89a882f305e419089ea82f30cb4031416582f227ac185806302ca27e40c88a0f02f242144f5419180c605e40c889ea82f30c8c0b28063041a05944fc80631ede283c0b9811903ea28420b2c28d01ce06a40c080f8814707dc4f5406380c609c40bc8a11066a120c509803d052e0a6c14e89a913ae27144f5878904261cd4505871f05d606b419289ba80c70cd40bc8a110906284c4d481b713d6084c505819b00c6275c2f582790f121cd4398871f1ece43547a381a717ee26ea031ca13036e27ac4d480e500c609fc05189c480c7284c9b0819b02f2284419a8483036e27ac01e894910223d240ec87cd05fa10c44fc81652452285402187f3137606c40d7822b1f2a018c382419b942605e45088335090606dc4f58213141626a401e81ad13ae066c17a84ba835b05e45088a090aba0cd44a4817301be17ac13c8789095a0cc439a81c90359066e0728a130147066c05141b79f62284a0bcc1f9036e27e40bc89eb03f6252419a81f3135226ec02c83ee82f327ac0fd817904220bf619a8a1307fe0bf45054179865628242b489eb066a284c13881b713f20ffc0bc8a0a865707ec4a4833513d6284c4d4834113f2145c1a18055068a3d243988f6701fa0a5c4eb92df06550d161388279259217cc4eb43439426022c19a84bf04e209fc8a689c48683022c350805920ca12fc1ff830b14150cd650980d5141d0cc64a48a110d3e2014504432f88024b1a194c03d129205c416d828d1416178c32882cb0d2e0cb491c8731022e157c2ae89bb141212ec049886d167d0c8e0fb8948841b27e41388f85141e00f44a481f5064628420fac17303ea26a410689ba86471a6401e8949080a435c3c2879d0a063d540f789ba861709c416d82fd142609ec14089d7138a17f442980a285fb0b6c00485f125de0c2c355862d218e168c289840b01450a364f5803d12920bf402a828d1352275c83485fd24d20c4c1ab8a0906522cf413882851422431c50942fd93d60c8c50982fd06150c8e4f58323065b0a144d443238d36180401e894902e20b8439c875f065e0c4c191832d141245c4508432f8d3600f44a4817105c21cdc3ce82fd142215fc27f8362851b00f44a4800900aa018c4d482790652282459c83230d0221d433a41a983f2039c0d483210f9d06a6508832f142626a402a939113ae07bc13e89bb051a06a437d9342865f0604073829d1ee2158439f42fd8d62283c07380fd01f23e74138818113d61f344f5827110220bf43408565065a1c9217ec6b11fc2039c408843121020bf4021432d94261a6c01e894902e20b8439c875f06260c8c504905f065707cc4dd41918d621f64508803d129209c43f387370f3a0cac0c889f90a0615fa195c03d129209c40c180e714120ca402a80f88617284406a8213803e0c4c01e894901ce0cac5048f7113f20c2c13887e7042626a2185c03d12920cb43c5873b0fce00f44a4801f06260cac50488110be2039c16d8093065e1a8c321830b0fd90cbe16d80930976066c4eb827913510cb601e8949141e17c4804906b21ce010a195c69f17e905e62f888110d621aac50781790f9a) (ReplayFast.packedGroup 6 0x12c013c017006e2bc4057803d03fa009c281829d0191009e6c98e431e0a34ec7798027025a01b2025c0af1522256c51d85530abe2a5c92b843503fa22b411c8a8e805f2a444ad8a8b0d3a2fd200dd2431e01005e04381f90a96152401e8015002e03cc07a8893005e0aec0678071119a44f40d5920b0036101414d8b0e805f00f400a8037002e00342a5889301ea03cc2c4858f03e6021c0fc853b0a9203c4004846f227a0b7c0b4802f07a20fe4025815f083a106c17680d280970364069402f801a237468481cf02ce00bc05040378b1a00f400a82612326031a016c1090c4240b200bc58d1f3a15242a5808703f200b400b86b10536032442b8227119e002c89e82ab014a11bc1218114802f152c0f9802d051e005c43f8af0802f152c01b858f03e600b414785450a76152404381f904e200243588227015a014c2b58139036a012c4688f3f002e0eaa025c1ab06060cea01bc58f1fbe00b42b4858f05e20a3c0f9804b007a00240b480ff053615242a5808703f209c40568af1155a25f4064888f004a00dc3e68a61136201f40a34037804a2a0446b8396805b00b42c781bc805b15242a5808703f2163c0f9802d03b214ec00485450bee0a5c2a4854b03f21cf464381c8805b07e4043854b0a9207cc0de81d9052e09c412e8fdf007a026c2498037005a0df406080970a121e420ecc1d900a621fc19d88be837b07cc2a4808703f206f402581d995e207c20dec5690a92152c0fc829705b206f40e4c23f15e200da0dec56918620c62025c1b500960722099d11316a6412c24e8f2682071abc1b440eb88ce01a600a8068819b00f400a9117000a14842548489248e03ac35185ef0c5902be1088abd026603240de810308022abc0c087c3037a02bc56280cd05320762081c0af158a033408181d9858a2952081c1d904e206f40c08211157a02bc56280cd10021e0c3b484430d2600f44b282bd0f8629c4557826b14c63d6c16780df096a19bc1db81ef14820224371907309d2040c55091e3156d07660de818104222af40578ac5019a20043c187b10e3e04cc06482c514aa0af414c8a710f8609ac5578a63200a0b0480341bd819a02bc10640cd819a26ca099c1331f622a0a099c133037a474c4d941bd815e080a099c0af158a00f44b28211157a05cc55081d90f0a1b4c06689b300fa04cc1618a82826700f44b281ef07d62902066c0af158a01d454190b1056e29c2057c133015e0334245864305de4912099cfb1019902be06685cf08ce3ec401e8009037a031c05740cd81ba03342a98aa0819b00f44b280c904222af45498405019a402c2ed8a8304960bbc4d9807d248a082c5319241028d033652a80cd04e207dc94f8a82819b2954108803d01922af4549840512ca04cc4d9807d057e2a0c0f780cd148104ce108802500ea04ca108c211208226ca108d0371ede0836541820385862b120fbc271050209cc064922914c503062b380c0819b022406641c5839a03220ddc17b019607120dcc24d043105762778fdc810b00240424113a74e029a012c02505de02960129041004a0e2c03780a4804b044c0dc8024822740dc089815d03761ff401e86410862122c540812b1a320afc9858a530416176c23e8dcb0a92031a0aec1bb022640dc21887fd0c821aa40fb929f0cc20f4c0ae41f78262294c87482b914dd06ee08990371361044e4558441086200f449e8173037603242a489b301ba269c08991ab0f0a1e744d382cd0afe26ca0ddc5cf07b600f41e48015007a002432085cf05ae17bc2a192470c5e0a740634113837200243008405155a186408987fd114241ac56085f90e65044e0dc8601155a0e2c218811305de02920dcc43125d9066e5558bf11355051e0b88c9d0e6a1ec438f869b077616c412581ff04b2051c18b41138226066a0bbc337067a2d4c19d407582ee07e401e8015026e055c0028075212d055e01e8015023903de25580f68003055c00041958bde0aca07fc4b701fd061606e8214828318bc1fa4135866e080a085c009087903fe253856c806f292c01b81f081ef12e42d2887a80e30aec0388062819304d407f8a43019203da07fc1ef0269032608589b501fe2b1c0648abf026a062435a903b092e2a8c8508ac2826b032455f810b206e0652085c0c920822afa07fc0c9206e2afa07bc1f712cd032608580c9158e26d40dc80f71486042c24180c9085a07dc4b3820903f22b0a07bc0c9021607bc0ca40c9821626d42418549030a03fc01e8967026a2a147d6913d029a055c55c80c926de1f343c282710da6154c55180a700aa03da09ac03d12ce1524561810b136a07bc52186e9026903fe53980ff026b154c55140ff8a922b0c09a8a8503ee259c08589b50dd203fa09ac10b056a26d2098c64108a204c2085c10b158e04d4561814103ee07bc4b38a4302e6157c3b08aa304722ae421a92568283042c8588eee826b07ec4b3817302162b1c09a8aa303b21e1436981f9150a06ec0f98a43046e0dd209ac1bb08d21faa085c14102ee042c09a8ab88217474c84d8a73021618ec24181f303de2a140ba8185154608349a7934b21562aa20a0c03d02ee050404381fc8283290c4b3817303f22b0c85b81351546050455c420d888210cc10689b4837709c40dd8aa303f22a143e68433041b01bc55c41d98d2648720ddc27103f2)) (q (ReplayFast.packedGroup 6 0x9c402a8053040a00f4021804b172e29dc4c48b95171a011c9d4404b94ba09c402582f7056a0142029ca5d01ca09c46da8a5d00a62cd41388053041e01860308a5d04e246f40218f27076e019c5ca89e9172204145b1406780a20ad4025406197262a42029c575013e2974138864907650146535828516f1012e4d382851409011e0b5817113d1010e2c68043008e15a4998854901ba152c0fc804b0402021c89e81aa8097010c2b483b3066e0cec4499054808f011c014404980122a92023c1850a9603742a4804303f600042c6808703f20cec0068ca710ae03145e1404381ba000402180470092071c40992fc8093450c07e40478d62163404380dd0a761514000813300120e8c2a5854901ce07a40288125240a03a40648ebd1dfe183478240438b1e162429d854b0a8a002402181e905f2108409f83808087037429d8545000204cc0fd8009154a1ac42c78589074607e42a585490002010c16c80fd048a00340b08647070d010e12686e51042200c75d403b912603f201bc3d501360bec0008245026e009415d899e803b06c400e4031809238d2017c14b1c7d00ae2818507019100960128029800203f2012c003000200ec01080ed008e037403340039d0a00047598e2f0462000c76d80290ca2009476c835d039a1a349a040258052194471780031db613440008eb30462163426a802f004a3f4473781bf0d1a067a012c029000600047598e2f04620024017802b1dae16347d889350c86195401b802505de154c049402b8b1a194476d80011d6638bc23380cd1a561a34015402f8b1a00a4300802f1dae00f4075402f9c5e000c76d84d100023acc26a858d0c023f4473781bf033e1bcc39586ed0df200a4328823101ba05746bf818f025a09ec16440299afe38bc0018edb09a200047598231198600c403592f50dda1bd437986ef0e021b2c3ca87290d7a00bc7d18f991f4e127c25185270a5200a476c835d039a16e428586910ca605fc2c087a10f2e1d547b38395010644cc16187c904a60a22014ce2f00063b6c97a86ed0e0200bc7cc8ecb1f46149401486f50d9600c42448689009500be01480dd005e02bc01bc0011d6638bc0df81cd1cde04bc76c402f85463a5c15382a1005238bc0018edb25ea1bcc39487950dda1c0403584d100023acc1188cc3006e243c0dc824f005e14c42448ed906ba073414480610abe15640ee402f9c5e00c403580031db64bd437a86cb0542010c01b805305463a5c0008029121e06e412780dd054e1bcc39487950dda1c042688eb30462330c76587bb0abe00bc030828912760312030c02f05ba0adc0bf85930b71014e0418121012500de1538e2f00063b6c97a86f30f2a1bd436586ed0e0201ac01880011d6608c4661838b010644e415e8ed707363b2c01b87ba80870a8406e82a31d2e00a471780031db64bd437a86cb0062014c030838b0736010a030c0011d6638bc487893b03723b641ae806c80a70a8400080dd05463a5c15380291c5e000c76d92f50de61e5437a86cb0dda1c040188eb30462330c76587bb26b2157c76b802f00a6243c03081b91db201b63ad81c480a701ac1c58083057a16ea014ce2f00063b6c97a86ef0d7a00c426880011d6615e42c68ed906ba0734014850b09ce30c4737404b8716010e89c8ed6800738bc0008eb30462006c76c81cd26821bd436f8dd7054a000c6eb40378abe16ec017c6030c0a18240be40299d8e3b6419d81b6804f2d7c13c8baa8037000426b801b01fa13bc0f1858d01ad006e06e84d700361634065401b800203f4010801b1cde39e46b48e731cd2380c6d884d3067208d440a8129200239ec1e88e768037069c06e803d0002135c2c580170b1a3ec40b181fc802f0374059401582e205b44a8400f8aba3d84827400b80020b9a002c693087e422a000c00b000a00040c1803d09223dbc1ea80c680171ac4000c0dd002a005c01b803d04e203c4002833d000207f406381e107aa04dc15d80290016006c18883d304ee003c0c582d304824be404d80431699006e1c5855307321ecc04e801b239e280c4f489fb04ea4d7a00dc0ef0036448c36387010f76054200dc11b1a65002e00b8005007a000406383d50576005419e803700363bfc017800a800300f400a8017000a0cf417181ef000203e200ac027009600f400b80c705ca002400a80f1000a0a6414e8049112603cc2a0823f04be200c0c8404b89b6009c00b8037007a002400a800502c20f54024821d0076224c09b80990aa6012c0fe87bd045a15bc2e5855680970b9414c829d04b641c2013c03715e2009c025800b802e00dc01e8015000a0f5400583d3057604dc012822f035e269a025c027002e00dc57880af007a001400580c7004a07bc11f829914a628dc1048954804f005c01b8af1015e00f413880dd00a6009c548895b00962a2c0b9855d03de350c53b4027806e009c57881d101de0e740808399001204b401782e3061e1e8a017c55307320e7409b8266804f0c4c06e8017006e00f457880af00a600bc01e8017006e2bc405783130aa607441ce8027026e0aec4db893d0d222fd2013c03715e2014c2a080dd03a2009c01e895f154e05cc00b80af09ba0024138811903de032402680c70bd20f4c7cf402783a20e641ce838b004d014e01b80dd15e207441cc839d002e0e2c01e83a10762) (ReplayFast.packedGroup 6 0x3c6a010cfbb1f2a013a00fc001017e037407e80011b6a001a00ec0dd003a000400f8a5b004200bc2d2907102b612c403e40218002009c01086711e69009e0c1801c80433c6c00e401f822202ca00ec019008600042a08551010600740658f34803b00bc00c80430002136c00d85a50aa6321c7d0937f0a8e4d24009801d231a017c0268142803b06c40a140078086000408e81430042007c00d8001003a4dfc7d082f3023a00642a98163040e026400382ad0355008600e801f003600642a8854100024d8404d800b0266146c009401d8002047400c85530aa2150402186b700420124051801d0015008600082f3023a00642a9805500423aec021814308fa022459f831b20ca009c0cd402180020bcc08e801f003600642a98043004203b405780c910ae00ac2028ccf1d7d00860218001023a00642a986b7003e028c10382d9000e091200fc001049a00642a88043000200bc01080cb003d00be00081408033010c000801900760374017893b0c5d00be021803b11fe00640008041005d00ee00c80010a7e153c01d86a3012d00ee02180dd0126000c00c8001104200ec066806902ba0c7c56f807280770064000802f849a050200cc00101ba00ec017801b0032000c32f8001010a09dc19d80ed00b601ca017c02f0086136c00085552232268c2978093000602841e882f308de0a5421740a1844204dc0fa80632206189c720409381ba000401d402f81ba000401d84db0086006c000937f01ba024c88c88ff1f42175c05080a5067600bc0fa81c3178500be2eb84db0086446400083d108de00bc2178ae9029a2f62052c5d726fe4a942f886310d5e22fc09a88791e290286021911911fe00049bf840d02162ba409a850f1e29016e1c984e0807b006c00080210006208402180cd0716440c010800300b635944108043019a0e2c27f8e451b4638fc0d1803d0c1602d47c781870b220f8c06d405b808603341c58021133100f63058d65007a16c402180cd07160bec8818337008603340038596807b133c02185bd0f521d14183838b019a1eac72140098012016a00ec0090039005601e8014813b00240814069807a01a204dc00901ed026601e8176812f00241b4409380120c02044c03d02c9021e01e80d0801b00f40064083801217da009c009002501f6004873280f700f449e4077807a256203ac03d131101c601e899680df00f44c6406b807a253a033c03d12d1018601e895080a700f44a0404b807a267201fc03d129900d601e894a806300f44a94025807a266a005c03d00610016002800b1636047414c8004801700140c08005004a280c00582c517d1009603a8005800a0bbc01a8055007a26540258be1172a1a840ba806114064a0c0128113178d00160d28be9172a001415b8fab16ed00d65ca804b007a00945f0806117b62f1c21987cd132a001401a8a0300fa364201ac2711f8500962a991d30349001601e806117b600d45f4863700962f843498431132a05cc0128bc708de00fc9a7934b179a0d9c1d88ae3011200141c78052807f01845ed804b17c205cc87087850da6051405580552131009601a8469034a00d45f48995071611a4501806117b6041c0258be102e623a447590e10efe1e143c5876d0da607bc91280af15c600941688089024e02a4055803f017601dc03d902704ad00d601a846b1406119c5e3807d0031014e01280ae8097014c0258b9520820662030c061172a019c5f486410faa04c45018b1b00020ae41738b77029a0ac2033c06f14060af489e8b7680c30b6c030806f034901862288641091601bc50180670aa62f1a01ac03d132900c602181fd005b00040ab4027804e09f41428b4a803f001c01e8043052a21e400f862f029221ac0f681fd03020674182401f808614840b782490451001e0008003003e35941c5801b01f60c1c3a386f7000e372c53e8e24800f007c00d838b0006359407d83070e8e1b34370802d1b46001c00c402d890a440c0e68235003637b200fc03d02c2010c0168521061a077c00f80da805b000c1c593130cca0f84234844f00620004317816f0f86266441080c903020734249802d00c100c66f68f092336390a017d13d217a11ba016ce3f005e0cfc01840198086356c01a801900e2440a00cc02d071603346c98019006a356c26982fb03ce00046b981cd03421bbc35e8d8f0c1a421c7d48d692226361a016cd0b1b1e020c0354019803200b2036c03d02c100660438d4f1b1e00d400c8d870672356c9c081cd00d9021e01a8d5b1b1e00646c383391a9e1d2c6ca40839ab6072c016c0011ae5006600080191ae600d46c78d5b1a16072c0aa4019800235cc6c78d5b006a00646c981cd031900660008d7303c200646ad803509de3e440668357076215d41c58379005a02f46ca406b806a0d1c8988d5a806b353c6c7806b1b2a00946ad881f006a363437a86df018645b405b8d710b5e02d43798729000235cc305828b049e093410d406b9ab6353c0358d5b00e308ec6a7406b80e201ac6bf4071804a442c266806d8036364a035c0b907a63632033c2db00ce2f8422082bf056a1f3458d8b7710da2972033c2c300a740dc5f4405180fa3e4a025c189009641ec5f4404b8d6a012c7f58a0280970b141348b1a808f29740238271008603947db852102f629dc4d382c3152e4964945404794ba))) (q (q (ReplayFast.packedGroup 5 0x8402f8449257900de06e802100be112c95e80850166018c57e807300de00bc00280590066016c20183151a82450c7764021a626037406a808500c6060c820840900de00bc0028059206e008c010806900de015c01780a70da21b3c37e876d002641143e2836700fa047c0e98bf70105003e989800e804301bc034805700e6017c12387710da60082017c0371502410401b8a81206e2a1c0448077134a024453c82bd021a29a489e8a7f0c6e00bc0f88a7b07622cfc10581e4812300dc540845b006e4bb4540402b8c0200aa046c5d70025022e122801280e3093400940439f42006c8c8402b8a1200aa01dc03717ca022c5cc803b00e204440218b5880e3022c5cc803b17d60a1454b403b806e2f94989808b173201c400287e70e721b5401d803717ca41045038bcb0fd2029a01dc07101162e640028271011a453c5e7803b15ca02441478b3e8123022c01b8be5208222fa046c08d17d60aa4002408d806e03545f2403b8076022e01b8f6f17c9010e13c8a96805700ac04440058086001200ac0430029022602180ae80ff010c03f406580860192042c0430119020e0218adc80fb010c3ef407380862ea2037c04300dd0186021806080d3010c4f9406380862ef202fc0431761012e021804a80bb010c50d405b80862eb202bc043177d01460218c06809f0b0c01a40038006005c691402380862e8a007c00725e601345ce8051174a178c00386b117460944007802316922d5c59f80df15b623c42af82928047001c027904103061f1425d400f809e2e9c5cf8637000e41040878a790d622e8c0288ba50a0a02540318255009a2e7445d82511736022c9d4855d001e0a1c02b836f06e21e843cc872f0ebe1e9c91283a711e6008a028c0d5000d013e81b8006809b001c024c18300021f0a020c1a717ed00ee0f0801e806f120c003402f8116054a013c04304c900860b58050803f010c0a1401d80864dca00cc04311fd005e00393130325001e06e8001000e03f2009c0dd0032010c29080170032135402180cb000e004c000886b095202742408142802f006400980430002037400b80910bde491a00bc017003300bc009c00102ae004c2a981790031004e021801301ba136c2ef93670b42007400f8007055a00dc1138ae8803f010c05880138036004c26d804300023e8400e80dd000e0ab40dd822307ed004e000937f1f42007c356819505aa004a00fc0d50031007601d8027003a007c10d84b30002060c010403b81ba007400f80010436001c10b8f95095612cc02e4027803a007c10d85ad042e009c06e84ab096600040038f9500b9009e0218f6f0306050c158815915fe) (ReplayFast.packedGroup 4 0xb2c0159041206e006415b80130042021c436913d00a601ac2f28637004604f409d80250c2200443d7855d0e3a00d402090cc804b18dc2f285b10b6a194c2d9824b03fe096439187210e3e1cbc37f814f202610440ea855b0f8202046dd40238bca0014142869b059613c491c81a70e622fdc08b855d009d0086142804480330014142802b208240dc0228030802f001c00f800f002a00140158017050a0abc39b879d04dd005e00280130586410481b8067119e4b544368b3f15550056002869b0056410481b8089002a0a1417084f10e72069c36a801703ae2fdc02e82c300a1005e8209037002d003e0028007208240dc007808900b2005e02582c300c1003e00387e904e2003c002827100aa410481b81a9002e023c14f803f0bc6076a00bc403004a0b0c01f400f80aa00140c19041206e01640cb840321ea2acc16189ac801b01c4954808a800b001c00280550051001606a80dd010a0014820800d00ea27a40d6800e801b00a400b804901ba02cc98982fb004201b40069037003e008c00c91248047027c2ba82fb076a009c20a4021a2860cea00bc0d5002e000406e80b3005e000c03c80210fb2412c19d40219802011c00f4005806e008c010805f01ba001481b8057089200cc02d806f00c602cc0428403208201a42228f0e80df)) (q (ReplayFast.packedGroup 3 0x24003800b0076000c161806480130024009400d801e004a005c00b008e004a001ce2b0002000c07e40098306093435681110baa0a54070804326fe00340ca8262800700f4009822100aa0004004800319621bd43a28ebb0072048c75f40098012037400981eb001d002600982990011003e00f8007008d002619081811eb6038408e800904660032003c04d000200b4002800f000e060c82083371b6a03f414a887901c606cc81b89e500e244f484182ff08b60072007c02d0056001c8209037003e00140078015002e004403d89b702e20704467886d06660b1a008c017066e02cc003800f000a0a1400f80150d36) (ReplayFast.packedGroup 1 0x100e2023400080dd023a0374003800100e2006c0048005001a000c6e5807f0f9a0bcc09580648013000406e90371ede410400280710036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25881 : (runProg 6 (evenMask 217) (s25881,get4 s25881 0) p25881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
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
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h30 h40 h74 h76 h84 h86 h88 h94 h104 h106 h108 h118
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u82 := (R u118 (R u88 (R u86 Z1115 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25881 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4130,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1236,Z5153,Z1236,Z1236⟩,⟨Z2248,Z5814,Z2248,Z2248⟩,⟨Z3071,(R Z7180 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R Z270 u22 22),Z4420,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1407,(R Z5264 u84 84),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6232 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),Z7392,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4620,(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R Z1734 u42 42),Z5532,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2661,(R Z6688 u108 108),Z2661,Z2661⟩,⟨Z3517,(R (R (R Z7824 u40 40) u104 104) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4836,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1918,Z5678,Z1918,Z1918⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z6995 u70 70),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4182,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1288,Z5181,Z1288,Z1288⟩,⟨Z2338,Z5870,Z2338,Z2338⟩,⟨Z3108,(R Z7226 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z349,Z4472,Z349,Z349⟩,⟨Z1447,(R Z5282 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2515 49),Z6416,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3274 63),(R (R (R Z7613 u40 40) u104 104) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z671,Z4696,Z671,Z671⟩,⟨Z1789,Z5551,Z1789,Z1789⟩,⟨(R Z2698 u84 84),(R Z6813 u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3577⟩,⟨⟨(R Z887 u22 22),(R Z5060 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1977,Z5721,Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R (R Z7044 u74 74) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4240 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1308,(R Z5219 u84 84),Z1308,Z1308⟩,⟨Z2363,(R (R (R Z6075 u40 40) u70 70) u104 104),Z2363,Z2363⟩,⟨(R u127 Z3153 127),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4522,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u30 Z1513 30),(R Z5309 u84 84),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u113 Z2538 113),Z6536,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R (R Z7672 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z730 15),Z4755,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1827,Z5586,Z1827,Z1827⟩,⟨(R u118 (R u86 Z2789 86) 118),(R Z6875 u108 108),(R u118 (R u86 Z2789 86) 118),(R u118 (R u86 Z2789 86) 118)⟩,Z3633⟩,⟨⟨Z973,Z5104,Z973,Z973⟩,⟨(R Z2108 u42 42),Z5752,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2991 u42 42),(R (R (R Z7100 u40 40) u74 74) u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3874⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4370,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1375,(R Z5243 u84 84),Z1375,Z1375⟩,⟨Z2388,(R Z6158 u74 74),Z2388,Z2388⟩,⟨(R Z3226 u94 94),(R Z7327 u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4568,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1631 u24 24),Z5464,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,(R (R Z6631 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3420,(R Z7760 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z752 79),(R Z4778 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1868 u108 108),Z5648,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2821 63),(R (R Z6917 u70 70) u85 85),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3688⟩,⟨⟨Z1129,Z5134,Z1129,Z1129⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5783,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨Z3018,(R (R (R Z7145 u40 40) u74 74) u104 104),Z3018,Z3018⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4142,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1260,Z5157,Z1260,Z1260⟩,⟨Z2295,Z5853,Z2295,Z2295⟩,⟨Z3086,(R Z7185 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z308 15),Z4432,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1416,(R Z5268 u84 84),Z1416,Z1416⟩,⟨Z2477,Z6256,Z2477,Z2477⟩,⟨(R u127 Z3261 127),(R (R (R (R Z7469 u40 40) u85 85) u104 104) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4638,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u106 Z1749 106),Z5537,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2667,(R Z6721 u70 70),Z2667,Z2667⟩,⟨Z3525,(R (R Z7831 u40 40) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z794 79),Z4849,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1923,Z5707,Z1923,Z1923⟩,⟨(R u118 (R u88 Z2889 88) 118),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4194 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u30 Z1295 30),Z5186,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2343,Z5992,Z2343,Z2343⟩,⟨(R Z3118 u108 108),(R Z7234 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4482,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1492,(R Z5290 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2526 113),Z6428,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),(R Z7618 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z689,Z4710,Z689,Z689⟩,⟨Z1801,Z5558,Z1801,Z1801⟩,⟨(R u49 Z2718 49),Z6839,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3585⟩,⟨⟨Z922,(R Z5064 u84 84),Z922,Z922⟩,⟨Z2015,Z5729,Z2015,Z2015⟩,⟨(R u113 Z2953 113),(R (R Z7049 u74 74) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4314,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5224 u84 84),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u106 Z2375 106),(R Z6098 u70 70),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3164 127),(R Z7280 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z455 u74 74),Z4534,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u30 (R Z1526 u22 22) 30),Z5420,(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨(R u49 Z2543 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3375,(R Z7736 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z736 15),Z4759,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1834,Z5599,Z1834,Z1834⟩,⟨(R u118 (R u86 Z2794 86) 118),(R (R Z6889 u70 70) u74 74),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3642⟩,⟨⟨Z980,Z5109,Z980,Z980⟩,⟨(R u106 Z2115 106),Z5759,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2998,(R Z7109 u74 74),Z2998,Z2998⟩,Z3880⟩⟩,⟨⟨⟨Z194,Z4380,Z194,Z194⟩,⟨Z1389,(R Z5247 u84 84),Z1389,Z1389⟩,⟨(R u106 Z2392 106),(R Z6184 u82 82),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3238 63),(R (R Z7336 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4577,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1659,Z5510,Z1659,Z1659⟩,⟨(R u49 Z2610 49),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,(R (R Z7778 u40 40) u104 104),Z3465,Z3465⟩⟩,⟨⟨Z758,(R Z4783 u84 84),Z758,Z758⟩,⟨Z1873,Z5657,Z1873,Z1873⟩,⟨(R u127 Z2840 127),(R (R (R Z6925 u40 40) u70 70) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3719⟩,⟨⟨(R u88 Z1161 88),Z5138,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2193,Z5787,Z2193,Z2193⟩,⟨(R u63 Z3036 63),(R (R (R (R Z7153 u40 40) u74 74) u104 104) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4154,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1268,Z5162,Z1268,Z1268⟩,⟨Z2319,Z5860,Z2319,Z2319⟩,⟨Z3093,(R (R Z7199 u82 82) u85 85),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z331 79),Z4448,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1424,(R Z5273 u84 84),Z1424,Z1424⟩,⟨(R (R Z2502 u104 104) u108 108),Z6272,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3266 63),Z7574,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4676,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1761,Z5541,Z1761,Z1761⟩,⟨Z2681,(R (R Z6743 u74 74) u108 108),Z2681,Z2681⟩,⟨Z3542,(R Z7847 u108 108),Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4858,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1933,Z5712,Z1933,Z1933⟩,⟨Z2912,(R (R (R Z7018 u40 40) u70 70) u104 104),Z2912,Z2912⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4206 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 Z1299 30),Z5190,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2348,(R (R Z6004 u40 40) u104 104),Z2348,Z2348⟩,⟨(R Z3122 u108 108),(R (R Z7252 u82 82) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u88 Z396 88),Z4502,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5301 u84 84),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 Z2530 113),Z6446,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3298 127),Z7631,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4718,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1814,Z5576,Z1814,Z1814⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6851 u108 108),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3614⟩,⟨⟨Z961,(R Z5069 u84 84),Z961,Z961⟩,⟨(R Z2027 u104 104),Z5744,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2965,(R (R (R Z7061 u40 40) u74 74) u104 104),Z2965,Z2965⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4326,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1343,(R Z5230 u84 84),Z1343,Z1343⟩,⟨(R u106 Z2380 106),(R Z6120 u74 74),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3177,(R Z7291 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4542,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5427,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2550 49),Z6568,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3394,Z7747,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z744 79),Z4765,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1844 u40 40),Z5605,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u118 (R u86 Z2798 86) 118),(R (R Z6895 u70 70) u74 74),(R u118 (R u86 Z2798 86) 118),(R u118 (R u86 Z2798 86) 118)⟩,Z3661⟩,⟨⟨Z990,Z5113,Z990,Z990⟩,⟨(R u106 Z2168 106),Z5774,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3004,(R Z7114 u74 74),Z3004,Z3004⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4390,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1394,(R Z5255 u84 84),Z1394,Z1394⟩,⟨Z2401,(R Z6200 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3249 127),Z7359,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4588,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5519,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3491,(R (R Z7799 u40 40) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z766 15),Z4816,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1886,Z5661,Z1886,Z1886⟩,⟨(R u127 Z2849 127),(R (R (R Z6964 u40 40) u70 70) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3738⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z5144,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2214,Z5803,Z2214,Z2214⟩,⟨(R u127 Z3050 127),(R (R Z7158 u74 74) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4174,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1283,Z5168,Z1283,Z1283⟩,⟨Z2328,Z5866,Z2328,Z2328⟩,⟨Z3097,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z341 79),Z4458,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u76 Z1432 76),(R Z5277 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2509 49),(R Z6338 u85 85),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),(R Z7592 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4686,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1774,Z5547,Z1774,Z1774⟩,⟨Z2694,(R (R Z6772 u40 40) u104 104),Z2694,Z2694⟩,Z3559⟩,⟨⟨Z878,Z4872,Z878,Z878⟩,⟨(R u118 Z1956 118),Z5716,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u49 Z2926 49),(R Z7031 u70 70),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4218 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1304,(R Z5211 u84 84),Z1304,Z1304⟩,⟨Z2356,(R Z6052 u70 70),Z2356,Z2356⟩,⟨(R u63 Z3128 63),(R (R Z7267 u82 82) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4516,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u30 Z1506 30),(R Z5305 u84 84),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u113 Z2534 113),(R (R Z6466 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,(R (R Z7667 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),Z4728,(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨Z1820,Z5582,Z1820,Z1820⟩,⟨(R u118 Z2782 118),(R (R Z6865 u40 40) u104 104),(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3618⟩,⟨⟨(R Z966 u84 84),Z5088,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2095,Z5748,Z2095,Z2095⟩,⟨Z2987,(R (R (R (R Z7075 u40 40) u74 74) u85 85) u104 104),Z2987,Z2987⟩,Z3864⟩⟩,⟨⟨⟨Z160,Z4358,Z160,Z160⟩,⟨Z1364,(R Z5234 u84 84),Z1364,Z1364⟩,⟨Z2384,(R (R (R Z6142 u40 40) u74 74) u104 104),Z2384,Z2384⟩,⟨(R u118 Z3211 118),(R (R (R Z7300 u40 40) u85 85) u104 104),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z524 15),Z4550,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5454,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2570 113),(R Z6584 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3412,(R (R Z7751 u40 40) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z748 79),(R Z4773 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1860,Z5616,Z1860,Z1860⟩,⟨(R u63 Z2808 63),(R (R Z6908 u70 70) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3682⟩,⟨⟨Z1038,Z5125,Z1038,Z1038⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5779,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u106 Z3008 106),(R Z7131 u74 74),(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨Z251,Z4406,Z251,Z251⟩,⟨Z1399,(R Z5259 u84 84),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6212 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),(R (R (R Z7378 u40 40) u104 104) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4610,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5528,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,(R (R (R Z7818 u40 40) u104 104) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z786 79),Z4823,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1900,Z5670,Z1900,Z1900⟩,⟨Z2859,(R Z6979 u70 70),Z2859,Z2859⟩,Z3745⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z5148,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2238 u108 108),Z5810,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3061 127),(R Z7171 u74 74),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4134,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1256,Z5154,Z1256,Z1256⟩,⟨Z2250,Z5815,Z2250,Z2250⟩,⟨Z3075,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3075,Z3075⟩⟩,⟨⟨(R Z272 u22 22),Z4422,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1409,(R Z5265 u84 84),Z1409,Z1409⟩,⟨Z2454,Z6243,Z2454,Z2454⟩,⟨(R u127 Z3258 127),(R (R (R Z7427 u40 40) u85 85) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z618,Z4630,Z618,Z618⟩,⟨Z1735,Z5533,Z1735,Z1735⟩,⟨Z2664,(R (R Z6713 u70 70) u74 74),Z2664,Z2664⟩,⟨Z3521,(R (R (R Z7826 u40 40) u104 104) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4838,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1919,Z5679,Z1919,Z1919⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6996 u70 70) u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4184,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1289 30),Z5183,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2340,Z5871,Z2340,Z2340⟩,⟨Z3110,(R Z7228 u82 82),Z3110,Z3110⟩⟩,⟨⟨Z353,Z4476,Z353,Z353⟩,⟨(R u30 Z1452 30),(R Z5283 u84 84),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u49 Z2518 49),(R (R Z6422 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),(R (R Z7614 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z678,Z4698,Z678,Z678⟩,⟨Z1796,Z5555,Z1796,Z1796⟩,⟨(R Z2699 u84 84),(R (R Z6822 u40 40) u104 104),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3578⟩,⟨⟨Z888,(R Z5061 u84 84),Z888,Z888⟩,⟨(R Z1998 u40 40),Z5722,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2946 113),(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4242 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1318,(R Z5220 u84 84),Z1318,Z1318⟩,⟨Z2364,(R (R (R Z6076 u40 40) u70 70) u104 104),Z2364,Z2364⟩,⟨(R u127 Z3154 127),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4524,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1516 30),(R Z5310 u84 84),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2539 113),(R (R Z6541 u40 40) u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3335,(R Z7679 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z731 15),Z4756,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1828,Z5589,Z1828,Z1828⟩,⟨(R u118 Z2790 118),Z6878,(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3637⟩,⟨⟨Z974,Z5105,Z974,Z974⟩,⟨(R u106 Z2110 106),Z5755,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2992,(R Z7101 u74 74),Z2992,Z2992⟩,Z3875⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4374,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1376,(R Z5244 u84 84),Z1376,Z1376⟩,⟨Z2389,(R Z6166 u74 74),Z2389,Z2389⟩,⟨(R u63 Z3232 63),Z7329,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4572,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u88 Z1649 88),Z5470,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2595 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3460,Z7767,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z753 79),(R Z4780 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5653,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u63 Z2826 63),(R Z6919 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3697⟩,⟨⟨(R Z1151 u24 24),Z5135,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2189,Z5784,Z2189,Z2189⟩,⟨(R u63 Z3024 63),(R (R Z7147 u74 74) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4146,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1262,Z5159,Z1262,Z1262⟩,⟨Z2300,Z5855,Z2300,Z2300⟩,⟨Z3087,(R (R Z7189 u82 82) u85 85),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z309 15),Z4434,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1418 u12 12),(R Z5269 u84 84),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2478 u40 40),Z6260,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3262 127),(R (R (R Z7470 u40 40) u85 85) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4642,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 Z1753 106),Z5538,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2669,(R (R (R Z6724 u40 40) u70 70) u104 104),Z2669,Z2669⟩,⟨Z3536,(R Z7833 u108 108),Z3536,Z3536⟩⟩,⟨⟨Z811,Z4850,Z811,Z811⟩,⟨Z1924,Z5708,Z1924,Z1924⟩,⟨(R u88 Z2892 88),(R (R Z7011 u70 70) u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4197 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1296,Z5187,Z1296,Z1296⟩,⟨Z2344,Z5996,Z2344,Z2344⟩,⟨Z3119,(R Z7235 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4492,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5291 u84 84),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u113 Z2527 113),(R Z6432 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R Z7623 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u30 Z690 30),Z4712,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1808,Z5564,Z1808,Z1808⟩,⟨(R u49 Z2719 49),(R (R Z6841 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3602⟩,⟨⟨Z940,(R Z5065 u84 84),Z940,Z940⟩,⟨Z2016,Z5730,Z2016,Z2016⟩,⟨(R u113 Z2955 113),(R (R Z7050 u74 74) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4316,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R Z5225 u84 84),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨Z2376,(R (R Z6104 u74 74) u82 82),Z2376,Z2376⟩,⟨(R u127 Z3165 127),(R (R Z7283 u82 82) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z465,Z4536,Z465,Z465⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5421,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6552 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3378,(R (R Z7741 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z741 15),Z4760,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1838,Z5600,Z1838,Z1838⟩,⟨(R u118 (R u86 Z2795 86) 118),(R (R Z6891 u70 70) u74 74),(R u118 (R u86 Z2795 86) 118),(R u118 (R u86 Z2795 86) 118)⟩,Z3651⟩,⟨⟨Z984,Z5110,Z984,Z984⟩,⟨(R u106 Z2116 106),Z5760,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3001 106),(R (R (R Z7111 u40 40) u74 74) u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4384,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1390,(R Z5248 u84 84),Z1390,Z1390⟩,⟨(R u106 Z2393 106),(R Z6186 u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3241 63),Z7339,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4579,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5511,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3467,(R (R Z7779 u40 40) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z760 15),Z4799,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1879,Z5658,Z1879,Z1879⟩,⟨(R u127 Z2841 127),(R Z6928 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3726⟩,⟨⟨(R u88 Z1162 88),Z5139,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2199,Z5788,Z2199,Z2199⟩,⟨(R u63 Z3037 63),(R (R (R Z7154 u40 40) u74 74) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4156,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1273,Z5163,Z1273,Z1273⟩,⟨Z2321,Z5862,Z2321,Z2321⟩,⟨Z3094,(R Z7215 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z334 79),Z4450,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u76 Z1426 76),(R Z5274 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2503 u108 108),(R Z6276 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3267 63),Z7575,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4678,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,Z5542,Z1765,Z1765⟩,⟨Z2684,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2684,Z2684⟩,Z3543⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4859,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1942,Z5713,Z1942,Z1942⟩,⟨(R u49 Z2914 49),(R (R (R Z7019 u40 40) u70 70) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4210 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 Z1301 30),Z5191,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2350,(R (R Z6030 u70 70) u74 74),Z2350,Z2350⟩,⟨(R Z3123 u108 108),(R Z7254 u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4506,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u30 Z1501 30),(R Z5302 u84 84),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u113 Z2531 113),Z6448,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),(R (R Z7645 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4720,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1815,Z5577,Z1815,Z1815⟩,⟨(R u113 Z2738 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3615⟩,⟨⟨Z962,(R Z5070 u84 84),Z962,Z962⟩,⟨(R Z2028 u104 104),Z5745,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2966,(R (R Z7063 u74 74) u108 108),Z2966,Z2966⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4328,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1350,(R Z5231 u84 84),Z1350,Z1350⟩,⟨(R u106 Z2381 106),(R Z6130 u74 74),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u30 Z3196 30),(R Z7294 u85 85),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R Z484 u42 42),Z4544,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5429,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2551 49),Z6572,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,(R (R Z7748 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),Z4767,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1847,Z5606,Z1847,Z1847⟩,⟨(R u118 (R u86 Z2799 86) 118),(R (R Z6901 u70 70) u82 82),(R u118 (R u86 Z2799 86) 118),(R u118 (R u86 Z2799 86) 118)⟩,Z3672⟩,⟨⟨(R Z995 u24 24),Z5114,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2170 106),Z5775,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3005 106),(R Z7115 u74 74),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3934⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4392,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1395,(R Z5256 u84 84),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z7363 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4600,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5521,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z6644 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3493,(R (R Z7800 u40 40) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z767 15),Z4817,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1893,Z5662,Z1893,Z1893⟩,⟨(R u127 Z2850 127),(R (R (R Z6975 u40 40) u70 70) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3739⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z5145,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2229,Z5805,Z2229,Z2229⟩,⟨(R u127 Z3051 127),(R (R Z7163 u74 74) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4176,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1285,Z5169,Z1285,Z1285⟩,⟨Z2329,Z5867,Z2329,Z2329⟩,⟨Z3099,(R Z7221 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z343 79),Z4464,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1436 76),(R Z5279 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u49 Z2510 49),Z6402,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3271 63),Z7594,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4688,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1782,Z5548,Z1782,Z1782⟩,⟨(R Z2695 u84 84),(R Z6774 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3560⟩,⟨⟨Z879,Z4893,Z879,Z879⟩,⟨(R u118 Z1958 118),Z5717,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u49 Z2929 49),(R (R Z7037 u74 74) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4222 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 Z1305 30),(R Z5212 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2357,(R Z6062 u70 70),Z2357,Z2357⟩,⟨(R u63 Z3140 63),(R Z7269 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4517,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u30 Z1507 30),(R Z5306 u84 84),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u113 Z2535 113),(R (R Z6468 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,(R (R (R Z7668 u40 40) u104 104) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z726 15),Z4732,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1821,Z5583,Z1821,Z1821⟩,⟨(R u118 (R u86 Z2783 86) 118),(R (R Z6866 u40 40) u104 104),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3619⟩,⟨⟨(R Z967 u84 84),Z5093,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2096,Z5749,Z2096,Z2096⟩,⟨(R Z2988 u42 42),(R (R Z7079 u74 74) u85 85),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3866⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4362,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1366,(R Z5236 u84 84),Z1366,Z1366⟩,⟨(R u106 Z2385 106),(R (R (R Z6143 u40 40) u74 74) u104 104),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u118 Z3214 118),(R Z7303 u85 85),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z529 15),Z4552,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1606,Z5455,Z1606,Z1606⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6600,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3413,(R (R Z7753 u40 40) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z749 79),(R Z4774 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5621,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u63 Z2811 63),(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3683⟩,⟨⟨(R Z1044 u22 22),Z5127,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5780,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u106 Z3010 106),(R (R Z7132 u74 74) u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3994⟩⟩,⟨⟨⟨Z258,Z4408,Z258,Z258⟩,⟨Z1401,(R Z5260 u84 84),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6216 u82 82) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z7379 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4612,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1712,Z5529,Z1712,Z1712⟩,⟨(R u113 Z2636 113),Z6662,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3508,(R (R Z7819 u40 40) u104 104),Z3508,Z3508⟩⟩,⟨⟨(R u79 Z787 79),Z4824,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1906,Z5671,Z1906,Z1906⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z6981 u70 70),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z3746⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z5149,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2240 u108 108),Z5811,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z7173 u82 82) u85 85),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4136,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1257,Z5155,Z1257,Z1257⟩,⟨Z2259,Z5826,Z2259,Z2259⟩,⟨Z3084,(R (R Z7183 u82 82) u108 108),Z3084,Z3084⟩⟩,⟨⟨Z300,Z4426,Z300,Z300⟩,⟨Z1412,(R Z5266 u84 84),Z1412,Z1412⟩,⟨(R Z2475 u40 40),Z6244,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3259 127),(R (R (R Z7446 u40 40) u85 85) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4634,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1736 u42 42),Z5534,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2665,(R (R Z6714 u70 70) u82 82),Z2665,Z2665⟩,⟨Z3522,(R (R Z7827 u40 40) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z792 79),Z4840,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1920,Z5704,Z1920,Z1920⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),(R Z6998 u70 70),(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4186,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1293 30),Z5184,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2341,Z5872,Z2341,Z2341⟩,⟨Z3112,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3112,Z3112⟩⟩,⟨⟨(R Z375 u40 40),Z4478,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u30 Z1455 30),(R Z5284 u84 84),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u49 Z2524 49),(R (R Z6424 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),(R (R Z7615 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z684,Z4704,Z684,Z684⟩,⟨Z1797,Z5556,Z1797,Z1797⟩,⟨Z2700,(R Z6824 u108 108),Z2700,Z2700⟩,Z3579⟩,⟨⟨(R Z889 u22 22),(R Z5062 u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2001 u40 40),Z5723,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2947 113),(R (R Z7047 u74 74) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4246 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R Z5222 u84 84),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨Z2368,(R Z6078 u70 70),Z2368,Z2368⟩,⟨(R u127 Z3162 127),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4530,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1519 30),(R Z5311 u84 84),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u113 Z2540 113),(R (R Z6542 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,Z7682,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z732 15),Z4757,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1832,Z5597,Z1832,Z1832⟩,⟨(R u118 (R u86 Z2792 86) 118),(R (R (R Z6884 u70 70) u74 74) u82 82),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,Z3639⟩,⟨⟨Z978,Z5106,Z978,Z978⟩,⟨(R u106 Z2112 106),Z5757,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z2994 106),(R (R Z7102 u74 74) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3877⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4376,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1382,(R Z5245 u84 84),Z1382,Z1382⟩,⟨Z2390,(R Z6168 u74 74),Z2390,Z2390⟩,⟨(R u63 Z3233 63),Z7331,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4574,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u88 Z1650 88),Z5472,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2597 49),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,Z7773,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z754 79),(R Z4781 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5654,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u127 Z2834 127),(R Z6922 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3701⟩,⟨⟨(R Z1153 u24 24),Z5136,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2191,Z5785,Z2191,Z2191⟩,⟨(R u63 Z3025 63),(R Z7149 u74 74),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4148,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1265,Z5160,Z1265,Z1265⟩,⟨Z2317,Z5857,Z2317,Z2317⟩,⟨Z3091,(R (R Z7194 u82 82) u85 85),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z320 15),Z4436,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1421,(R Z5271 u84 84),Z1421,Z1421⟩,⟨(R Z2479 u40 40),(R (R Z6266 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3263 127),(R (R (R Z7471 u40 40) u85 85) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4644,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u106 Z1755 106),Z5539,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2671,(R Z6728 u70 70),Z2671,Z2671⟩,⟨Z3539,(R Z7834 u108 108),Z3539,Z3539⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4856,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1929,Z5709,Z1929,Z1929⟩,⟨(R u118 (R u88 Z2898 88) 118),(R (R (R Z7016 u40 40) u70 70) u104 104),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4198 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1297,Z5188,Z1297,Z1297⟩,⟨Z2345,Z6000,Z2345,Z2345⟩,⟨(R Z3120 u108 108),(R Z7237 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4498,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5299 u84 84),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2528 113),Z6434,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3296 127),(R Z7624 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u30 Z691 30),Z4714,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1812,Z5573,Z1812,Z1812⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6843 u108 108),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3603⟩,⟨⟨Z941,(R Z5067 u84 84),Z941,Z941⟩,⟨(R Z2024 u104 104),Z5740,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),(R Z7055 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4318,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R Z5226 u84 84),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2377,(R Z6108 u74 74),Z2377,Z2377⟩,⟨(R u127 Z3166 127),(R (R Z7284 u82 82) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4538,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5422,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),Z6558,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3380,(R Z7743 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z742 79),Z4762,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1839 u40 40),Z5602,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u118 Z2796 118),(R (R Z6892 u70 70) u74 74),(R u118 Z2796 118),(R u118 Z2796 118)⟩,Z3654⟩,⟨⟨Z985,Z5111,Z985,Z985⟩,⟨Z2135,Z5765,Z2135,Z2135⟩,⟨Z3002,(R Z7112 u74 74),Z3002,Z3002⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4386,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1392,(R Z5249 u84 84),Z1392,Z1392⟩,⟨Z2394,(R Z6194 u82 82),Z2394,Z2394⟩,⟨(R u63 Z3247 63),Z7354,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4582,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5512,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3488,(R Z7788 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z761 15),Z4813,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1880,Z5659,Z1880,Z1880⟩,⟨(R u127 Z2846 127),(R Z6929 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3733⟩,⟨⟨(R Z1181 u85 85),Z5142,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2204,Z5792,Z2204,Z2204⟩,⟨(R u127 Z3045 127),(R (R (R Z7155 u40 40) u74 74) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4168,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1274,Z5164,Z1274,Z1274⟩,⟨Z2326,Z5864,Z2326,Z2326⟩,⟨Z3095,(R Z7217 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z335 79),Z4454,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1427,(R Z5275 u84 84),Z1427,Z1427⟩,⟨(R Z2504 u104 104),Z6292,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3268 63),Z7577,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4680,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1770,Z5545,Z1770,Z1770⟩,⟨Z2687,(R (R Z6759 u82 82) u108 108),Z2687,Z2687⟩,Z3553⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4865,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1945 u40 40) u54 54),Z5714,(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨(R u49 Z2920 49),(R (R (R Z7021 u40 40) u70 70) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4212 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1302,Z5192,Z1302,Z1302⟩,⟨Z2351,(R (R Z6036 u70 70) u82 82),Z2351,Z2351⟩,⟨Z3124,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z406,Z4508,Z406,Z406⟩,⟨(R u30 Z1503 30),(R Z5303 u84 84),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u113 Z2532 113),Z6454,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3300 127),Z7649,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4724,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1817,Z5579,Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R Z6858 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3616⟩,⟨⟨(R Z964 u84 84),(R Z5071 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2029,Z5746,Z2029,Z2029⟩,⟨Z2976,(R Z7064 u74 74),Z2976,Z2976⟩,Z3862⟩⟩,⟨⟨⟨Z141,Z4348,Z141,Z141⟩,⟨Z1362,(R Z5232 u84 84),Z1362,Z1362⟩,⟨Z2382,(R Z6132 u74 74),Z2382,Z2382⟩,⟨(R Z3198 u54 54),(R Z7297 u85 85),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4546,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5443,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z6576 u40 40) u104 104),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3397,(R (R (R Z7749 u40 40) u104 104) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z746 79),(R Z4770 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1848,Z5608,Z1848,Z1848⟩,⟨(R u118 Z2800 118),(R (R Z6904 u70 70) u82 82),(R u118 Z2800 118),(R u118 Z2800 118)⟩,Z3677⟩,⟨⟨(R Z996 u24 24),Z5116,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u106 Z2179 106),Z5776,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3006,(R Z7128 u74 74),Z3006,Z3006⟩,Z3978⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4400,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1396,(R Z5257 u84 84),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z7370 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4604,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5522,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z6650 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,(R (R Z7802 u40 40) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z768 15),Z4820,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1894,Z5663,Z1894,Z1894⟩,⟨(R u127 Z2852 127),(R (R Z6977 u70 70) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3741⟩,⟨⟨(R u88 Z1217 88),Z5146,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2236 u108 108),Z5807,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3056 127),(R (R Z7164 u74 74) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4178,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1286,Z5178,Z1286,Z1286⟩,⟨Z2330,Z5868,Z2330,Z2330⟩,⟨Z3101,(R (R Z7222 u82 82) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z344 79),Z4466,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u76 Z1439 76),(R Z5280 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2511 49),Z6410,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3272 63),Z7609,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4692,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1783,Z5549,Z1783,Z1783⟩,⟨(R Z2696 u84 84),Z6775,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3572⟩,⟨⟨(R Z885 u22 22),Z4902,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u118 Z1967 118),Z5719,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u49 Z2932 49),(R (R (R Z7038 u74 74) u82 82) u85 85),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3829⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u82 82),(R Z4234 u84 84),(R (R (R Z87 u70 70) u74 74) u82 82),(R (R (R Z87 u70 70) u74 74) u82 82)⟩,⟨(R u30 Z1306 30),(R Z5213 u84 84),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2358,(R Z6064 u70 70),Z2358,Z2358⟩,⟨(R u127 Z3151 127),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4518,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u30 Z1510 30),(R Z5307 u84 84),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2536 113),Z6472,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,(R (R Z7669 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z727 15),(R Z4751 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1822,Z5584,Z1822,Z1822⟩,⟨(R u118 Z2787 118),(R (R Z6868 u40 40) u104 104),(R u118 Z2787 118),(R u118 Z2787 118)⟩,Z3620⟩,⟨⟨Z969,Z5102,Z969,Z969⟩,⟨(R Z2105 u42 42),Z5750,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2989 u42 42),(R Z7097 u74 74),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3868⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4364,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1369,(R Z5237 u84 84),Z1369,Z1369⟩,⟨(R u106 Z2386 106),(R (R (R Z6144 u40 40) u74 74) u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u118 Z3217 118),Z7324,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u15 Z530 15),Z4556,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u30 Z1619 30),Z5461,(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R (R Z6603 u40 40) u104 104),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3417,(R Z7754 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z750 79),(R Z4775 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5623,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u63 Z2814 63),(R (R Z6911 u70 70) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3684⟩,⟨⟨(R Z1046 u22 22),Z5128,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5781,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u106 Z3011 106),(R Z7134 u74 74),(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z3996⟩⟩,⟨⟨⟨Z262,Z4410,Z262,Z262⟩,⟨Z1403,(R Z5262 u84 84),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6220 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z7380 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4616,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1725,Z5530,Z1725,Z1725⟩,⟨Z2645,Z6670,Z2645,Z2645⟩,⟨Z3510,(R (R Z7820 u40 40) u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z788 79),Z4825,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1911,Z5676,Z1911,Z1911⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6992 u70 70),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3756⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z5151,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2241,Z5812,Z2241,Z2241⟩,⟨(R u127 Z3063 127),(R Z7175 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4138,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1259,Z5156,Z1259,Z1259⟩,⟨(R (R Z2266 u12 12) u42 42),Z5836,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3085,(R Z7184 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z302 15),Z4428,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1415 u12 12),(R Z5267 u84 84),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R Z2476 u40 40),Z6248,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3260 127),(R Z7450 u85 85),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4636,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1737 u42 42),Z5536,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2666,(R Z6715 u70 70),Z2666,Z2666⟩,⟨Z3524,(R (R Z7829 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z793 79),Z4848,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1922,Z5706,Z1922,Z1922⟩,⟨(R u118 Z2886 118),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4188,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 Z1294 30),Z5185,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2342,Z5968,Z2342,Z2342⟩,⟨Z3115,(R (R Z7233 u82 82) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4480,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u30 Z1456 30),(R Z5288 u84 84),(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨(R u113 Z2525 113),Z6426,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u30 Z688 30),Z4706,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1799,Z5557,Z1799,Z1799⟩,⟨(R u49 Z2713 49),Z6826,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3582⟩,⟨⟨Z917,(R Z5063 u84 84),Z917,Z917⟩,⟨(R Z2002 u40 40),Z5724,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2952 113),(R (R (R Z7048 u74 74) u82 82) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4250 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5223 u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2370 u42 42),(R (R Z6084 u70 70) u108 108),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3163 127),(R (R Z7278 u82 82) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4532,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u30 (R Z1521 u22 22) 30),(R Z5312 u84 84),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨Z2541,(R (R Z6543 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3372,(R (R Z7734 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z735 15),Z4758,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1833,Z5598,Z1833,Z1833⟩,⟨(R u118 Z2793 118),(R (R Z6885 u70 70) u74 74),(R u118 Z2793 118),(R u118 Z2793 118)⟩,Z3641⟩,⟨⟨Z979,Z5107,Z979,Z979⟩,⟨(R u106 Z2113 106),Z5758,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z2997 106),(R Z7104 u74 74),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3878⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4378,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1388,(R Z5246 u84 84),Z1388,Z1388⟩,⟨(R u106 Z2391 106),(R Z6172 u82 82),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3234 63),Z7333,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4576,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1655 u94 94),Z5477,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2598 49),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,(R (R (R Z7777 u40 40) u104 104) u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z757 79),(R Z4782 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,Z5655,Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R Z6924 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3703⟩,⟨⟨(R Z1154 u24 24),Z5137,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2192,Z5786,Z2192,Z2192⟩,⟨(R u63 Z3031 63),(R (R (R Z7152 u40 40) u74 74) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4152,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1267,Z5161,Z1267,Z1267⟩,⟨Z2318,Z5859,Z2318,Z2318⟩,⟨Z3092,(R (R (R (R Z7195 u40 40) u82 82) u85 85) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z328 79),Z4438,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u76 Z1423 76),(R Z5272 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6268 u40 40) u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3265 63),(R (R Z7571 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4646,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u106 Z1756 106),Z5540,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2678,(R (R Z6731 u74 74) u82 82),Z2678,Z2678⟩,⟨Z3540,(R Z7843 u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4857,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1931,Z5711,Z1931,Z1931⟩,⟨(R u118 (R u88 Z2900 88) 118),(R (R (R (R Z7017 u40 40) u70 70) u104 104) u108 108),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4199 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1298,Z5189,Z1298,Z1298⟩,⟨Z2347,(R (R Z6003 u40 40) u104 104),Z2347,Z2347⟩,⟨(R Z3121 u108 108),(R (R (R Z7250 u40 40) u82 82) u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u88 Z385 88),Z4500,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1496 u94 94),(R Z5300 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2529 113),Z6438,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3297 127),Z7627,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),Z4716,(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨Z1813,Z5574,Z1813,Z1813⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z6849 u40 40) u104 104),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3613⟩,⟨⟨Z960,(R Z5068 u84 84),Z960,Z960⟩,⟨(R Z2025 u104 104),Z5742,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2958 113),(R Z7058 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4322,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1341,(R Z5229 u84 84),Z1341,Z1341⟩,⟨(R u106 Z2379 106),(R Z6118 u74 74),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3175,(R Z7287 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4540,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5425,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),Z6566,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,Z7745,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z743 79),Z4763,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1840 u40 40),Z5604,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u118 (R u86 Z2797 86) 118),(R (R (R (R Z6894 u40 40) u70 70) u74 74) u104 104),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,Z3656⟩,⟨⟨Z986,Z5112,Z986,Z986⟩,⟨(R u106 Z2167 106),Z5767,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3003 106),(R (R Z7113 u74 74) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4388,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1393,(R Z5254 u84 84),Z1393,Z1393⟩,⟨Z2398,(R Z6196 u82 82),Z2398,Z2398⟩,⟨(R u127 Z3248 127),(R (R Z7355 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4584,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5515,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),(R (R Z6642 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3489,(R (R (R Z7798 u40 40) u104 104) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z762 15),Z4815,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1885,Z5660,Z1885,Z1885⟩,⟨(R u127 Z2847 127),(R (R (R (R Z6939 u40 40) u70 70) u85 85) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3735⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z5143,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2212,Z5802,Z2212,Z2212⟩,⟨(R u127 Z3049 127),(R (R (R Z7157 u40 40) u74 74) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4170,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1282,Z5167,Z1282,Z1282⟩,⟨Z2327,Z5865,Z2327,Z2327⟩,⟨Z3096,(R Z7218 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z340 79),Z4456,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u76 Z1430 76),(R Z5276 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6312 u85 85),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3269 63),(R (R Z7590 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4684,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1773,Z5546,Z1773,Z1773⟩,⟨Z2690,(R Z6760 u82 82),Z2690,Z2690⟩,Z3557⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4867,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1948 u40 40) u54 54),Z5715,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u49 Z2921 49),(R (R Z7027 u70 70) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4216 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1303,(R Z5208 u84 84),Z1303,Z1303⟩,⟨Z2352,(R Z6050 u70 70),Z2352,Z2352⟩,⟨(R u63 Z3127 63),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4510,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1504 30),(R Z5304 u84 84),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2533 113),Z6460,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3316,(R (R Z7660 u40 40) u104 104),Z3316,Z3316⟩⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),Z4726,(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨Z1818,Z5581,Z1818,Z1818⟩,⟨(R u118 Z2781 118),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3617⟩,⟨⟨(R Z965 u84 84),(R Z5072 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2083,Z5747,Z2083,Z2083⟩,⟨Z2978,(R Z7065 u74 74),Z2978,Z2978⟩,Z3863⟩⟩,⟨⟨⟨Z153,Z4356,Z153,Z153⟩,⟨Z1363,(R Z5233 u84 84),Z1363,Z1363⟩,⟨Z2383,(R Z6136 u74 74),Z2383,Z2383⟩,⟨(R u118 Z3208 118),(R Z7299 u85 85),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z512,Z4548,Z512,Z512⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5453,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),Z6580,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3399,(R (R Z7750 u40 40) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z747 79),(R Z4771 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1854,Z5615,Z1854,Z1854⟩,⟨Z2806,(R (R Z6907 u70 70) u82 82),Z2806,Z2806⟩,Z3680⟩,⟨⟨Z1037,Z5118,Z1037,Z1037⟩,⟨(R (R u106 Z2183 106) u108 108),Z5778,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u106 Z3007 106),(R (R (R Z7130 u40 40) u74 74) u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3980⟩⟩,⟨⟨⟨Z249,Z4404,Z249,Z249⟩,⟨Z1398,(R Z5258 u84 84),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z7377 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4608,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5523,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),(R (R Z6651 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3496,(R Z7808 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4822,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1899,Z5669,Z1899,Z1899⟩,⟨Z2855,(R Z6978 u70 70),Z2855,Z2855⟩,Z3742⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z5147,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2237 u108 108),Z5809,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3057 127),(R Z7167 u74 74),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4180,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1287,Z5179,Z1287,Z1287⟩,⟨Z2331,Z5869,Z2331,Z2331⟩,⟨Z3106,(R Z7224 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z346 79),Z4470,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1442 u84 84),(R Z5281 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2514 49),Z6412,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),(R (R Z7612 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z669,Z4694,Z669,Z669⟩,⟨Z1788,Z5550,Z1788,Z1788⟩,⟨(R Z2697 u84 84),(R (R (R Z6786 u40 40) u85 85) u104 104),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3575⟩,⟨⟨(R Z886 u22 22),(R Z5059 u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5720,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2940 113),(R (R Z7043 u74 74) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4238 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u30 Z1307 30),(R Z5214 u84 84),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2362,(R Z6065 u70 70),Z2362,Z2362⟩,⟨(R u127 Z3152 127),(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4520,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1512 30),(R Z5308 u84 84),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u113 Z2537 113),Z6482,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R (R Z7670 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z728 15),Z4754,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1826,Z5585,Z1826,Z1826⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6869 u108 108),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,Z3632⟩,⟨⟨Z972,Z5103,Z972,Z972⟩,⟨(R Z2107 u42 42),Z5751,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2990 u42 42),(R Z7098 u74 74),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3873⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4366,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1371,(R Z5238 u84 84),Z1371,Z1371⟩,⟨(R u106 Z2387 106),(R Z6148 u74 74),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u118 Z3220 118),(R (R Z7325 u40 40) u104 104),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u15 Z531 15),Z4566,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u30 Z1622 30),Z5463,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u113 Z2575 113),(R (R Z6604 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,(R Z7759 u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z751 79),(R Z4776 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1867 u104 104),Z5630,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z6914 u70 70) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3686⟩,⟨⟨(R Z1048 u22 22),Z5129,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5782,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z3013,(R (R Z7140 u74 74) u108 108),Z3013,Z3013⟩,Z3998⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4418,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1405,(R Z5263 u84 84),Z1405,Z1405⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6222 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7389 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4618,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R Z1733 u42 42),Z5531,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2647,Z6672,Z2647,Z2647⟩,⟨Z3512,(R (R (R Z7823 u40 40) u104 104) u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4827,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1917,Z5677,Z1917,Z1917⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z6994 u40 40) u70 70) u104 104),(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩,Z3758⟩,⟨⟨Z1235,Z5152,Z1235,Z1235⟩,⟨Z2247,Z5813,Z2247,Z2247⟩,⟨Z3068,(R Z7178 u82 82),Z3068,Z3068⟩,(R Z4122 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25881 ok25881)
