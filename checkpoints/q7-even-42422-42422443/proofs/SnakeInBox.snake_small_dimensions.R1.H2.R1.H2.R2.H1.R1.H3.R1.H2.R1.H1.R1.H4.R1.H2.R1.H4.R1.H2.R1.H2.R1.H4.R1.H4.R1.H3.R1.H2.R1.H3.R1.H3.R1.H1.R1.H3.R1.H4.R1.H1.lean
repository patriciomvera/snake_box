import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s30796 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359023) (lf 7305676355290286866468) (lf 90117)) (node (lf 12953329809) (lf 9150548910053085855760) (lf 12953329809) (lf 12953329809)) (node (lf 97926681115943859833552900) (lf 1116998268757835840) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943819) (lf 630578721601978376) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3285391) (lf 8707664936990316838954) (lf 2885787659)) (node (lf 59927477723173) (lf 963883575726948376) (lf 59927477723173) (lf 59927477723173)) (node (lf 7315496973) (lf 115461539487826) (lf 7315496973) (lf 7315496973)) (node (lf 66528306159701) (lf 7305793433487435923464) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10134659219) (lf 1134996726765027356) (lf 909828286778523704) (lf 10134659219)) (node (lf 64325524299813) (lf 819750793317302316) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311441748119) (lf 1062954525352886292) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980598971) (lf 8707628891700623392780) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 702640708586242064) (lf 972886378143219782) (lf 8043618171440365453450)) (node (lf 35738222026805) (lf 100060658843700) (lf 35738222026805) (lf 35738222026805)) (node (lf 843877) (lf 972882535489667132) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 7231871355800711905300) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1335435) (lf 3506487) (lf 7231952429390097743908) (lf 1335435)) (node (lf 10773348927598900822020) (lf 1134992876326060056) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 581701) (lf 1117005965339246668) (lf 581701) (lf 581701)) (node (lf 110016824881924623227781164) (lf 8707529810309797806088) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 24740957921293) (lf 3219847) (lf 9002893906963499352106) (lf 24740957921293)) (node (lf 16040452239) (lf 85765396987932) (lf 16040452239) (lf 16040452239)) (node (lf 7583948877) (lf 945830694914506760) (lf 7583948877) (lf 7583948877)) (node (lf 138555110105316) (lf 9002920909869565952008) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 83418980840614172431630340) (lf 136352529055788) (lf 7969876248729490063420) (lf 83418980840614172431630340)) (node (lf 135801968418983) (lf 100060658843692) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901717) (lf 1098983323445657636) (lf 8120901717) (lf 8120901717)) (node (lf 114852565098911132447113276) (lf 7453331359479384997900) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103914386186381) (lf 7895909104260166680592) (lf 1098993765584797778) (lf 103914386186381)) (node (lf 33538661785629) (lf 1116998268757737524) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925315) (lf 990899676537126980) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 9002812830075578630164) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 8117450188125295378468) (lf 10000343173)) (node (lf 15503646887) (lf 5100699672) (lf 15503646887) (lf 15503646887)) (node (lf 860249) (lf 981897974504915022) (lf 860249) (lf 860249)) (node (lf 16175194343) (lf 6936741458422261956616) (lf 16175194343) (lf 16175194343))) (node (node (lf 85771571798148) (lf 89619861700624) (lf 7231970451485188653106) (lf 85771571798148)) (node (lf 32439150206995) (lf 1134992876326256668) (lf 32439150206995) (lf 32439150206995)) (node (lf 102158438020456222074355730) (lf 846753702135431180) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9150697582724241866934) (lf 6051198665889813790732) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159239) (lf 119857706909748) (lf 990895279094595644) (lf 12282159239)) (node (lf 66524816023605) (lf 113254932774956) (lf 66524816023605) (lf 66524816023605)) (node (lf 120410684874907) (lf 945860936517435434) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664395965) (lf 8707754992490189996044) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414157133615890572) (lf 79169937899536) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 138551351550108) (lf 1135043453861691444) (lf 138551351550108) (lf 138551351550108)) (node (lf 16443613413) (lf 1062960569982378058) (lf 16443613413) (lf 16443613413)) (node (lf 3375385) (lf 7305793440084505690132) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 9002983975657512042532) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 102260219002904) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1053962173196812426) (lf 1117024657037197396) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1990771) (lf 7305739390291907379208) (lf 1990771) (lf 1990771))) (node (node (lf 1140957193) (lf 10939367448) (lf 7969840217733447778360) (lf 1140957193)) (node (lf 31339638579237) (lf 1080949679992700956) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133264076869) (lf 860278798225293332) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303956283577) (lf 7231862344203410636812) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1269787) (lf 927847087293972544) (lf 945863680867319876) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 1080983764853276716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 97863514972210) (lf 16980353243) (lf 16980353243)) (node (lf 974943) (lf 9003001976861882023948) (lf 974943) (lf 974943))) (node (node (lf 1269911) (lf 927820693310636048) (lf 1269911) (lf 1269911)) (node (lf 12953559225) (lf 8855419040162426601526) (lf 12953559225) (lf 12953559225)) (node (lf 15503777959) (lf 129755190755432) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 8707809040083765051412) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3506479) (lf 765702103586127908) (lf 155659)) (node (lf 303139) (lf 9150666003643397701648) (lf 303139) (lf 303139)) (node (lf 125357547602052) (lf 9150512907644345892928) (lf 125357547602052) (lf 125357547602052)) (node (lf 15772246187) (lf 6124985639985762959368) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033517067) (lf 3482023) (lf 7969822195638356869162) (lf 5033517067)) (node (lf 11068532865973856059404) (lf 119852807913496) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59929625468941) (lf 860268901815189512) (lf 59929625468941) (lf 59929625468941)) (node (lf 66528305913909) (lf 8117450172732132589576) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013723795) (lf 100066497314860) (lf 9002956965054864048184) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 100059182432300) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164807) (lf 860285396368900132) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 8707664920497642422284) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 864770297587499024) (lf 9003074066341757288518) (lf 33537050976269)) (node (lf 33539064504365) (lf 1080963973643681844) (lf 33539064504365) (lf 33539064504365)) (node (lf 942183) (lf 105015977771068) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 6936741465019331723284) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1089541) (lf 3359035) (lf 828752498369429540) (lf 1089541)) (node (lf 1368103) (lf 105557411594264) (lf 1368103) (lf 1368103)) (node (lf 729159) (lf 131948912214092) (lf 729159) (lf 729159)) (node (lf 1135039063399416036) (lf 6789140484234552836104) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 945849387216158762) (lf 80999653353768227677749252)) (node (lf 1581231) (lf 85767544471580) (lf 1581231) (lf 1581231)) (node (lf 7583948817) (lf 105012488110088) (lf 7583948817) (lf 7583948817)) (node (lf 8121147479) (lf 8707809033486695284744) (lf 8121147479) (lf 8121147479))) (node (node (lf 10470203538) (lf 819750800632234030) (lf 9002893916859104002108) (lf 10470203538)) (node (lf 9076653869361651925158) (lf 864793387331960876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885015) (lf 860290894061338662) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245757) (lf 8707709956493916209164) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121506840682645) (lf 819734300642869264) (lf 1062968266563846232) (lf 121506840682645)) (node (lf 95507501207548606221221916) (lf 117653516156980) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8929278100447367282850) (lf 1062957271447494724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 7748461254658811691028) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 7748524313849688014884) (lf 11074117765)) (node (lf 1368201) (lf 131948911951896) (lf 1368201) (lf 1368201)) (node (lf 12101532535097922191368) (lf 8043744299713359953998) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 16040943791) (lf 765686710423339016) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 837759150552727568) (lf 9002857882564526833714) (lf 9731956875)) (node (lf 92487031319406406334308386) (lf 9150404801462079504412) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1089988771729391762) (lf 891789698409218060) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305946681) (lf 7231790286609372577804) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 31337759301653) (lf 837769597188259894) (lf 9003074060844199149628) (lf 31337759301653)) (node (lf 11511308765289750364184) (lf 131948912148524) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1126020317460381850) (lf 93465468461098) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445872513900345000124) (lf 8707773006888699510796) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 778273) (lf 1116971880478572560) (lf 778273) (lf 778273)) (node (lf 516151) (lf 864791189114060854) (lf 516151) (lf 516151)) (node (lf 16443547813) (lf 115461539561554) (lf 16443547813) (lf 16443547813)) (node (lf 3490073) (lf 8117450179329202356244) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 1098968476817358884) (lf 11208417415)) (node (lf 837765199679471754) (lf 981890277923356696) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5167996941) (lf 9298140915524447191126) (lf 5167996941) (lf 5167996941)) (node (lf 8255332403) (lf 8117396129536604045320) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956873) (lf 89620667007004) (lf 9002857885863061717048) (lf 9731956873)) (node (lf 33538661834773) (lf 7896134290838605381660) (lf 33538661834773) (lf 33538661834773)) (node (lf 48933972254741) (lf 860290892853379092) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315284664) (lf 7969732107153134878732) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3959644179) (lf 113262784528460) (lf 972885278631592004) (lf 3959644179)) (node (lf 138001394393267) (lf 837765192095268910) (lf 138001394393267) (lf 138001394393267)) (node (lf 138553297944732) (lf 882810542673657912) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105583) (lf 6272631656766815633428) (lf 2105583) (lf 2105583))) (node (node (lf 1564823) (lf 1116971880478769168) (lf 1564823) (lf 1564823)) (node (lf 17248559289) (lf 864793388674187322) (lf 17248559289) (lf 17248559289)) (node (lf 8121098345) (lf 1099008064269221996) (lf 8121098345) (lf 8121098345)) (node (lf 3326245) (lf 8707836061681529323540) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 6936777502612443775012) (lf 1204357)) (node (lf 1351843) (lf 783712100156669976) (lf 1351843) (lf 1351843)) (node (lf 127008023109831) (lf 1135012667535818816) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930605) (lf 6936642379230459625480) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624254603) (lf 3342709) (lf 7231970447087142141994) (lf 13624254603)) (node (lf 61026049810471) (lf 1080981565829988376) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532717199) (lf 860285394489851912) (lf 131405532717199) (lf 131405532717199)) (node (lf 112434676543674628493180980) (lf 7748524298456525225992) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161436819) (lf 105564055535660) (lf 8707854095871248138296) (lf 14161436819)) (node (lf 65424633258023) (lf 5637570604) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108003719927611542) (lf 882795693293994020) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926889558077) (lf 7305739392490930634764) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 85835946946058649289785356) (lf 981863889643962384) (lf 1062960569982451786) (lf 85835946946058649289785356)) (node (lf 68723570860077) (lf 102260219002932) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925349) (lf 891820484734795844) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 9002776801278559600660) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 7969840206738331500580) (lf 4630585349)) (node (lf 56628540137479) (lf 131948911886360) (lf 56628540137479) (lf 56628540137479)) (node (lf 5973270537) (lf 1117010363385823308) (lf 5973270537) (lf 5973270537)) (node (lf 138554573168868) (lf 7453223270889304653832) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 81000834017453136398098436) (lf 3359103) (lf 1062942977796407338) (lf 81000834017453136398098436)) (node (lf 1581201) (lf 783712102170083356) (lf 1581201) (lf 1581201)) (node (lf 925713) (lf 1098953083654496264) (lf 925713) (lf 925713)) (node (lf 16712130791) (lf 8707836055084459556872) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 927837191689322542) (lf 8707773033276978577468) (lf 1237015)) (node (lf 1515577) (lf 105558217064492) (lf 1515577) (lf 1515577)) (node (lf 67626072694859) (lf 1098983323579875366) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224719085) (lf 7748515293456293724172) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572181645) (lf 79170474704912) (lf 1099008059235991656) (lf 121506572181645)) (node (lf 139101174472891) (lf 1080977167783411764) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047258181) (lf 108864469794886) (lf 7047258181) (lf 7047258181)) (node (lf 3260685) (lf 8707691946493453205524) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 8117477209723059650596) (lf 13221798021)) (node (lf 1515657) (lf 100060658843672) (lf 1515657) (lf 1515657)) (node (lf 99740291179273090748661770) (lf 9298140911126400680014) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855513644349823500462) (lf 6936777487219280986120) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 107212048072720) (lf 9002893911361545863218) (lf 11745222795)) (node (lf 133603213631667) (lf 9297996768450533867548) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610195) (lf 972882532268441612) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955258445950812216) (lf 8117234002149041668108) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 48932092846101) (lf 864793393975787578) (lf 8707755023276515573828) (lf 48932092846101)) (node (lf 16711622839) (lf 1117005965339246636) (lf 16711622839) (lf 16711622839)) (node (lf 51133398294557) (lf 846774592856358962) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056891) (lf 945832894541742092) (lf 1056891) (lf 1056891))) (node (node (lf 188431) (lf 8043600150440423374864) (lf 188431) (lf 188431)) (node (lf 1564855) (lf 8855301946572114755638) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 118760074444888) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 7969885233938512265236) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13745036271621) (lf 3162467) (lf 6936804525309719674918) (lf 13745036271621)) (node (lf 8633913991695749628042) (lf 113254932774936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59929625469003) (lf 9298239996915272777818) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662547) (lf 7231970428395444469768) (lf 16443662547) (lf 16443662547))) (node (node (lf 10805715081) (lf 819744752848519196) (lf 7969876246530466807864) (lf 10805715081)) (node (lf 64324987412501) (lf 1080949679992766492) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045589) (lf 909832138022010900) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410180837560) (lf 6936723446222775697420) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10537361547) (lf 131954482479180) (lf 8707854102468317904964) (lf 10537361547)) (node (lf 138001260109995) (lf 819750795330633774) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248788697) (lf 972882535221231672) (lf 17248788697) (lf 17248788697)) (node (lf 2056383) (lf 7231862348601457147924) (lf 2056383) (lf 2056383))) (node (node (lf 2214830097) (lf 8855364976076177129488) (lf 2214830097) (lf 2214830097)) (node (lf 614467) (lf 981886979388637242) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 6789032397843495747592) (lf 7315742763) (lf 7315742763)) (node (lf 3195179) (lf 1062930883168501780) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 801730900605157412) (lf 1204359)) (node (lf 1351717) (lf 85767007469592) (lf 1351717) (lf 1351717)) (node (lf 963883583311200390) (lf 9298276011418640646208) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 110016824881924623630630956) (lf 7748299118475156291592) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624369291) (lf 3449251) (lf 9002857878166480322602) (lf 13624369291)) (node (lf 11745452175) (lf 1117024657037197336) (lf 11745452175) (lf 11745452175)) (node (lf 130855776895118) (lf 882780300131205128) (lf 130855776895118) (lf 130855776895118)) (node (lf 1135043461982863588) (lf 8707754990291166740488) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 46732801155093) (lf 117658683621420) (lf 9003074058645175894072) (lf 46732801155093)) (node (lf 101717107957911) (lf 136347495333932) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603545) (lf 972882533879054372) (lf 48934106603545) (lf 48934106603545)) (node (lf 68726792364093) (lf 828739304229896204) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736230924) (lf 702640710196887568) (lf 9002984000946279481426) (lf 85837127663781805736230924)) (node (lf 68723839311925) (lf 105558753935412) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925351) (lf 945863680263340100) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 7305712375291212873748) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 7305793448880598712356) (lf 2483200005)) (node (lf 12282355879) (lf 95662612267032) (lf 12282355879) (lf 12282355879)) (node (lf 565257) (lf 1117024657037197388) (lf 565257) (lf 565257)) (node (lf 7449960495) (lf 738665112659066888) (lf 7449960495) (lf 7449960495))) (node (node (lf 702640716170477700) (lf 3539327) (lf 7969822200036403380274) (lf 702640716170477700)) (node (lf 131954281660560) (lf 85767007666204) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438020456222141603906) (lf 860280996711710732) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880247) (lf 9003001974662858768392) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838675991) (lf 1080959579020197934) (lf 8117540273311982485564) (lf 5838675991)) (node (lf 35737953558553) (lf 981890277923356716) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139091) (lf 846770194809847850) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224653501) (lf 8707745985290935238668) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8117288054694580748428) (lf 783705505100316688) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 138551351550138) (lf 136347495596084) (lf 138551351550138) (lf 138551351550138)) (node (lf 7315693605) (lf 990902975072010314) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 7969840197942238478356) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764803079) (lf 3227987) (lf 8707809048879858073636) (lf 4764803079)) (node (lf 32438747488267) (lf 1080963973643681816) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410416439435) (lf 1080981565829988436) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242088) (lf 801715507442368520) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892968591) (lf 13086588952) (lf 9002983983354093436978) (lf 13892968591)) (node (lf 1089971177395601554) (lf 9298023790048298139676) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51132995624981) (lf 76972794044428) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775554777) (lf 6272631652368769122316) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 84628054252200188107210772) (lf 981886984287633466) (lf 8707773037675025088580) (lf 84628054252200188107210772)) (node (lf 33539064487979) (lf 136347495596076) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556749) (lf 945860937054306354) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007735) (lf 8707836057283482812428) (lf 1007735) (lf 1007735))) (node (node (lf 1319067) (lf 864770298930003984) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705601592) (lf 1116992771199696950) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911047) (lf 120959097700444) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 8707773011286746021908) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9731907717) (lf 3211625) (lf 9002893904764476096550) (lf 9731907717)) (node (lf 33538124898317) (lf 131948912148504) (lf 33538124898317) (lf 33538124898317)) (node (lf 7315497029) (lf 105015306608690) (lf 7315497029) (lf 7315497029)) (node (lf 16846315731) (lf 8117414143935113560072) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 89620667269148) (lf 9002893914660080746552) (lf 5570207763)) (node (lf 31339638464533) (lf 8855401011470265925660) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 990896931314827284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255135803) (lf 7231889365801174908940) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 1135026963804553306) (lf 9003074065242245660740) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 9150666020136072118318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14765719712) (lf 882810542942093372) (lf 14765719712) (lf 14765719712)) (node (lf 1153058960071049406) (lf 738671709728833556) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 4362346513) (lf 1080943082922999824) (lf 4362346513) (lf 4362346513)) (node (lf 1663171) (lf 9150666026733141884986) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 7453115184498247565320) (lf 16040960235) (lf 16040960235)) (node (lf 3375405) (lf 9002758795676143108132) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 155653) (lf 3408175) (lf 7748398213060121411620) (lf 155653)) (node (lf 1319057) (lf 9298122862643030704144) (lf 1319057) (lf 1319057)) (node (lf 15302435010) (lf 1135012667535753280) (lf 15302435010) (lf 15302435010)) (node (lf 16040943787) (lf 8707493781512778776584) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 3408241) (lf 9002812842170206535722) (lf 5033271307)) (node (lf 59926403915789) (lf 981897974504865816) (lf 59926403915789) (lf 59926403915789)) (node (lf 59929625468997) (lf 118760074371160) (lf 59929625468997) (lf 59929625468997)) (node (lf 66528306159669) (lf 7453367386077380771848) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10403094675) (lf 95668450738220) (lf 8707773031077955321912) (lf 10403094675)) (node (lf 64325524299797) (lf 837765192095219756) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804250415303) (lf 1098983322371915796) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315739) (lf 9002776796880513089548) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 79167790186512) (lf 990900776652734534) (lf 1286173)) (node (lf 35738222026797) (lf 100061195714612) (lf 35738222026797) (lf 35738222026797)) (node (lf 876645) (lf 990896933999181884) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 7748380189865518874644) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335443) (lf 3522871) (lf 7305739405685070168100) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 95660598984728) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5973270597) (lf 1135020364117164108) (lf 5973270597) (lf 5973270597)) (node (lf 139104396091627) (lf 9002677715489687502856) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42333143965709) (lf 3375485) (lf 891806191687614506) (lf 42333143965709)) (node (lf 96218744414351) (lf 837755296490553372) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302231057) (lf 972882532000006152) (lf 5302231057) (lf 5302231057)) (node (lf 2023543) (lf 7969939270536971042824) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840616371454885892) (lf 138549404860460) (lf 8117450201319434911804) (lf 83418980840616371454885892)) (node (lf 135801968418967) (lf 100061195714604) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973385241) (lf 860280998456541222) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792886373586534460) (lf 7969840193544191967244) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572230797) (lf 8855139796094808195088) (lf 990910672257384536) (lf 121506572230797)) (node (lf 68723570810925) (lf 1135012667535654964) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925283) (lf 107764958167108) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 6936804515414115024916) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 882795693897973796) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 113254932578328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 729097) (lf 1080977167783460942) (lf 729097) (lf 729097)) (node (lf 16175194319) (lf 7231889363602151653384) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 783715955024183312) (lf 7969840214434912895026) (lf 1171471)) (node (lf 32439284424723) (lf 7084369465202851627036) (lf 32439284424723) (lf 32439284424723)) (node (lf 133605361377491) (lf 882810539720867852) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 6272559594774731063308) (lf 2039929) (lf 2039929))) (node (node (lf 14429642887) (lf 131952334995508) (lf 8707854098070271393852) (lf 14429642887)) (node (lf 66524279119897) (lf 5637767212) (lf 66524279119897) (lf 66524279119897)) (node (lf 1126020867820241098) (lf 972882534281707562) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139104127525053) (lf 7969903243938975268876) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 270363) (lf 927820693310439440) (lf 270363) (lf 270363)) (node (lf 1564735) (lf 7084387493895012302902) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 1098989372571549770) (lf 15906676933) (lf 15906676933)) (node (lf 3408153) (lf 7453367392674450538516) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 990882084955062308) (lf 13355786375)) (node (lf 102816082649227) (lf 105558217064472) (lf 102816082649227) (lf 102816082649227)) (node (lf 5167996997) (lf 1135039055815114836) (lf 5167996997) (lf 5167996997)) (node (lf 7852679251) (lf 7453313342881852227592) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035172900632860393480) (lf 131952334995480) (lf 8117414170323392626744) (lf 10035172900632860393480)) (node (lf 31339638579221) (lf 1116978477548535836) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672078421) (lf 860280997248581652) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905641107641) (lf 7305649320498383061004) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1946378251) (lf 981890282822516800) (lf 8707809066472044118084) (lf 1946378251)) (node (lf 94905178124558541550600218) (lf 1117024657037197356) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853149) (lf 1062954527366152242) (lf 14832853149) (lf 14832853149)) (node (lf 115457138689183988937637950) (lf 1062926485121990668) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 79170474967056) (lf 1269903) (lf 1269903)) (node (lf 12953559201) (lf 9150666024534118629430) (lf 12953559201) (lf 12953559201)) (node (lf 1108016365720617126) (lf 129749620686943) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3227941) (lf 9002956945263654748180) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 8707628904894762926116) (lf 77978150488493595035746308)) (node (lf 319523) (lf 9298239956233342550032) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 981890277923520576) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 6272559592575707807752) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3178869) (lf 8117396148228301717546) (lf 9597722763)) (node (lf 11068532865973856010252) (lf 131948912214040) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1695823) (lf 860277697908342792) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 882780300735184904) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161207443) (lf 100060054863916) (lf 972878681561825336) (lf 14161207443)) (node (lf 1499191) (lf 102258474123308) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 860288694903832612) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 9002812825677532119052) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129237020685) (lf 79169937670160) (lf 945866979402203210) (lf 51129237020685)) (node (lf 33539064504349) (lf 1116992771199516724) (lf 33539064504349) (lf 33539064504349)) (node (lf 942187) (lf 1062954528037240892) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 7969759133148945661972) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 872488965) (lf 3391803) (lf 8707691955289546227748) (lf 872488965)) (node (lf 30239724199943) (lf 5100634136) (lf 30239724199943) (lf 30239724199943)) (node (lf 860231) (lf 136347495596108) (lf 860231) (lf 860231)) (node (lf 131957302051044) (lf 6936714436824497684488) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 8707836073776157229098) (lf 81000834017446539126980612)) (node (lf 1433745) (lf 1080949679992438812) (lf 1433745) (lf 1433745)) (node (lf 925773) (lf 74773770788872) (lf 925773) (lf 925773)) (node (lf 8121147447) (lf 9002956938666584981512) (lf 8121147447) (lf 8121147447))) (node (node (lf 10000416900) (lf 837765199141748782) (lf 891816087292264508) (lf 10000416900)) (node (lf 9076653869361651925142) (lf 102259682132012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16644776150) (lf 882810541465698342) (lf 16644776150) (lf 16644776150)) (node (lf 139105067180253) (lf 9002857861673805905932) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914654638221) (lf 864770297587662864) (lf 1098997064119681112) (lf 103914654638221)) (node (lf 95509714830349899919687724) (lf 131948912148532) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1876069) (lf 1098986074036666436) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 7969822183543728963604) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 891802893152731172) (lf 13221601413)) (node (lf 1515685) (lf 136347495333912) (lf 1515685) (lf 1515685)) (node (lf 1663051) (lf 9150548944137946316878) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 8707628889501600137224) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 864780748316999696) (lf 7305793456577180106802) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 7084387479601361141788) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089990970752647314) (lf 909832137485139980) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66527500640313) (lf 7453151215494289850380) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18143619751945) (lf 864791194952532022) (lf 7969885260326791331908) (lf 18143619751945)) (node (lf 11511308769138242387992) (lf 136347495530540) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1810525) (lf 1062954526829281322) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 9002920912068589207564) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 221207) (lf 1134986279256490000) (lf 221207) (lf 221207)) (node (lf 516143) (lf 7600923349557583544374) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 115455701016658) (lf 15369543845) (lf 15369543845)) (node (lf 3375389) (lf 882786897804951572) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3490139) (lf 9003074047650059616292) (lf 13355901063)) (node (lf 1053944579064422562) (lf 1080969471201902616) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132458688581) (lf 9150666042126304673878) (lf 51132458688581) (lf 51132458688581)) (node (lf 7718199347) (lf 828737105206640648) (lf 7718199347) (lf 7718199347))) (node (node (lf 88520417976457) (lf 85766403620892) (lf 7305793459875714990136) (lf 88520417976457)) (node (lf 64325524299827) (lf 8043708243428550230044) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327403610133) (lf 846758100181942292) (lf 64327403610133) (lf 64327403610133)) (node (lf 9445854497302812229816) (lf 738667311682322444) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3959644171) (lf 5637767203) (lf 8707836088069808390212) (lf 3959644171)) (node (lf 103916399583387) (lf 864786790262145070) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 882806688410271800) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 6567779561946705330196) (lf 2105535) (lf 2105535))) (node (node (lf 1564815) (lf 1134986279256686608) (lf 1564815) (lf 1564815)) (node (lf 9445602264933595545760) (lf 9298023806540972556346) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282196226605860044900) (lf 5460866824533992112136) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162407) (lf 9002983966861419020308) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3326259) (lf 7231925407792333471780) (lf 1335429)) (node (lf 1368227) (lf 85765396856856) (lf 1368227) (lf 1368227)) (node (lf 118211393151111) (lf 8043744292016778559552) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129722466349) (lf 7231790284410349322248) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476787339) (lf 3252619) (lf 7969840210036866383914) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 1117010363385823256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405532684431) (lf 860288693024784392) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104933028083) (lf 7969885227341442498568) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 105557613084716) (lf 9003002001051137835064) (lf 1220629)) (node (lf 65424633159703) (lf 117653515960364) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 891817740586237988) (lf 1777753) (lf 1777753)) (node (lf 68727329366109) (lf 7453313345080875483148) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280084) (lf 1080943082922508304) (lf 1098989367538286666) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 1135009369000722484) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 909834889686761540) (lf 1990885) (lf 1990885)) (node (lf 2105593) (lf 6789203541226405904404) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 846766896878944292) (lf 1409392645)) (node (lf 10847144912193109418018) (lf 136347495268376) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7047012361) (lf 1135024762163740748) (lf 7047012361) (lf 7047012361)) (node (lf 1957999) (lf 7748371176069194350600) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720907) (lf 3383707) (lf 1098971775352242218) (lf 86321394720907)) (node (lf 1974465) (lf 819740897712701468) (lf 1974465) (lf 1974465)) (node (lf 1728595) (lf 860268902083624972) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 9002983960264349253640) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910035) (lf 95668451049518) (lf 7969939299124273365052) (lf 1677910035)) (node (lf 35737953558581) (lf 927847081589604396) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357961242) (lf 860285396771553322) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719069) (lf 7969876222341210996748) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121508719730837) (lf 1080943082922672144) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021021) (lf 1117005965339246644) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258149) (lf 108858631249990) (lf 7047258149) (lf 7047258149)) (node (lf 3293453) (lf 9002839851673342902292) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7231862348606289805445) (lf 3244363) (lf 8707773020082839044132) (lf 7231862348606289805445)) (node (lf 101166211170440) (lf 927841584031383576) (lf 101166211170440) (lf 101166211170440)) (node (lf 99740291233316286277107722) (lf 9150666037728258162766) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974385) (lf 7231925392399170682888) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 1080953530431176720) (lf 891810589734125618) (lf 13892706443)) (node (lf 133603213598867) (lf 864776895462899740) (lf 133603213598867) (lf 133603213598867)) (node (lf 48933972369429) (lf 990896930777956364) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643491687329514818043960) (lf 666609717644263436) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 48932092846089) (lf 102265520750650) (lf 9002902928456405270596) (lf 48932092846089)) (node (lf 16711688377) (lf 117653516222508) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605901) (lf 882810542271004722) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056887) (lf 9002956940865608237068) (lf 1056887) (lf 1056887))) (node (node (lf 778263) (lf 9150404794865009737744) (lf 778263) (lf 778263)) (node (lf 1564847) (lf 9150449851752004452406) (lf 1564847) (lf 1564847)) (node (lf 7449927719) (lf 118754235899992) (lf 7449927719) (lf 7449927719)) (node (lf 3522845) (lf 891794097059708948) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1677860873) (lf 3260771) (lf 846767996390572070) (lf 1677860873)) (node (lf 33538124898341) (lf 5637767192) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132458688525) (lf 9298276037806919712880) (lf 51132458688525) (lf 51132458688525)) (node (lf 16443662515) (lf 7305757404690416893960) (lf 16443662515) (lf 16443662515))) (node (node (lf 720655664502898824) (lf 837759151358033948) (lf 8117450199120411656248) (lf 720655664502898824)) (node (lf 33538930286629) (lf 1116978477548601372) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135043605) (lf 909808494965243924) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 6567806579146423091212) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 1080983764853276707) (lf 9003002007648207601732) (lf 12550643867)) (node (lf 138001260109979) (lf 95663149383726) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832836769) (lf 990896933730746424) (lf 14832836769) (lf 14832836769)) (node (lf 2023663) (lf 7305649324896429572116) (lf 2023663) (lf 2023663))) (node (node (lf 4362346525) (lf 9150512881256066826256) (lf 4362346525) (lf 4362346525)) (node (lf 680003) (lf 1116994970223018042) (lf 680003) (lf 680003)) (node (lf 7449960491) (lf 6936606350433440595976) (lf 7449960491) (lf 7449960491)) (node (lf 3244331) (lf 1098959680724336660) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 8707664933691781955620) (lf 1335431)) (node (lf 10773132750418740527108) (lf 85767544340504) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035941177349128326) (lf 113255335444556) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110016382146554406048989228) (lf 7969660047360073564168) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624500363) (lf 3506553) (lf 7305793452179133595690) (lf 13624500363)) (node (lf 16040452267) (lf 1135039055815114776) (lf 16040452267) (lf 16040452267)) (node (lf 130855776862350) (lf 891817738707189768) (lf 130855776862350) (lf 130855776862350)) (node (lf 138555110105330) (lf 9002902895471056437256) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 46732801187861) (lf 119857706909740) (lf 7305793462074738245692) (lf 46732801187861)) (node (lf 135802102669491) (lf 138546787024940) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901719) (lf 990896932388569124) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658419772) (lf 8707691942095406694412) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86322065875085) (lf 7084252365015470014480) (lf 990907373722501202) (lf 86322065875085)) (node (lf 35738221912093) (lf 963875879145439284) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990887) (lf 972885284470063172) (lf 1990887) (lf 1990887)) (node (lf 2105537) (lf 7969795161945964691476) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 7453367401470543560740) (lf 4630683653)) (node (lf 11745419399) (lf 100059182432280) (lf 11745419399) (lf 11745419399)) (node (lf 7047159877) (lf 1135039055815114828) (lf 7047159877) (lf 7047159877)) (node (lf 7449927727) (lf 8707601867903835865096) (lf 7449927727) (lf 7449927727))) (node (node (lf 79174300680324) (lf 10939293740) (lf 828760194950823986) (lf 79174300680324)) (node (lf 1466419) (lf 85767544537116) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 860285394758287372) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781975) (lf 1062924286098735112) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 1116988376039227438) (lf 972880880585080892) (lf 5838921751)) (node (lf 66524816023607) (lf 1080969471201902636) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439131) (lf 882810541734133802) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224522429) (lf 9002893890470824935436) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8117414157133615939732) (lf 783705505637187600) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1135012671898730652) (lf 138546787287092) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564549) (lf 111063493050442) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 846758100785922068) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617434119) (lf 3277139) (lf 9002956954059747770404) (lf 2617434119)) (node (lf 58827831894059) (lf 1116992771199516696) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053962173398212802) (lf 1117010363385823316) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194349) (lf 9002812823478508863496) (lf 16175194349) (lf 16175194349))) (node (node (lf 7600842263877932630150) (lf 95668450738200) (lf 1098976173398753330) (lf 7600842263877932630150)) (node (lf 1089973376418857106) (lf 927827290380402716) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135158341) (lf 1062954524816015372) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554745) (lf 6567779557548658819084) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84628054252196339615170568) (lf 1080966176089964602) (lf 9002920942854914785348) (lf 84628054252196339615170568)) (node (lf 32439015923739) (lf 138546787287084) (lf 32439015923739) (lf 32439015923739)) (node (lf 51132995575837) (lf 972882534818578482) (lf 51132995575837) (lf 51132995575837)) (node (lf 1007727) (lf 9002983962463372509196) (lf 1007727) (lf 1007727))) (node (node (lf 1319063) (lf 8855301925681393827856) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 9150512902146787754038) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 120953259155548) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 7969939277134040809492) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79174032212100) (lf 3178861) (lf 1098969576328986662) (lf 79174032212100)) (node (lf 59927477723179) (lf 136347495530520) (lf 59927477723179) (lf 59927477723179)) (node (lf 5167947789) (lf 105015709261880) (lf 5167947789) (lf 5167947789)) (node (lf 16846315699) (lf 846751503716155400) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422740499) (lf 85767007789084) (lf 8117459206319666413624) (lf 3422740499)) (node (lf 64325255864357) (lf 8855419025868775440412) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215052822) (lf 990873288258060308) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599027) (lf 7305676342096147333132) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 1117024659922944112) (lf 8117513257211776352326) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 9298276001523035996206) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752254075040) (lf 882808887433527356) (lf 140752254075040) (lf 140752254075040)) (node (lf 2105473) (lf 8707601874500905631764) (lf 2105473) (lf 2105473))) (node (node (lf 10805813393) (lf 1116971880478834704) (lf 10805813393) (lf 10805813393)) (node (lf 1728707) (lf 927847081589702720) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 7748263089678137262088) (lf 16846266603) (lf 16846266603)) (node (lf 3391789) (lf 6789167521225479897124) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155655) (lf 3440943) (lf 7969759141945038684196) (lf 155655)) (node (lf 1581217) (lf 8855419019271705673744) (lf 1581217) (lf 1581217)) (node (lf 13222035588) (lf 927847081992372288) (lf 13222035588) (lf 13222035588)) (node (lf 16846250187) (lf 9002641686692668473352) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033287691) (lf 3441009) (lf 6936804527508742930474) (lf 5033287691)) (node (lf 59927477723149) (lf 1117005965339246616) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132458639373) (lf 12818645087) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727597867093) (lf 7748515291257270468616) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 10939170860) (lf 7969939296925250109496) (lf 12013707411)) (node (lf 64324987297813) (lf 864786790262095916) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 860278799299035172) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315707) (lf 6789203536828359393292) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944730714125) (lf 79168327057424) (lf 1062958370959196230) (lf 15944730714125)) (node (lf 35738222026781) (lf 963870381587218484) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 990895278490615868) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 6567806583544469602324) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597587) (lf 3211577) (lf 7969822192339821985828) (lf 1597587)) (node (lf 15369281669) (lf 3490021400) (lf 15369281669) (lf 15369281669)) (node (lf 7047012421) (lf 117653516222540) (lf 7047012421) (lf 7047012421)) (node (lf 139104396091621) (lf 6272631650169745866760) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 42334217707533) (lf 3391869) (lf 8707755008982864412714) (lf 42334217707533)) (node (lf 131403384971407) (lf 864776894657429532) (lf 131403384971407) (lf 131403384971407)) (node (lf 925775) (lf 972852292678778888) (lf 925775) (lf 925775)) (node (lf 8121147507) (lf 8117513223126915891208) (lf 8121147507) (lf 8121147507))) (node (node (lf 85771907383428) (lf 95668450787374) (lf 882808888037507132) (lf 85771907383428)) (node (lf 135801968320663) (lf 1080963973643681836) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865689) (lf 860285396503117862) (lf 66526426865689) (lf 66526426865689)) (node (lf 139105067245805) (lf 8117414146134136815628) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 88521223348365) (lf 9297861653864642740240) (lf 8707854113463434182744) (lf 88521223348365)) (node (lf 68723570810909) (lf 113254932774964) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990851) (lf 107759119622212) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 7231952420594004721684) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 8707745998485074772004) (lf 13221568645)) (node (lf 1368229) (lf 5637570584) (lf 1368229) (lf 1368229)) (node (lf 860169) (lf 1117005965339295822) (lf 860169) (lf 860169)) (node (lf 16175194287) (lf 7305676339897124077576) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154255887) (lf 89619861766160) (lf 846774593460338738) (lf 3154255887)) (node (lf 63225878470707) (lf 819740899189112860) (lf 63225878470707) (lf 63225878470707)) (node (lf 1089990970954113218) (lf 882782499154460684) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077785) (lf 6789068428839538032652) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429905047) (lf 138549404860468) (lf 1062952873401057340) (lf 14429905047)) (node (lf 66524816023577) (lf 117653516156972) (lf 66524816023577) (lf 66524816023577)) (node (lf 1126020867820241050) (lf 990896932791222314) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 9445872513900345131228) (lf 8117477196528920117260) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270359) (lf 79170474770448) (lf 270359) (lf 270359)) (node (lf 532543) (lf 837769591886659638) (lf 532543) (lf 532543)) (node (lf 15906676901) (lf 972892981051457618) (lf 15906676901) (lf 15906676901)) (node (lf 3424537) (lf 7748515297854340235284) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 8707854084876131860516) (lf 11208351879)) (node (lf 129205167055019) (lf 927847081589604376) (lf 129205167055019) (lf 129205167055019)) (node (lf 6241755211) (lf 8855419057754612645974) (lf 6241755211) (lf 6241755211)) (node (lf 7852679219) (lf 7748461248061741924360) (lf 7852679219) (lf 7852679219))) (node (node (lf 79724190736521) (lf 136350381572120) (lf 846777891995222072) (lf 79724190736521)) (node (lf 64325255864371) (lf 1134992876326453276) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133264076821) (lf 860285395295158292) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303956054201) (lf 7453223273088327909388) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3959660571) (lf 1080969474624847936) (lf 9002956971651933814852) (lf 3959660571)) (node (lf 103916399648939) (lf 1135039055815114796) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766813) (lf 1098983324385181746) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 1098955282677825548) (lf 2105595) (lf 2105595))) (node (node (lf 1564827) (lf 981863889644388368) (lf 1564827) (lf 1564827)) (node (lf 17248559293) (lf 9298276005921082507318) (lf 17248559293) (lf 17248559293)) (node (lf 8121032807) (lf 134153237332072) (lf 8121032807) (lf 8121032807)) (node (lf 3260709) (lf 8117540251321749930004) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3195187) (lf 9002776810074652622884) (lf 1106053)) (node (lf 352291) (lf 9298275985030361579536) (lf 352291) (lf 352291)) (node (lf 5839052807) (lf 1080969471202066496) (lf 5839052807) (lf 5839052807)) (node (lf 1941613) (lf 6567707497755597504520) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 3277173) (lf 828755796904312874) (lf 10403029131)) (node (lf 1433647) (lf 136347495596056) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 860278797419986952) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434676557187077582389300) (lf 8707745983091911983112) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013756563) (lf 102265520603180) (lf 9002983986652628320312) (lf 12013756563)) (node (lf 31339772796967) (lf 105557411659820) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108004270019068054) (lf 860290893927120932) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2072701) (lf 6936804511016068513804) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569877) (lf 79170474541072) (lf 8707836091368343273546) (lf 51131384569877)) (node (lf 68723570860085) (lf 1135007169977434164) (lf 68723570860085) (lf 68723570860085)) (node (lf 106994141370981130044981282) (lf 1098983325056270396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105597) (lf 765693307493105684) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1409359877) (lf 3440955) (lf 9002839860469435924516) (lf 1409359877)) (node (lf 56628540203047) (lf 113254932512792) (lf 56628540203047) (lf 56628540203047)) (node (lf 581641) (lf 138546787287116) (lf 581641) (lf 581641)) (node (lf 138554573168874) (lf 7231862342004387381256) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 81000834017453136398098442) (lf 3506557) (lf 9002983978956046925866) (lf 81000834017453136398098442)) (node (lf 1974447) (lf 1134992876326191132) (lf 1974447) (lf 1974447)) (node (lf 630801) (lf 1062924286098661384) (lf 630801) (lf 630801)) (node (lf 7986667575) (lf 8117540244724680163336) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771907383428) (lf 864786796906020910) (lf 8117477222917199183932) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 102260219002924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 105014501376038) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 7305793435686459179020) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506840682637) (lf 79169937834000) (lf 9003074076237361938520) (lf 121506840682637)) (node (lf 95509714816837451367415836) (lf 136347495530548) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7315726437) (lf 1098986069003329604) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 8117396136133673811988) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 8707755005684329529380) (lf 11074183301)) (node (lf 1351817) (lf 837769590141796376) (lf 1351817) (lf 1351817)) (node (lf 99740291233317385855918146) (lf 9298122896727891165262) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911023) (lf 9002776794681489833992) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 89619861962768) (lf 7969876243231931924530) (lf 11745239183)) (node (lf 92487031319405306755432466) (lf 837755297698627612) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133264076883) (lf 909804096918732812) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445950943320) (lf 7748299120674179547148) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 31337759285257) (lf 1080963977066709046) (lf 8117459212916736180292) (lf 31337759285257)) (node (lf 12953526455) (lf 138546787221548) (lf 12953526455) (lf 12953526455)) (node (lf 51133398294605) (lf 1098983323848310826) (lf 51133398294605) (lf 51133398294605)) (node (lf 9335178535360133824700) (lf 7969939272735994298380) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 221199) (lf 7084369458605781860368) (lf 221199) (lf 221199)) (node (lf 1581247) (lf 864791189650931766) (lf 1581247) (lf 1581247)) (node (lf 1099008066820014244) (lf 1062964973599031378) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391773) (lf 8707745989688981749780) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 6936741474914936373286) (lf 13356032135)) (node (lf 1053937981793255562) (lf 1116998268757737496) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928551710789) (lf 9298239994716249522262) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577896691) (lf 8707691939896383438856) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940489) (lf 783715955829489692) (lf 7453367412465659838520) (lf 9731940489)) (node (lf 29140480991253) (lf 8855364982673246896156) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327672045637) (lf 882810540257738772) (lf 64327672045637) (lf 64327672045637)) (node (lf 1121531563521802424) (lf 8707601870102859120652) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6107389979) (lf 10939433036) (lf 9002983993249698086980) (lf 6107389979)) (node (lf 138001394393259) (lf 95663149187118) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 909832140437930040) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 6789140490831622602772) (lf 2056439) (lf 2056439))) (node (node (lf 855771900466610318) (lf 927820693713305616) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 565315) (lf 102260219150394) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 6051162634893771505672) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 990873288862040084) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 7305712384087305895972) (lf 1597573)) (node (lf 1400995) (lf 819740897712504856) (lf 1400995) (lf 1400995)) (node (lf 127007486173319) (lf 9150666030031676768320) (lf 127007486173319) (lf 127007486173319)) (node (lf 68726792233005) (lf 7305577260705321746440) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624270987) (lf 3375481) (lf 846770195413827626) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 1080983764853276696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130855776895174) (lf 860290892048072712) (lf 130855776895174) (lf 130855776895174)) (node (lf 139104933028069) (lf 8117459179931387346952) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 29139004497941) (lf 10939367468) (lf 1062950674377801784) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 119852807651372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 909832139095752740) (lf 5973401685) (lf 5973401685)) (node (lf 68727329366077) (lf 7969822179145682452492) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280076) (lf 1116971880478343184) (lf 9003074068540780544074) (lf 85837127663781805736280076)) (node (lf 35738221977645) (lf 105558217064500) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876163) (lf 909834883244310596) (lf 1876163) (lf 1876163)) (node (lf 17249018049) (lf 6936777493816350752788) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483134469) (lf 3277117) (lf 8707709969688055742500) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 138546786959384) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 729157) (lf 1080983764853276748) (lf 729157) (lf 729157)) (node (lf 7584211023) (lf 7969732104954111623176) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720901) (lf 3473791) (lf 6936804531906789441586) (lf 86321394720901)) (node (lf 1974417) (lf 837755296490618908) (lf 1974417) (lf 1974417)) (node (lf 50033618231379) (lf 860277698176778252) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130743) (lf 990866691792273416) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910023) (lf 963865988708352046) (lf 945859282820808764) (lf 1677910023)) (node (lf 31339772813337) (lf 105558753935404) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357895706) (lf 860288695306485802) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719037) (lf 8117450174931155845132) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719730829) (lf 1116971880478507024) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472861) (lf 119852807913524) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852630117) (lf 945866978798223434) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 7231970434992514236436) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3293515) (lf 7969939285930133831716) (lf 1105927)) (node (lf 1400875) (lf 100061195714584) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 9298239990318203011150) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856946281) (lf 7305712368694143107080) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 1134996725959720976) (lf 9002902918560800620594) (lf 11745222791)) (node (lf 837769598262853778) (lf 864776895999770652) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995625029) (lf 990868890211549196) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445145505848) (lf 8707529812508821061644) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84626873552489231146975240) (lf 102265520816186) (lf 8117477227315245695044) (lf 84626873552489231146975240)) (node (lf 136352328261814) (lf 119852807913516) (lf 136352328261814) (lf 136352328261814)) (node (lf 51133398229021) (lf 882803389875388466) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056879) (lf 8117540246923703418892) (lf 1056879) (lf 1056879))) (node (node (lf 516111) (lf 837748701165731856) (lf 516111) (lf 516111)) (node (lf 1581121) (lf 9298023804341949300790) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 1062968272133914712) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 9002902902068126203924) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9739988966106397196292) (lf 3309923) (lf 7305793449980110340134) (lf 9739988966106397196292)) (node (lf 24741897609229) (lf 117653516156952) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710733) (lf 105012488036360) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880275) (lf 7453331357280361742344) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 864780749122306076) (lf 882806689014251576) (lf 1204243)) (node (lf 33538930286613) (lf 1134992876326518812) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 945860935041040404) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 6789167508031340363788) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 1080983768276009050) (lf 1062957271447568452) (lf 14698127515)) (node (lf 7010609527555859234970) (lf 981880382318870574) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 17248755873) (lf 105015709335608) (lf 17248755873) (lf 17248755873)) (node (lf 2023615) (lf 7748371182666264117268) (lf 2023615) (lf 2023615))) (node (node (lf 2214797329) (lf 963849490866536464) (lf 2214797329) (lf 2214797329)) (node (lf 1614019) (lf 1135009369000935482) (lf 1614019) (lf 1614019)) (node (lf 8255266859) (lf 7231754255613330292744) (lf 8255266859) (lf 8255266859)) (node (lf 3309867) (lf 9003074038853966594068) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 9002812838871671652388) (lf 1597575)) (node (lf 10773348927599370608674) (lf 1080949679992307736) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1035945575395639430) (lf 963883575726948428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110016824881924623630434348) (lf 8117233999950018412552) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1155085) (lf 3539321) (lf 882798992432857130) (lf 1155085)) (node (lf 11745419407) (lf 1135043453861691416) (lf 11745419407) (lf 11745419407)) (node (lf 1071970524325265550) (lf 891787499385962504) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 136355885498596) (lf 7748542312855034740744) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 83417800140907063963435012) (lf 131952334995500) (lf 7453367414664683094076) (lf 83417800140907063963435012)) (node (lf 135802102669463) (lf 837769590141796396) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401625) (lf 105014367158308) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 9002839847275296391180) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186389) (lf 702640711807500304) (lf 9003002015344788996178) (lf 103914386186389)) (node (lf 68723839311917) (lf 981890277923356724) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892515) (lf 972885278027612228) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 801722104512135188) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 7748515306650433257508) (lf 4630814725)) (node (lf 15503581351) (lf 102258474123288) (lf 15503581351) (lf 15503581351)) (node (lf 5973254153) (lf 1135043453861691468) (lf 5973254153) (lf 5973254153)) (node (lf 7449731119) (lf 9002749773083725561864) (lf 7449731119) (lf 7449731119))) (node (node (lf 85771571798154) (lf 138549404860483) (lf 8707691962986127622194) (lf 85771571798154)) (node (lf 32439284441139) (lf 1080949679992504348) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438002440724053245970) (lf 860288693293219852) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 1098953083654569992) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 1135002774548742190) (lf 8707836083671761879100) (lf 12282159251)) (node (lf 66524279136281) (lf 1116998268757737516) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139083) (lf 882798991828877354) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664527069) (lf 7748524300655548481548) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414157133615939724) (lf 819734300642934800) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1135012671898730652) (lf 1117012562409111604) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564517) (lf 111057654505546) (lf 7852564517) (lf 7852564517)) (node (lf 3293461) (lf 8707709960891962720276) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4765048839) (lf 3293523) (lf 972867686445547556) (lf 4765048839)) (node (lf 90067113590792198824411146) (lf 1135007169977434136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981897982089117834) (lf 1080983764853276756) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17248952557) (lf 6936804508817045258248) (lf 17248952557) (lf 17248952557))) (node (node (lf 1187857) (lf 10939170840) (lf 9003074055346641010738) (lf 1187857)) (node (lf 8929061901273685835922) (lf 85767544733724) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 46734814781461) (lf 1098983321835044876) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775325369) (lf 6789140486433576091660) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84628054252200188107210760) (lf 1116994973108994106) (lf 7969939303522319876164) (lf 84628054252200188107210760)) (node (lf 67623924949035) (lf 1080981565829988396) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718556701) (lf 990896933328093234) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007711) (lf 990868890815528972) (lf 1007711) (lf 1007711))) (node (node (lf 1319055) (lf 9150449830861283524624) (lf 1319055) (lf 1319055)) (node (lf 11806492703664705601568) (lf 1080963973643927606) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 1062970465587028060) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 8117513229723985657876) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1138699) (lf 3244397) (lf 6789203553321033809962) (lf 1138699)) (node (lf 59926403964941) (lf 138546787221528) (lf 59926403964941) (lf 59926403964941)) (node (lf 7315628109) (lf 105015977697340) (lf 7315628109) (lf 7315628109)) (node (lf 16309182643) (lf 8707709954294892953608) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422773267) (lf 1080953531236483100) (lf 891813888269008952) (lf 3422773267)) (node (lf 64325255864341) (lf 9298275991627431346204) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748167) (lf 105013293416468) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599019) (lf 7969759128750899150860) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 1135039058432458864) (lf 945864780378947654) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 837769590141796404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17181671584) (lf 909832140706365500) (lf 17181671584) (lf 17181671584)) (node (lf 8658067577) (lf 9002749779680795328532) (lf 8658067577) (lf 8658067577))) (node (node (lf 12953329821) (lf 1134986279256752144) (lf 12953329821) (lf 12953329821)) (node (lf 1613893) (lf 105558754033728) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 7969624018563054534664) (lf 15906726091) (lf 15906726091)) (node (lf 3457325) (lf 6936741473815424745508) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 548871) (lf 3457327) (lf 8117333094534983532580) (lf 548871)) (node (lf 1335331) (lf 9150566924451595370512) (lf 1335331) (lf 1335331)) (node (lf 125357547602052) (lf 8043708263219759530048) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250155) (lf 6051198663690790535176) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885902347) (lf 3457393) (lf 7231952432688632627242) (lf 2885902347)) (node (lf 11068532865973856059428) (lf 117653516222488) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928551661581) (lf 129755190755423) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867061) (lf 7969876220142187741192) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161191059) (lf 4496719916) (lf 8117513249515194957880) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 1080959575597105196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 860280998322323492) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846250203) (lf 6936777489418304241676) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537319477261) (lf 819734300642705424) (lf 1098987168515031110) (lf 33537319477261)) (node (lf 68723839311931) (lf 981884780365135924) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 103361072848956) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 6789167512429386874900) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 8117396144929766834212) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 100059182366744) (lf 125355399856260) (lf 125355399856260)) (node (lf 4765294601) (lf 119852807913548) (lf 4765294601) (lf 4765294601)) (node (lf 1135039063399416036) (lf 6567779555349635563528) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 42334217805837) (lf 3416479) (lf 8707773023381373927466) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 85767007600668) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 647185) (lf 990896930509520904) (lf 647185) (lf 647185)) (node (lf 8121147495) (lf 945830695518486536) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771907383428) (lf 95662008336430) (lf 8707746011679214305340) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 1116992771199516716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901657) (lf 860288695038050342) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245789) (lf 846753702739410956) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 103914654638229) (lf 79168327221264) (lf 9003002018643323879512) (lf 103914654638229)) (node (lf 68723570745373) (lf 5637767220) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990819) (lf 1062957277017636932) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 7453313349478921994260) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 9002893903664964468772) (lf 10000375941)) (node (lf 1515687) (lf 117653515960344) (lf 1515687) (lf 1515687)) (node (lf 7047159817) (lf 1135020364117213262) (lf 7047159817) (lf 7047159817)) (node (lf 16040943823) (lf 7969759126551875895304) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 819744752043212816) (lf 8707709977384637136946) (lf 5301985295)) (node (lf 92484965266054652776169490) (lf 819740899725983772) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 981902380672499858) (lf 891817738975625228) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306077753) (lf 6936642381429482881036) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 963870385950048390) (lf 138546787147828) (lf 1098981670956892220) (lf 963870385950048390)) (node (lf 11511056563710617616408) (lf 119852807847980) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1126020867820175514) (lf 105014769811498) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445872513900345131196) (lf 909804097522712588) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270351) (lf 1080943082922737680) (lf 270351) (lf 270351)) (node (lf 516155) (lf 9297996782744185028662) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 990907373118521426) (lf 16443547845) (lf 16443547845)) (node (lf 3473689) (lf 7969876226739257507860) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 1062939679261524004) (lf 13355835527)) (node (lf 129204361715851) (lf 105558753935384) (lf 129204361715851) (lf 129204361715851)) (node (lf 7315497035) (lf 9150566962934502342742) (lf 7315497035) (lf 7315497035)) (node (lf 7986896947) (lf 7969822176946659196936) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956877) (lf 138549404860440) (lf 8707709980683172020280) (lf 9731956877)) (node (lf 33538661834789) (lf 927827290783072284) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327403610181) (lf 860288693830090772) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153058410315284696) (lf 7748371178268217606156) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 6107144219) (lf 1135012670153392192) (lf 8117540277710028996676) (lf 6107144219)) (node (lf 103916399648923) (lf 1135043453861691436) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353181) (lf 860290895269298232) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 9003074034455920082956) (lf 2105591) (lf 2105591))) (node (node (lf 1237135) (lf 1080943082922934288) (lf 1237135) (lf 1237135)) (node (lf 12953526433) (lf 864793388137316410) (lf 12953526433) (lf 12953526433)) (node (lf 8121032805) (lf 134148204068959) (lf 8121032805) (lf 8121032805)) (node (lf 3309861) (lf 972858890352525332) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3227955) (lf 6789203550022498926628) (lf 1138821)) (node (lf 417827) (lf 85764859985944) (lf 417827) (lf 417827)) (node (lf 47834057990151) (lf 1116998268757901376) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930637) (lf 6789068426640514777096) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476770955) (lf 3309941) (lf 8707691958588081111082) (lf 11476770955)) (node (lf 25841409253391) (lf 981902372551442456) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813078204559) (lf 860280996443275272) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434528969722038816768052) (lf 9002893888271801679880) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161240211) (lf 102259078152236) (lf 990893080071340088) (lf 14161240211)) (node (lf 30239992635415) (lf 5100699692) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108004270018969750) (lf 882810541331480612) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 70926889558125) (lf 7231952416195958210572) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51131384569869) (lf 963849490866044944) (lf 8707854105766852788298) (lf 51131384569869)) (node (lf 33539064438813) (lf 864793387331960884) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892581) (lf 891820491177246788) (lf 1892581) (lf 1892581)) (node (lf 17249050817) (lf 8707628896098669903892) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483101701) (lf 3473723) (lf 7231970443788607258660) (lf 2483101701)) (node (lf 56628003266567) (lf 5637505048) (lf 56628003266567) (lf 56628003266567)) (node (lf 7047159879) (lf 981902372551442508) (lf 7047159879) (lf 7047159879)) (node (lf 138554371817700) (lf 7305649318299359805448) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 81000834017453136196747268) (lf 3539325) (lf 8707854088174666743850) (lf 81000834017453136196747268)) (node (lf 16174817455) (lf 783712100559470620) (lf 16174817455) (lf 16174817455)) (node (lf 7583932433) (lf 1098983321566609416) (lf 7583932433) (lf 7583932433)) (node (lf 16712130803) (lf 972852293282758664) (lf 16712130803) (lf 16712130803))) (node (node (lf 10470203524) (lf 95668450983982) (lf 909830485801779260) (lf 10470203524)) (node (lf 9076653868811560468630) (lf 1135009369000722476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 1062954526560845862) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067049149) (lf 7453367388276404027404) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103914386137229) (lf 927820693310373904) (lf 1098999263142936668) (lf 103914386137229)) (node (lf 106115557187741) (lf 138546787221556) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852597349) (lf 945864779774967878) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 828743702276407316) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 9002902910864219226148) (lf 13221666949)) (node (lf 12416491657) (lf 864791188308672536) (lf 12416491657) (lf 12416491657)) (node (lf 99739700883462732043010058) (lf 9150566958536455831630) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040714415) (lf 6789203534629336137736) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 89619862028304) (lf 882803390479368242) (lf 13892722831)) (node (lf 102816619585683) (lf 837755298235498524) (lf 102816619585683) (lf 102816619585683)) (node (lf 48933972369477) (lf 945860934504169484) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445950943288) (lf 7969660049559096819724) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 48929945329673) (lf 1135007172595253302) (lf 891820485338775620) (lf 48929945329673)) (node (lf 136902151184567) (lf 1080977167783411756) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605909) (lf 860290894866645042) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872510601273245884) (lf 8117513225325939146764) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 778267) (lf 819734302656217104) (lf 778267) (lf 778267)) (node (lf 1564859) (lf 8043645207327418089526) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 990910678095855704) (lf 7047274567) (lf 7047274567)) (node (lf 3440925) (lf 9002893894868871446548) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 3514795) (lf 6936777503711955402790) (lf 1122313)) (node (lf 1053944578863022218) (lf 1135012667535654936) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 42336231399437) (lf 9150666044325327929434) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846332147) (lf 9002839845076273135624) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805715085) (lf 89620667072540) (lf 7748515317645549535288) (lf 10805715085)) (node (lf 64324987412517) (lf 981870486714220572) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995510293) (lf 882786897200971796) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315055288) (lf 9002749775282748817420) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10537361555) (lf 131952334995532) (lf 990899677141106756) (lf 10537361555)) (node (lf 102816351084699) (lf 1135002771930906670) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 945857083193573432) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 6936714443421567451156) (lf 2056431) (lf 2056431))) (node (node (lf 2214830105) (lf 7896134284241535614992) (lf 2214830105) (lf 2214830105)) (node (lf 581699) (lf 1135009369000869946) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 6272523563778688778248) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 9003001981259928535060) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 7969795170742057713700) (lf 1138823)) (node (lf 1466531) (lf 864776894657298456) (lf 1466531) (lf 1466531)) (node (lf 1035945575865442498) (lf 9298239982621621616704) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 110016824881924623630630988) (lf 7453151213295266594824) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476885643) (lf 3424633) (lf 8707709972986590625834) (lf 11476885643)) (node (lf 11745452199) (lf 1117012562409111576) (lf 11745452199) (lf 11745452199)) (node (lf 113813011087502) (lf 882810539452432392) (lf 113813011087502) (lf 113813011087502)) (node (lf 1135043461982863588) (lf 891787499989942280) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 46731190542357) (lf 10939433004) (lf 1098979471933636664) (lf 46731190542357)) (node (lf 101717107957927) (lf 131948911951916) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882133) (lf 945860936114782244) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727329235005) (lf 8117396131735627300876) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663780156267462668) (lf 702640709660016656) (lf 8117540285406610391122) (lf 85837127663780156267462668)) (node (lf 35738221977629) (lf 927847081589604404) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876131) (lf 945863686705791044) (lf 1876131) (lf 1876131)) (node (lf 2105585) (lf 7231925398996240449556) (lf 2105585) (lf 2105585)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 9002857874867945439268) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 95661001654296) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 860229) (lf 1117012562409111628) (lf 860229) (lf 860229)) (node (lf 7584210991) (lf 8117306057544056471560) (lf 7584210991) (lf 7584210991))) (node (node (lf 702640716170477700) (lf 3506559) (lf 7231952437086679138354) (lf 702640716170477700)) (node (lf 16174817425) (lf 864776894657495068) (lf 16174817425) (lf 16174817425)) (node (lf 50033618214931) (lf 860278797688422412) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 8707854069482969071624) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691192343) (lf 981880387217866798) (lf 9002956967253887303740) (lf 3691192343)) (node (lf 66524279136309) (lf 963875879145439276) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439179) (lf 860290894329774122) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224653533) (lf 882782499758440460) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6936696433977169445004) (lf 1134986279256424464) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105565801365660) (lf 131948912214068) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315693637) (lf 972888583004946506) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 7305757411287486660628) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617319431) (lf 3162451) (lf 945846088681275428) (lf 2617319431)) (node (lf 32438747504683) (lf 981884780365135896) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314800843) (lf 981902372551442516) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194665) (lf 7969795155348894924808) (lf 7584194665) (lf 7584194665))) (node (node (lf 13892706439) (lf 10939105304) (lf 972875383026942002) (lf 13892706439)) (node (lf 1089973376620322978) (lf 9150449837458353291292) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045651) (lf 105012756545548) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955257345633878072) (lf 9002677717688710758412) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054144109948558278664) (lf 963872585778118714) (lf 909834883848290372) (lf 84628054144109948558278664)) (node (lf 1531963) (lf 131948912214060) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 909832140035276850) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 972854492306014220) (lf 1056863) (lf 1056863))) (node (node (lf 86441664369572614215221262) (lf 864770298393133072) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806208975238779568160) (lf 100061195894838) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6912794663) (lf 1098997069152944216) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 909808495569223700) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9731907719) (lf 3342691) (lf 7748515307749944885286) (lf 9731907719)) (node (lf 59926403964965) (lf 119852807847960) (lf 59926403964965) (lf 59926403964965)) (node (lf 6241755205) (lf 105012756471820) (lf 6241755205) (lf 6241755205)) (node (lf 16577880243) (lf 7969840191345168711688) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 85767007526940) (lf 8707746009480191049784) (lf 3422724115)) (node (lf 64325524332597) (lf 8043744272225569259548) (lf 64325524332597) (lf 64325524332597)) (node (lf 48934106587207) (lf 972882532805312532) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 6936741460621285212172) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 1080983764853276739) (lf 1098986069003403332) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 1080959575597416494) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17181671640) (lf 1062954527768805432) (lf 17181671640) (lf 17181671640)) (node (lf 1958079) (lf 7969732111551181389844) (lf 1958079) (lf 1958079))) (node (node (lf 4362346521) (lf 981863889644453904) (lf 4362346521) (lf 4362346521)) (node (lf 1630403) (lf 9150566947541339553850) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 7305541231908302716936) (lf 7181262891) (lf 7181262891)) (node (lf 3326251) (lf 747687705076613156) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 6936804524210208047140) (lf 1204363)) (node (lf 10773348923200854310916) (lf 1116978477548142616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466157489704943750) (lf 1080977167783411788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016824868412175078228012) (lf 666607518621007880) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 24740152582155) (lf 3187075) (lf 8707746001783609655338) (lf 24740152582155)) (node (lf 16040452263) (lf 783712100156801052) (lf 16040452263) (lf 16040452263)) (node (lf 647245) (lf 945860934235734024) (lf 647245) (lf 647245)) (node (lf 138554908754148) (lf 8707773004689676255240) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 83418980732527781374738436) (lf 136350381572140) (lf 7748515319844572790844) (lf 83418980732527781374738436)) (node (lf 100617327796375) (lf 864791188308672556) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882073) (lf 1062954526426628132) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672121417788) (lf 7231970430594467725324) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230805) (lf 702640712344371216) (lf 1062964968028962898) (lf 121506572230805)) (node (lf 68723839311901) (lf 1080969471201902644) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 990899682979577924) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 8707664924895688933396) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3473729) (lf 7969876235535350530084) (lf 9463472261)) (node (lf 12282290311) (lf 105557411659800) (lf 12282290311) (lf 12282290311)) (node (lf 7046995977) (lf 963883575726997582) (lf 7046995977) (lf 7046995977)) (node (lf 16175194347) (lf 6789167505832317108232) (lf 16175194347) (lf 16175194347))) (node (node (lf 85771370446980) (lf 734172510832263184) (lf 9002839868166017318962) (lf 85771370446980)) (node (lf 30240126951443) (lf 1116978477548339228) (lf 30240126951443) (lf 30240126951443)) (node (lf 102158438020455122562727954) (lf 860290892316508172) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 9003074032256896827400) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 102265520603188) (lf 9002983988851651575868) (lf 14429642899)) (node (lf 35737953542169) (lf 1135012667535654956) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733373595) (lf 909832139498405930) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527037) (lf 891789699013197836) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414155484147122316) (lf 864770297587728400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 138551150198940) (lf 1117024657037197364) (lf 138551150198940) (lf 138551150198940)) (node (lf 6778560549) (lf 1062960575552520266) (lf 6778560549) (lf 6778560549)) (node (lf 3326229) (lf 9002857866071852417044) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9597689991) (lf 3342675) (lf 8707836070477622345764) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 102259682131992) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053955576127045770) (lf 1117012562409111636) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140753663541484) (lf 7231952413996934955016) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1140973581) (lf 102265520603160) (lf 7231970454783723536440) (lf 1140973581)) (node (lf 33538930286643) (lf 963856087936237596) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135158293) (lf 860277698713649172) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283609) (lf 6936714439023520940044) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 84628054252200188107194376) (lf 1135009371618508858) (lf 8117513256112264724548) (lf 84628054252200188107194376)) (node (lf 94905178124558541550665770) (lf 1117010363385823276) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718491165) (lf 105015306682418) (lf 68725718491165) (lf 68725718491165)) (node (lf 974959) (lf 8707854071681992327180) (lf 974959) (lf 974959))) (node (node (lf 1564833) (lf 9298023783451228373008) (lf 1564833) (lf 1564833)) (node (lf 11806492703664705568800) (lf 1116992771199762486) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 1098999268176199772) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 945837292588253204) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006739467) (lf 3342701) (lf 6936777505910978658346) (lf 1006739467)) (node (lf 33538124849165) (lf 113255335444504) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241755149) (lf 107764958093380) (lf 6241755149) (lf 6241755149)) (node (lf 2007157) (lf 9002857859474782650376) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 1116982328255512604) (lf 8117477220718175928376) (lf 5570453523)) (node (lf 33538661720085) (lf 95661001654316) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415315) (lf 81370840555540) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599003) (lf 765688909446594572) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 1135043456478969976) (lf 8707809067571555745862) (lf 14698373275)) (node (lf 1548349) (lf 864791188308672564) (lf 1548349) (lf 1548349)) (node (lf 17181638816) (lf 945860937725395004) (lf 17181638816) (lf 17181638816)) (node (lf 8658067569) (lf 6936723450620822208532) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319069) (lf 8043744265628499492880) (lf 1319069) (lf 1319069)) (node (lf 5704884293) (lf 1080969471202000960) (lf 5704884293) (lf 5704884293)) (node (lf 15906726059) (lf 8117197971152999383048) (lf 15906726059) (lf 15906726059)) (node (lf 3506477) (lf 7231889378995314442276) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p30796 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x85c16d4271842a09c220fc3f7083d106e1fb841a882f0fdc20b441987ee106222fc3f908bd11861fc846089970fec26543eb879a0faa8e6c3f923994ac61fb92b0a51308549445239842e48e2906c3d124194b160278878a587045c5dc52c1836604a23e2c8990f891f5e3eb81d6a57f166c34c486590de219240fc899103d4af603281eca57705cc0db52b98532024c13652b78f7a223a95ac5df0dd110262e18408a567188c31285a882fb05f409752b180da178420f40d581aa034401352afa55e134427584e71f894abe95784df09b63f1a957cfdb09e6457283bc6ff0aca1d22264c3fb09913e0e9578f8309e641da957c4df09b63e02956c4df22bd4aae27984df22c14aa60be80c903d91f4e42287d2a54f05b437c84b50a654a963808376880f011420352a38c8218fc2d448979132225a73cce79254606340c78deaa54738740c48dfe9cf338446f9818b1cf13d2e23684871e954a867e7916d09a6459294fcfef22e613748ce529d8ece1db43a244c98cfa0444264529b808e18821bcc3cf06f11fde41b87f6a533041c26552978bbe176c3bc42cb841e0b2a94ac70106f13a8e7518ea509a63ab2751c4e509b23a8a949c78f07d54a461fd84c88f5b21b43d6528f818a0a521bdc3cf06f54a361e7870106f54a2e0b981bca513182404d826e844f08442e4822684bb0834040825c8c93193432485a8a50f08340408260a50b1e5c2bf5283a5064a1479a846d1ebd4a16941928508d63ce2942c47125073d247a284831e5d422623f847b08d245525c5ce3f1f0e053c8444a3b949e28ec9418b7f068a2e2a941c339067a2e8251dca4f149628ec19d8a3ea5031db43b286eea4ff1dfc38e447388e611bc8b8527d806e49e293dc20d01120982939c21124e549e62db8400909721b4425527781f200e418284df240249d68fe81208f7b21b43de52738092089a938c5c10e7e1a62937c7410d351efe41b87be9d733a9475c84db1d1149b624184851c0549ae93584f109b23aaa935cea509be3ae2934c5990b361c2a933c5910b261c2a932c11b0325498e0678498a4c30f343cd820507d5497e3cd857ca4bb18dc1e580c50525220e45288a71105496e3c083daa4b316e42f8820d0102489c12f925790b61f7a92ad2450f121de2928c79b24a1494e044825e9017227c4055251840a15fa927c0cf01e50c561e48314a49b0fdc03380d9083d492e0ba817108b9492609f802702de07b2400c8b31001491e0ef81eb01e51f3645387cca48b1bf437d85a88183180432840bd817a003c06052438122117a920c1670a6947ae06c91eaa47f0244230523d8df205b41b0523b879e1c243bc52398cfa044416c41c18cda16a4358869c837f06fc0ec81c090f7163443d861ea46f0bc427980f702451eae2d982208de31f8445087aa880b101488546ed8de21d9c3764405880a11147335235836202fa919c21f0b0648c643e87e2a45f1c4c244861ea45b00ac24080e1015548ae3a183bc90f721ec44f8870a4531c4c2788690880b165421b90f1008a1012913c209006a0a0c1115225807e03b405d522384120c041398222a44317c413e861aa43f0dac0f6487d912621f290ec1ab243703ac05b5219835606840f652178602485638a8690a42721ec30d47a790961e9c908c7e7043d483e90490f0a41b1afc0a2832aa417195c30d5209886e442a903c5bb007613cc20045a58b4a164c20452058cf61c2416d520389be03e409152018b7a0c1411151ff8d7e051428651fd8fca1eee44087ba90a3214444f87aea3f7062c24480b0a3f304e435491f782ba47d636a91f18f9221bc44d412f8dfe1512094c12f002204a2310c08f016d18761fc91f08b0718842c1861ca3e747b409251f18c12026c22f51ef811e0a5c13651ed820604040f651eb8c9e12628f4c64f0939401e13d90068e9f0fd4202474d8e9a1d943a751e380d6009a8e8c21723a11fbe8f187eea3bf227c428487987ea477a42dc89f0fdd1e8e3d1885a8f431e8443c48118f4620428f3c85311262162406c3f5080d1fb63f688a11019479630f885123c7227c43d51e191421fb28efc5c708112156082812c901f1e9c42a47f18fda22843f8414382863baa3f5c89f0fd51fce40788930fe5477610882268c63041c09641438b963cda09fc13f0286009a316c6310b2218b28edc141027a009a8ecc6ff02ea15120eac1d5039a1bdc1b1871f23af20a445988a287bb0f141ee4bd381260a641384a5b820a0b62350c07700f2009a34dc6a10b261a6a527ca5b17a60d0c19b8a4e97a7296c5e9833514d9296e1a08333067e296a8eac213054609a28e9c38917d14746082867305b1473e8e790f308de43fa8e7c473090a43b28e6c17102ea11828e5c487223906a60cf81a903d9472627684d52211471e18b8354a383470489091c3888244928e0c439086e39ea10fc209043d0b46109859b05a2090a8dfd1c1238646fa8e2cf071dbe0bbc79551c3a38640dc17090c8a383470417b82df05e640728e1c2e505f640428dfd1bf238347041758301201d470681682e7217d46fe80f90b505de43a28ded0e50cae439a8ddc06500d207b28dcc04b081146de023812ca36b133c2708fdca36746cc8da802b005e3b028dad1b31c0e00d46f551b3805a00cc01c8deca34b46cc7ac8485234946ce24384831ea9) (ReplayFast.packedGroup 6 0xaf41b04b19820a0b520eac25703a9272612b925d13920d8a55fc6ad06291f0e3e1819094971d943b4854703c612624e4c82b100521b63e287d48fa71f4c38e4867808e02da299c1670a65112e3d287f4856f112c15b93030acf07fc98642b78896219c4e49303056e159c43642b788960adc436d30117810ade43389c908962eb498182b717421e0458c86150a96158c5de86f525fe4c22433c4ad1759159e15b8ba1073a2c62225c567157e4bc45d0932d0896080c2be87970f1a2efc5e0839f175a157c307862d2285112e9788ba1157e4c6c55f92f117424cb452592fd177e2ee404e8561177a059c5d6854b03e64c7c0ca87510f96127c4338bb310da190c225926297734c6c5dc8bad0406159c24f83ff1766493c58c80a71e3e4cce022874ea5871f1441e82929497152c55f92f1174207cc5e0839f25be21043e88bad1496027496153318c121262997c5dd0839292e55f92f117420e7c2b38a4b02522ee408b8ec7014e2c62996c0bd25e22e8455f931b13922eb45dc8abf0146159c5258129022e3b1a961c1992586292a995c1750ac606f2994c5910b3e1a72975c26d04d218249755327856a18b2992c5c523b94c8e3b7865ea643164491f531f87ba0654924c7d1108105c605a924882df05bc0b88026a63b04dc0ae531b87362c6298cc5c70d394c5e057861f0f6a21fa98ac6b70ef119de33b87788c7b18f4130528b83fa4a2a989c04d23b9203e3d087e08fb7203c3ed53118dfe15843a552df873e4b7a987c1650dee0d8a986c7970af94bce2ff826a8acf4c0c15a930325e60dfc4e4879703fe15f42b3854b0ac62f045d68bbd09461bd45d986430cbe292c159860d03ea2e84985c78126130f74983c71f260b223441d5303a5fa2efa980c78d0acd4bfe0fb8a4aa5e72afc979878d25fa2efc15a8b19139202845d680bd09462ecc321865f0e86292c5dc81290ab6045c76852fd89562eb297dc04b0e9d4be611092f78fd2213297ad1db06594bce1e092f185620acc4e484b1177d4bbe3848548a5db1ab409d84fa85a71c140bb82d306f94bae0bf8546915f1f343eb47d38fa622ba974cefd050642aa973c2cf064d1916322865ea5cb170c20152e3a51e0f72970c13902b94b7e3c083dc8acf07fc2b3857ca5bb05d42a352db8bc2107296cc1e301e54b5e41b88aca5ab16e4969c283244e4b46918861ea59f080c2be41d58dee1c7c0ea88a310020982966c11703254a9e0f992a18f0e0f72947c7b7108149f604880bea4f31e74423428b814e184c14547c38f9a1f0a93bc7c91081496e0da857ca4b318f414a52538dea14ca920c7f70fb948de049809b093148be02f806103d948a62a5857ca4471e943ed521d83ae21d290bc6430cbd480670384df1c7947ee088867d05b547e60068019025947be28f91f891734abc95048b7806647ea45ac5b5245122ce2de9216916316d491748a78ad64a9a239c47508e52296243927c91430f2c947489f878a496a44cc20924ed224e1f6927891130a0c92c486f8bee494a436c56b248121ae01c9200908b16f491147ab84121eaa22ac03f24390f7e01d9236858f08548f7420f841e0b1a10dc20904350a4e1e283de84c30f2c149420d841a098212fc20d04bd0fc61f88454846f082c11b4233841608ca11ac20b04690a561e5829488a30fc4228435f878e0d7a110c20904410876104821c8447082411142cd841e0b32164c20f05910f6e1e283da87b30f141ec43d7878a0f5a200c3ed080112f61f984bc89730fcc25c44c187e6130225dc3f3097514d62b58534908721144214833908a20ca411c8451045075e43781d68fa321bc3e8483790de21aa3dbc86f0f6d1f2643787c8801720dc00547e9906e1fa23dac8370f69204e41b88128f4b21b43d247b390da1eca42ec86d10b9221e4448886909f222442748079112201a3fec8890ff9206644c881890c72264431488d914e2292434c8a710d120ae453882a902f229c40b47fb914e1fea439c8b310e51ea645987a890cf22cc4334829916620a240dc8b310352206440888c906b220441a48279102209a429c89310a52096450882490e3227c438479d913e1e7242bc89f10ad1d8e45a876290ef22e43b14875916e1d8a439c8b10ec51636439858c90e321c42c647dd90ee16323edc8750b19075e3ee81d68fb31f6c0eb47d58fb2075a3d4c7d503ad002e3d4800a8f4b1e94005479f8f3e002a3cec79d00154b2e027880c86c30f1c1b04363878e0d8a299c56b0a6513e62b684f889f715b427d444f87e2113a229c3f108a511361f8844c897f0fcc25f51b589d246d295cc215257110261fa8408a54b0f3c952440787ea101a949c3cd25254a561e79294a5330fec94c527b8bee49ea925c3f9249548fe1fc923ea40f0fb490352278b72489a902c217240948f61e3923ca4870fe492152c9809616928dcc3f5237147662b291d8854f0f4c1534269842a09a2136c21504d909ae10a826aa58f0fe48dc440387ea100a22ec3f908b9116e1fc845a94b7085c52d432987a20ca2196c3d106590cbe1e8832e898b0fec262437d879e0df21bbc3cf06ed0dd61e783748487084c121426f842a09ba8eac09323a92f4e10a8bd285ab085c16a42d9842e0b62263c3fb098d10761fb841c864f0f44193432b87a20caa16ec21705b90b5e10b82d685b7)) (q (ReplayFast.packedGroup 6 0x50d69d184f301da327c07c86632867048434783d1079a50c619e8345179932268f7803d284a50849d18c8918ee333c6598085285f50b466e4c89991200f49d1942d190a37246f28085860a0212644c0ed08723222a16c3cf07a24e728f7d4211b450216110866309be03e41f98c8d04160f0c3ef87e70fca215c3de8881097a12fc90181210d1e1a4428f86a902721bd42ab816703de1df436a91ef1136015c41b81d70f3a021429a542b80ae053403a5429860a4faa90ac4df0cc64852a13c22d04b621c2a12c3d1079e2c62448d3c911214fde2c993f6a7d30f3c1e993e8a8473234114806f04a5508621b8cc3088a325c01f80ed0856363ca0fc06300f550761e783d30bfe4fa2a0cc7e90f554f4e141821e993748c430d4c8da83210aca0c8c8d04924f4c2228c9aa837330c13a8d3aa83332341248ca9191a4f4c2168db09b7717c42f78d4727ca36ea3fad3930fea1ecc9ca54178ce24a42a0ac1af017d364e04080831a764f946c9541385f60882a08c33d068a2c7aa07c5990c5d50361e783d107a64f3e13593cf04d1502ea0585b30b62343aa05cda30b7e34723eac81f0fa950260d983bca80f166431354058366049aa01c7a10bd550062e0869727ff167c31353fd8b1e166431553fba3e2056238bc7170d214fe634b93f78b3e18ba9fac5c10e7a1a5a9f9c53709894fc62cf8698a7df02043d24d139a2634729f6c00d003204aa689c4251a25203e40785eaa7d70f3c1e88dab273a354a9f4c08f04e14f9e04080aaa7cb0f3c1e993e38c12026c138486590ca21d29f0c4670c354f7e006880ca7bb1ef409153db94f64f5e9eb8bd8a7b31e743ef8220a7af0ce419e8c008de31bc410f53d58ade031c0eb4987930e0cec4c4485d90ba1f9a3d2c7a50fcd4f4e1e883d327a317840368242a79f166400b8242a79b17f491f53cb80f6005c05c53c98fd208829e3c04f0e9d4f1630d887f0fd208729e1c7df0fce1f8c8ef87b310fa114405584a90c354f069248192a77f1f9c3d980aea77b14dc91f53bb89fa4ee6031841ca76f020c91653b5870a0e7c5fa53b38e864ec60da83bca75f06d41e783cd275b1d041de53ab8d8a13ac34753a9879e0f4c2ff8409001e09c29d3c39316514e9623c861ea7470f3c1e893a1822219f416e539f8bfa189a9c4c33d14dd34c643e86188fe70004001820d0fe60b32697cc15067a2f42695c3cf07a64e02694c0510b962032693cb3d06722c9a692c3cf07a64bca691c33b0672341609092b70d1d33860d783b6996f172c9394c8d9a46338465b8d291a4a34ac68283cf079a09341258c8d1a4e053451f8a3d0706289265bcd23196e34ac68283cf0ed6077c0f283d10eea0f349c18d2f0496349c1db8a3b03721d043744d2f8ee20f3c3b583cd24e60edc2e481b50e8932de1e783cd1a5e0ee46978d2b1a0a4e6465b8ce1079e077c0f283cd1a5206dc0c493851a4b0f3c1e88d249a5f33846958d05079e0f449c48d291a5e349618182e91a6234949cec67305ad34be6958d05273232dc67093891a5206240ef81e5036e0f346978ab6a7134e641e781df03ca0f349c44d2f9a5634149cc83cf03be07946948d2f036e2ad41c18aa0a73317149394d2f879e0e141cd8b0a9a4734ac682804d1a464c946974d239a464e6469883d1079e2c6469287710ed60f34306939d1a521d1c175871517462b041c28b92a73b348c9cdc3cf079a0eda691d39907a20f3c58c8d251a56341402687710ed60f4c1e691dd0b2217141358d2f1a464e6c0d9874507714e6e3068d310ee20f3c3b58d290e8e0bac38a835917254e666958d05272f01341135395810202ba9c9c3590be24a1a9c8c3d1079a4e3e3718354a71b06c48db538b8ce21cf434f53898e8606e41db5387836e06249c2cab7156a0e1c5605383879e0f341dc5381811e09a2696c6c306a934ae6958d2d04a232329bfc5870bd534b62228d2ca3fb47f4110537b87a60f3415c4d2ba6f608646968253086e34ac9bec5c7080d4dee1e883cd1a4e28ec9bcc76b0eea1ba29bbc2230d1e22043f253758e7e0ee29b9c67125314d6e28f935aa6e30f1c37b88728cef19ec33b536f8dee1c7a9b6c5c723714dae3cb92cea3c707b408791e2a6d305fc3848544a6cf03240658026a6cb1e4c9af528fa51e0a4a9b1c1650dee0d8292fc20524bd4d8635e832ea6bf07fc2bd535d840615fa987c3a704ae4c3a9adc1390d5213e29acc81f10594d5e9ab91150d9246c29abc6c50d9644629aac18d031e3b3a8c7c1450a214556941847322aa121c8c7410f821e042c0f653538c26183c5b351a5a34a459a9a8d1ed269f0104093534d83ee0e643c0833f07b54d2e1e7817303d94d262b1857c98a705cc1bd49f393e6129c2588c5293e7282425289f2a68f01cc98e533184da191c99853458c9e036424d4abf82762afa9a1c1a723d94d0658c91bea67f013c095533d86c60f74415883aa677023c3fcc5ff04d90a2612b838305121fe43fe8801107e09843aa83dca67319cc34e533782ce1544932533583c64ae41bd532d8df2272298dc03f016d2ef65de817905a94c0e2e08698a5ff015c11b52fd80e605725ded239177a0b5a978c60704dd481608a81ef03252f0637a871e90431f244104bbf85b6481433e8544977b19ec2a24bb9808201ea5d9c5d5046d2eb615e923c9743) (ReplayFast.packedGroup 6 0x1f3a5f8c43719f92dc612c8b70978b16fc01e92f896470bbc1768d028bd716fc01e83cf079a17ac59193af19f211ac200884d0fd2322c13b83b90e7e34025bfc25716212c8e0448c8d07a62dfc5f882ed01ee2c8c5b68b718b7e00f41f6820b04564f62591c3cf07a20f4c5e28b7104ae2c8a5f8c3cf079a4dd46b14b7f8b7e00f413b846d080221343f4822305da4ebc5bf45eb97e216fc01e8d5719e20bb407b8c7d1b7e09dc2f54c7d8b7e00f41e783cd0e7e34325f8cc7d197e34046b185bf007a0bb411083ed17e134361de818319d347f40914cbf8e7e345a63ec5bf007a09dc63e8ce519161f7c3f38857109610042418cf9036a1d042b4852d0a6e33d4148c0ff0521322e2df803d043d31f613b85bf007a0fb49d78b7f05da088c5f8cd210fbd2dfe2df803d1aba120c3d3c7a7080121be0da93ac8bd7088c5f887e6852319ac25f4149939e02142f58d4f1af233a465f803d0b7e0bb411087e7109634346c5814908f2224a0a4c1491a5634da0a4cce91a1a362c01e85bf1a9e0bb411087e310fa09dc2f893a50e1a17c413b84f31b1a13746bf867109d2360401e85bf05da08843f1887d0fca209c3ef91df10b61fa41f68c7d191a082c1e183d1079a1a7c34d85910d861b8c6458d891ace35f42e8830d011221bc93d846d1a6a1f745bf834905220d6c1ae84510f02199c0fb814927aa21d2686c03d0b7e353c67482ed04421f7c1f6941d1a6e348426e84ef09e635fc6c18d0d1b1934fe2e0869e9a43323410583cf07a20f4c5c18b9116da0b14a134c8b89ba13bc6bf93bd1b0517ae4e7808503be07942f58cc3197632cc0db803d0b7e0b9c64582230fbe1f9c3f487bd1a4134d623685ef0c3d34ce646820b079e0f4c6994d2181ee0fb464693b1061a32f46908d3f06b234d465c4d3f879e2e4408b8a3c9a6b323410583cf07a60f34162838516d634ce116822b0fba1e742f6807d04e134861e883cd15760f7c2748cdd271e334266dc3cf079a2c2c58683851541322e13982811972349466d45eb939e02142f58c8b04e63482645c0851aa60b9c1e78d2b191634ea690cd2b1a75346e21b8d5e9a2f1704684c5fd0c5d337e69584371a8d32d63f3884b080117ae1e785eb196a33941738b9106b2337a65ac3cf079a0bfc5c88b9907062c422f5ccb519ca13cc6b284dd1ab219c42778d5d05fe16fc01e82210fc61f8443e87a11a1209cc2f5870d0e7a358c685c5f1274917ae646869b0d3e1b0c2e08d5f1ac6174432b85ea9a1334ac6994cb5991a0f3c1e883cd05ce32d466f84dd09e613bc2748d09061a346a684cd170b7e00f41e783cd1a16342414085ef08da088c3f1887d0c3e2c2c68fc3871619345ea0e8d4d1a823514686c5c1271534266f48d771b9a37546a586710dc634249f44d0b9a164f949f48dc31b6e35b42c8859f0dc61a72685cd4d1a8234d46a28d431a7e19c49de86e31a13164434e4d078dc61a6a66fcd2b19c532d617383cf04e6322e1ac8b0a978f210c44e49cf810a343c4e78d0b1a3a094421f8c8a90f7323410587710ed60f441e9867f0e2a1d1c5b7887b045a2e325e1c39f165d2dd60c183b6939f32d44e78bc31a2e0f3c1e68bc719be13bc5ba4bc7879e0f340d783bc9787345c6848c8d061a0f3c1e883cd1a1a34ac683835917862f1c1ce8b1c9a2f342468b8d0d05be323418683cf07a20f3468dcb7d16fe0e0c5844631808e18c268bcd211a2e0f3c1e68d1f1a3606d41db4d1f89de337c0238d1e9a43136c26a8d210e82346a9f8c3cf079a0ef29eec59127e14ec61e783d1079a2df45bf83851565347e0d786309a27041c9c64a4d86b229324e7cd09191a0c3465a89cf0b6e16ec68f8d21283a341c1e783cd1a260d649ba8d0c9a270f3c1e88bc4939f3424646830d196a0f444e78cdf17060f3c1e682df19c234324e7cd09191a0c3465a80f700760b8c9ee8d1302421eec424840107a212b44e74d13996a0534645803f2762018c6894b5589fa10723d6c2330b120b2a042c0850f5a50ec5aa8cb4a7bb03b421c8c8aa763053403d8c8aa3b30e4c5f44d158f3a1ee25f8c84b08f210025bad3b11a352d569d183cf07a20f4c1e682d516320b5c00880f5003e167c33982711a0e4f741dc8d171a1e337c26e8771079e1dac1e983cd076e06d48ec8d1b0e8a4f3468a852f17e22dd412b8b54a7bb348468b8d0f19be137401d86611a1a0c0ca1e93dd27ee347aa1ec70d0d22223c05f87bd0306480aa1dc3cf07a250ce16a82d70022164c8ee53dd89e600ec1e783cd06061c5490a8b931746223c1c293dca85f1fac11a5421887232a23d6c7ad0b5e16ec6d147ad8f5a16c4a1d47ad85764faa042c21928165084a1291ef0f5a50f4a1791ef284a50843d6943d19664e8c66784dd01f231dc01e83050cc6088404287e70fca1ef44409432a87b4e8c67e8dc928760c1426e80f9190a00f411080850fce1ef40908123029a060c6448ca8a87750b46f25435802250ae00f80baa79717c430d4caf807e01ec64fc0170175322601f93ca8173004400f80b88f5b5094a108cfd191a322406e91ef007a50849d182f904421f9c3f287bd0f5a2204a158cd7286a32bc26e80ed193d32be646803d01ba0be411087e70f5a50ac3de82f9007a03b49d183cf07a2327c65780f90ce6048c16e818328730044a1bc01f017d))) (q (q (ReplayFast.packedGroup 6 0x17bc23a896b081a488a27bc66301f20fcc104830509ee380c49384bd097e13d4296841d08c237dc6fc85cf0bde14bc2c68dff11021eec348920316d31c3454fc1830ad1249e18288ea89ef0c1427b88eba832217a27bc8eb0cc603e425e84bf09ea14b420e84611d323a7c27b80831d62103454f48eb860a198c07c8b69244e1f7c3f387e510ae1ef444084bf24061a449d588b50a5a060c38685691d59223e18192150312223c3de9202913317c413e928690bb174497f44b38966111470244b38966111475f44bba3c21e7a259c4451c7a0a0c2408b4288a30a0c17682ff1cb639fc16d835706ca23ac726414388ea114202cc5930b2216ac2c78029002200341f9889901f212cc02c91b120d23d9475e82830896489c42e814288970824014801105da0bfc17c892721b6451c88b831705b641ec1b2805721664fbc10f414381f2003c006814309ea12ec2968461232611d45d34143883a10b48c3405981f216ac014866300b246a482e8f5704120a0c1828b7f10d612fc3f387e50a5a1ef444092030d2222d40c1870d0ad2468a02cc5910b56163c0148011001a050c8338ebb1ec60c145b6866301f200a4007800d097a12fc27a852d083a11848c2919100b2020c54f41438cc603e42c985ab0b1e112c0a18e0116fe12f427a841d085a3cfa5bfc30516db4f2442f4a9f860a082433180f907e61e74005888b10be2a7a225c0f907e62da471c8b6d05e20c0c17e9019206640a416c82db062e0d5c1b28ff72012082c02b85f104fa0204225928696db2da471c866301f22db425e8857111622d483185730902038421689e32096493c20d4b6d96d213d420e8b6b885a412a5b4c66301f20824141830510d61f7c3f2885711022a7e25e868f09ea1b0c29548999fe23fcc7bc8e1f1da6244c44c89cf89ea10742168fd292270a0c17783011f3a3eec16d835706ca3e34475c5f1043e495c94348998506198c91387df0fce215c3d984bd001248b2259c5130966226420e84f523fe273c4758ebb122646c24e7cf651c02244e0a7891291d703e44e7814f1d7a23ac71c49cf81f2244c834892724ea489a493c2ed05b2436a489c0f90cc612f442f87bf02420bc418282d9203122664898f3f209646148c38e970506053c44c491381f213dc2188ebb1d7a38e470088eb8cc6082414184bd10ba21aa437c6bf231d204600b845e8fe700f411147ed810617bc23a91e508a117ae01a802f1be90b1607f82e7059a0b1411145858fda161410e87df10b6202c2f547ed85921fcc40887e504351eb60239437025918661e783cd03664eb22f6c6710a6e4a622f5c2c9041e162c004820c8b0316fc01e822084b32f1c3684149879e0f349d94055879e0f349ba4005939e02140a480051aa6330c676803905da03dc02a8d9b04b216043ef940b0441160664687eb10160b2c2c486610cd608dc6cb805700ba325c6c7803f01da13f4a15929087bf16f4332822105960b1640587de84670b143ef82210b0a160416587ed04650b163f5880b0f5909664e783df1b36330c6958d3b010a354c176803918fe323410583cf07860f4c1e6830d062235a412c85eb1b561b8c4938b6916d61a6c15b835d058a1cfc3c28da70da216e42f88895044221cc3ef85d310e117ae6958d3b09e2367c0da84f11b3e0f3c1e983cd077a1d0c6d38277153e045c5114259810a354c646830d1ad2330c6958d3b01ee273c176803906fe082c1e783cd04564e446d585bd0cca13c41108d9f0fbe1f8c0da880b10fa0ef4166870d0e860d6c12c825704b6369c3ce861911d617ac48943df810a354c1768cc307be02146a982ed07a62db202accc3010a354c67682ed07a601545b683df9a5634ec1e78b7f1721015667683cf079a13ac2728dab10de367a002c149139e021464683d1007a16fc0028cbb19660bb407b83df197217b465e830d04421f7c3f5880b05961624330866b046e333c02a805d198e2fc466884e902a229525f8c3cf07a613f420e92910b32007c13845ed8bda13bc27484f319a633442af8cdc8bdb021465d83df197203dc17685bf007a0fb41e783d107a62e0c5c88b6d058a08843ef87e91a650f7e07b82ed07be17b25b8c7a9107117b664683cf07a20f4c5c18b9116e22db21efc0f705da16fc01e84dd09de13a42798ccf19a6334466e867107be32f42afc6e324dd0f7e646830d04421f7c3f5880b23be0b2c107858b0b1208cc11b825900aa017466384fd08321314245852d0a6e0fc46654005879e0f341ef800519ca13bc2798d5d10de3592002c3df0abe00142f684ef19f917b61ef855f000a33f46ec84f3275e3792002cc8d0ba22fc40028cf90bda4ebc68145ed8b7e00f41f68c8d0416199417784db044233d43ef88710bda17dc9de8cf0800b32342e885bf007a0f4427684e11a0633dc9c88ce7061a0b8411087df0fd6202c1198237000a083c12b83ff16412fc62df803d07a20f3417684ef09d213cc11087df0fd64e6c0da8ddf1b9e4e3c64685d11ae6508c1868ca7046e00fc02a80ed00f52c8e0f9931e8bd707cc3c3931e8abf34ac1e783cd19c613bc2798d4510de35321efccdf1a3610dc2f58bf116460dfc6f285bf007a3234110866501ee1f7c3f387e510161ef4425888105960b341ef812108021a44347830d06220d6c0f785270abe1df40ca86d5112e) (ReplayFast.packedGroup 6 0x2b6236848320a10006058800101594e2e0b98378965f4e2c1cc8381165d4e2e594838d167d4dfe790846d1e3d3b96772903b08ea3b82772c48708da3b929bac47909023b829b1c46f1e514d2604780ba9a2b2d3459583871661048e68a8122a68f005c03d4b678d161a245b35195a2f246542378f66a657042416c531f86f6314c0bd80bea61307ec0db52ff80c6106a03ac02f00e919ae2dc93c4858b19ac162496b88ce25aa3fac2850fe9358e0408d62997b146c65e5215860648521efc2ef07bd0d1e0158346a5f307d49a3525b83fe496a680c5bf1a014b7e01a93d29b1f17046c74d0d806e3432671c03719c510362d6840c9d0309ec9c9425f84fa097a0a0c1411d014a9e1cd92a6a5b700bc35245eb807a17aa96cc39326c54ade0ff9348a53307cc96f527583fe4caa452c3ed114921ae104886aa4e310ac21b9038a4af085c10a9241877248ce1e0817306f9488e025927ca42316fc2778d0099bb137c66e425f810217c412f520b8a6e1182900c04d280947f63558314a3cb158c2b351a383fe15e28bec2f905fa38f2748d17d088a10ac748517da2fa10b4753519380d6106286ac5d908353a5e03381ec9d0308fc19646f19d2e3a04378842b1d153a067408e9788723a5a740c6f11d013f562108437230d3e667cc82ef05da3f527cccf99060a43528c8d19121b60c147ce519185de0bb47f94e97888a10b48a746f1886e108474b4585991a35d46a38d5f04e60d64186858480eb1bc403a518f8cee0b6a83dc0cf03d9418e0fb81589fef084c1fb85e124893f5e0f981f903ee2602579ca1f02322bca7c6cf8d1fae2e6408a8a669faf046c08b8a3e9f1b285c55b811915a93ab615e83089d43191c2d44e4d8afa07640ee85470ede126271bc2050f3615ea718c0990a7e1182680c03d1a013826047826e9bf31da43b787449bd31e243734ddf83fa0faa66ec039060a33726e6c6650595370e339869899d300e46744dbf835e4a6a6cfc5c10bfe363a6cdc5c124e21cfc9ff4d8f8e7e18a26c6c1af10cd362e01c8cce9b0706bc0944d7f836204a26bec047025535de047826c9ae717fc1634d6d8b821a726b3c2b50c51359600f800f024d358e13c818f015d357615c8247054d35662e0873f19a5355e335830d0595353e2e59312896f11ec200440f896e103c3ce4d4d8bfe18a26a5c035043d35163398d41820a0b6a3f9c5bf0fe534de02191dc99bb198c66e92029a6b012c2044d2188da17bc42c87a310a6212422980011125346e2c7940e9a2f170c9654d0d88de1002681c011098d340620092f70fe533e633982da99eb16444064cf18b9249ca673c365077133961b283b68f4f00f43d34ce3890a100266fc1050255337695b869099a719cc34f463d818e18f2667c3050441332e2e29312998f17f422d4cbf80c6106265ec6a902721e141a28293107a1f14431889702ba13ec21986d499771c240bf837a99731e0437a93088cd319a437b82cc996701b496d4ca78f221bba645c10f252131f60ec92d897e31e4c967423580ba08d25bfc82b06c12db613a8e4a939f273c17782f11c0d273e70683051c4d25ae04185ef2785249e16d89138b3e09ba45ac7b3242122ce1b292888f73215c3dc48998e2648ca447c059080522263b9865e904f0c0413f82228fef1bfc2a147a18bfe18aa353c6bb0b511a962d9821e896717f422f44518f2e197a1a4c3050f550476304846080b3012c0228051009e00a4008800f001a0ff42c785ab0b22164c2e385c300b212cc26c84d309be04741a48ebf240238142288283244e1f8c43e86a50b16120490546a5a44e1f8c43e87df10ae0a0c07c840d1d42118429684c109ea1074225c42b1d350d26006800f002200a425984d909a6137c222811c868f120407080b0823b03e42c985910b56163c1f991b120d23d9475e8283089604720c2c08308ea02aa08ec00d244e1f7c42b87eb041203e4014800f07e6047483d80570f3a020404190b3232611842968185051a08d42c485d70982461c27a841c830b003c136411d801a489c3f288270fce1ef43ef8857041203e401483f30f42090c1858247222e05341a3811d069207cc3c28189030a0f7441e8841112e20dc36687590d521a9435384c110e217bc29a47a1851a0a5c44490b28967164c2c885ab09663fc47f98f791c3e3b4c4898283244e1f7c3f387b3276e3f5c230852d1da6215c331858f245a00244e784c089670fcc2228e211c0e388c6f582830cc612cc91387e30fc221f43d086570b5612042c1861b0d0a4dfa3ddc78d0e8d173e3c2921c89ef0a5c136440d8bde195c9f04059805200440078059081a111427b458d86ca0b6a0a1c0830bde050a27bc5930b2216ac1f98e211c0e388c6f582830cc612cc91387df0fce1f9442d88570f66220434888b30e1a1c4c7088e1d09ee3834148852d08c215a470b8183010611d405744f785b60d5c1b288991c1512ce10485930b560bbc18082fb1c1a384470782d905b60c5c1ab83651c12382c2e885f124822262206c5930b2216ac2c780290022003c00680f90966198c22284f71c7637b44478e2b081a217c42b87f7111616341788e2705b60d5c1b288991c49163671d8663275622d471a8e370ae2120432b8c290856197c7178643083510361f984bd097e13d4296841d08c238bc71885cf0106)) (q (ReplayFast.packedGroup 6 0xe3c5f3410f821e131aa6bc34529ad541e0098021017d541610180f29fbb3f7426d8fc8aa071e1c149550186760d1452854ff884e3cfaa7ec439213953ee101924ea9eb4fbc13f94f4a9f3221c32c54f78f0e19629f3c27527cd4d36952934d252953d67ab94f3888a37f2a78c1db03ce03ca896d12d08ee119488e512da25a118c8914ac995920ce450f4be5953a0ce45f24b7f96fe47f2419c3c70d560cdc15e8877104620cc941d1fd22ab072c1b04473a50645542398489090a45625e3cbc70da553be29392f8a9d3149ca7454ed93be0e944df54eb8ad215f202ec05d046d53a6039815aa59b15749664b7f96fe2072a73c38b071a2b62a72c4b51fb5538e0fb81ef13354af67d190b505da407a034c77700d24af412154e1894e2fea088c1110995537e2b0874493a7274ca6f89dd06862622a6fc33f068226524e9c2b7137e0d144c249cd807e01ea4c3c9d3130e0d1419e89cc93a727744ca833913a5272e4e58399073e26624e5c9a5072e272aa6ec1d90af94e960f781152749536e0ff857ea1af0e7c86b54d98e320eb2a6bca1706762852a6ac10928a11a8688a8f19090e43d20bdc17b0d4111be2378fcca9a73dec178901aa96f19cc16c5469819e125a579d46915e54f661778f9ea1af1e149ec42598d520962697ca59067629aa5f1cbe31a5d01a603494b69d27435c222842b1d25435e757842d2301316e86b905c95270e9460c4a87950e1474293852318b52a1e5438a8d0a2a2a4aa68c01f05b5305660a8b9ea99f176420b54c78b1e531aa66c2e9217d532e8748fa305e242d2a34d46902362a32a64c81710752b461c0839707322b42a63c5910ca12fde0b3816517ed2bf61cb839915f952de3bb876f0ed252daa62c60108bd460e8c1842722dd530e046808b03d95306006800f01b552fe086836705a952f6033841aa977180c13654b9812e07b2a5bd297048552d60cd80be85a7003400b80be804b009401182d3254552ce21f8dfca963180c13554118a4a0d0ca0854a38efa528a563c11502322b1aa57c6110c262eba5d2c4a509562e92a51c1ef0a4a045c34294a2a95b0e5c99b54ab866a2c7aa54c01b0835529e2cd859f0ca105660f7815907b552960ed857c82b320f442087c50fa20562a51c1370d564feaa50c33f056d527e0ed850c95472a8c550838516152a8e1cb83811545527634c91bea69b05ec1364259868a4d343438258a93717e431454998426085c19454238c0635da0acd42302b1525e2fc862a9d43192c750549595560e7c5b254938efa1a143685363a2624d8c89354918eee47ca8f8c3a515492d668f89062945f28bc519852316b128be2938521145d523e08d80a31dad504608c868927f5349ea088d2687f7085c1fd867d0b51236646b88d90b51248648f89210b5152360d180bea9170c0c8304b5385e2405a28dcb530a3614545ac4b5396a614845af5489a096109c821475381622894517811b141d1b5e338869c8da71b5c3a986d2a90f003412154858d0a1c72a41c0db03d952062448f32a8ff024c1364549a5221522a3ecc3d0d122eba557c119022e2abaa3dc68b056d51e6a3c834506822892a3cca2906862c327eacfd522ee10ac8a95477822e065a96ec56525b94fee9fd86d0a8eb0d941355473894e12b45a0546f828a0cba7b9cf991ee610cc0cc44f9827613e29f0c74324bd2af6a3793e1157951be08a8117176d4f8608c8af081634f840588aa0a7c3045408b8b10a3230d3c3744f99a3223e64a379068833306649f054719fe610dc7e7546f85e20c1480c546d8842410aa35c3b105b551a608a8af2a8cf15f40ec8544a8cb149c2918c6097c70d1419c8be2a8c712942558b409fa33f1c7e884251fcd51860f0832ea8bf04dc8fe45438a8e150c0bc92908f8704543e1545da4ee418a27dc6a909f5516e09b81589f3346447bc4f739f323dca3e1c1ef0f860562a2cc5610a8d4c1644f9305178140e621f84332071515e01e8400a8ab47b40a354538d560cf436a486d90da0562a28c10d03d95136067944ca89f0cfc19c8b08a89b0234048907b27a6125aa25c17f02ee132aa24c15d23e21b42a23c1450659511629486eea88710e475d542fa85e1f7aa20c01900f550fe7b18f39084a3d02a1ec9c7094e2ec2a1dcebb22ea109c8c24d319a621f8a11ac5d7046950de25884a5135d435e7f382ed21ad4f2608693c8a7cf00d445a93e6a85700d445a8000833308644e78e2305da396a0afc15f1c3d065e0cb81c30331509e01c821e82bf0bb472c415b82be07140ad54238396064aa0ec30509e63402350c1770d4130565358343182950668338e3b087e4112543c51b0a422a1a80ad1151cda10fc87b4f73a09e3dcc1789014a76f02349db540fa08a3bb42379052a6eb4dd4822847b1dd94ffe614861118594fbe9f78443086a38b29f7ce35087240fa9f4c17f06f902b60569053208a11ac83251f58d5647d497c53e1939e38f29ecc3db27ab2f1c36a4e9b9d363af42128e8ea7a701ac282841ca7930d9c16d53c58efa1a1c36853c38d5604dc90e53b7834202da9d9c08d034202fa9a3c00f268d4ec619d8a26a75b00b4716436b86d609ba9d5cb1b0c1e2c3a9d2c159039606429c9c1b501794546219843f22a1414636391aca0832c445ad868716b102c608c8aa8815b02b482084712075) (q (ReplayFast.packedGroup 6 0x32c2475c56d18491ee66898cf2889f15bc2b5844e8973199417782c8896f15ac2b68663097103ae2cb85950b2216ac2c7856b0ada1ee421c8437086a10846558c851ba636cc97f93d300c64ee427e8dcb09b6198c25c87a3109212dc06780eb0802481c014803719fe3364ad18dac81d7321423d847708c633646ed8dbd01d614fc91f44b7939a01ec66c8029096d1ee62c7856b0ada369421584450882364464c8d9d00c64ee427e8d990cc61ee403d80290082010c6778d1109be0c1447584b88f7336942158d91088a32642208d9d2b4a163c9dc84fd1b324bfc03193d3019e1ee40788cc518fe093468880352b4e137c9a855a78cc631fc2b5856d0972217c3f4834926a34d4467747b98cc631fc2cb85950ad615b40c181fb03da05bc0148041008633bc68884df060a12e43dc9202ab4b163c9dc92ff00c631fc2cb85951912273406780b303f605c2644c0ed191103ae075907aa43700fc91f848f012214fc90d81ecab47530c07589cc9bcf00649484dad804e03ac8f6444d8ade15ac2f7844c889f020c2274cb19962379c6d64cb1a66632c2ad0c7970aed56763cb921699635674658559f835e49f26f3c4371bcd56762228de6810f216c043820d02d21e72acdc4d51a0148de32192370ff156662b0925eab2f1a4c34a8ea0ab2b0f4435a8778a3eb149c8fa54538a4e514a08ec09b0239564e0369592ab231acc37454898f2e190c2be81dd093546ee00980210175404e8dd82429f2f404c18282ef1f2d390e84d909d0866390a81cd59120725222ac9c5e10835564671c8e2d084a38baac7c6bb0a1d4bc61b692f0a0273dc41789012ab1b19dc16b53778b7a4ddaa3dc68528f5562e33c86750ef1562635b87790cf21442674c30519d1475e6168ba70d0e30aa1b1d1d706c5561e337866d0ef106560f883a70142065292cc70106f9031e06392589ae335c40f647cd8f9a20ec1eb55858d621abc2d452f983f20ce496192f890a31e4495986af0d261ba20c2c18510a2050a9adc1390d521e14149883d0f8a218c44b906326b6137c36844fb8272147c27d5571857203643279570a5fb07d497e55838f121d12984c1fb261256063a181b8aaff0084230557d8d2637a2abdc6b30a1d55e620b94cf2aef17743bc557589aa13b48d0557384260a9aa1ed43d096212944e15571a3d655be94482a680cf019c20c556d871a0e645f4556b83f20f72ab4d16f09b24582971c1f925c6038a8e9c67109892cb68e9956916220e045965569872a0e0c5c851d3966a474c5cc5555aaaa45daa54c59d2951501e37b81c6a7ab163ca03533d84f640ca8aac417083a019c24c4d1f9616347c58d4b7fa7aa0a4a415c60508b507160e281c316fd200e41e8839103e20a48aa8314839b091c19741c78706095c3c38637100609840e381cd2679200e4018801105620e41b181c32541559e3c9857e8413082402b95398f4a086aa88d51121ea108487e4cdd8b7a337290ac5b52429538e2df9538a8bf07d4a7154598dfe5162a23c33d28bd1eae01787aaa5bf16e496f52dd8dfe4b728f1c6bf288d21ee2da887a9a470fdc8f1440f8666348a1f7c3ef081d559624084671e253d267a484790902119c7975563aac611e42408f0eaac743dc23d8f1aaac30a0c7fd555188ce43b2a86ced92a193be677c828304fa3ffa77ccef904ee3b8276cced92aa15496300845aaa172cc4a858aa6a2b3419ca928f629e933d24234847b22b13d2679c84631e913b66142827b05023b62aa8d5511dbe09dc77b555185065542890d13b086e4482aafc06321a9557645c92af09d2133c7f1555ba0663c9c13a9094a9230104a485559884210dc89555578b86101a93bc15d24ee0f5a798c4df1e61553e5fe839b15b9551eaa79546aaab468426e8ff2aa9f09cc13f8ef89a43553c6908f7caa9f136c2798f74a5d34ba4aa7417d8a8612cc00f929102f9056608b8158aaa740ac78d8275211d554613e82851ff937beaa88deea5d34ba4802827d1dd1554613e82831c49553e8558f5904ea417a7a1c48108ce3d0a885c4452215033606680f2aa9b531ca4b554b9bee10947005549887e109c8c34cbd83ee32f2aa3cfff04f23b82aa2cf23206209d4849554382fa12caaa0c4ed09aa3aaaa9fc2791c4954f62dd9068aa773e947d984db1f513a7e23184791d3d54e62db85b120cd54de2d985b90b7e45d2a9ad53509e613748845535a1f2137c8775533aa66384c70c84db1c4554cea9984f309ba3aaaa99ce8f2a63137c7424d2189ba416a148cd21052154be3318690a07b40f47b884df208d01d602b8074aa5b191c91f9468aa573f2c21c8e1ea9fb53f472184371c9153f622294fcaa5354a473d84371ce154a62229527887244926f7cdef04ee37b2529c33b14a5549613a90b096db380c5b68e3aa5d309dc9745523a352111475855219eee053481240c1891a0302a8fd045213e09cc893551d84e644f2088c67d0221546e01c8e12aa3316fc9f355179c7e09dc71454d7a10e09dc8104b4fa8c62d3c24f8b489a4f349c5144aed95da12aca6b4aed95c2127c5764bcb867a2f2a9d8cd27276228caa8acf1b08d2440aa89c4030de1445688a82832051544621b842b21d5535e2528ada9593535c564550f9e4e0a0c819550d9e52425c13a9034aa170e141cd8b2a978f1e145e38292aa13) (ReplayFast.packedGroup 6 0x115c3b98ea10986143222bc7030ef2126435b84570b510fc623384791b2903ae2cd859d08222be202cc3f101d601646e989a108862bda57ccea1092a126c22b81e72b1e16a257bc40719552ba60fd924e95230cf48fa4a81aace1acca4f43dba60e0f6a525d57f0b51281653b84ad132126861f880eb1341280e5018a0509562792501c4ad096230d24d0cdd3086a3692383c96b244d123e0bf92ee8893100c57b43f1891e15bc2b68707149611241f88c3f184a12ac63a834918b1112653f856f0ada313461984ab095a31b41a48a0287e31c1c247856f0ada0fc453a8a81095612b45488349131d0fc6247870708921e4c52592b707e215bc2b68adf15d212ac2568af9069226821f8c0590892292c2018cb10d161e4c95b8707091e15b408b8ba902520fc46774a4b8e0e123c5254a7f8f1a29fa57bcdbd08c63692224c707091e0164658856f0ada1124525856108062bdc5bf8c3f18ea2fc49314b7f980a32c43428b7e980b15bc2b68c4b17e212b49318a0096ff32c42b7856d189a12b45f8926319392bde6188c330d0a3092525c56b0ada30bc2b6856b0ade312425584ad18ca0d244ff44498e0e11242478af71496393257bc70701d60164658856f0ada2dfa53fc56129ba5162383c70700b2100c0758cb11b4a136c6e5842119410fc623b84db08f6118c27983f08e0f29fc3838ae785620acc4f18a8f896230a2383ca8f0ae229fc2478ae700b2100c1e6856b095612b4383864317e2158462e47078ad6125493183f70a0610444fb88cf0ef21c0e38187070b512b9e2b78c1b095a0ac44f64a7f951e14a4247851301d61d842b781c9109e15842b18af7188a31046028a7f188e304c5734c458ec207245398bfd185a304c56e4c418ade123c2948a8f01d6213c57b80590806158c2b085130ec207242568bf124c627644c689fd133e304e1a290d697e303ac02c8643293648d46f14af7988a30ac25584ad18c20d244fd4a8f8a52016457b8403151e30aa57bc0eb0a26497c02c8403151e29cc57b8bfc951f03ac60947a38c861262247c513091e2fc492f852900b2100c0758cb118821e8c6d28bfd185629cc1a28a8e988303ac02c8ddb08ee11fc6d292c719b1304e6ed84771b492fc62478bf111d615b42558c13259e31d2609c56d0f2e31625f8c48f01d601643d18cb093df15b42b78793259e12b44f74b7f8f4630fa57bc3451b4a2a3e21c8c40909f144c3b0856b03921d5c62f8a8918160d145bf47c7819e126a3d1cddb09da13c46d292cb19fd112628980eb196215bc2b581c903a615b462487a318ca4dac2b394890c861e5c4ff8af7081615f40ef8a8f18ae01cc08b81570f8e213c22484db09da371c5acd58b09891e8e2b6856b24be304c28980eb19621e8c6338c570ad615b43b081d30eae1a146349301151e2bdc08b834516b21b523d1c56b0ada2fc425889fe891f123c02c84030f4532765018685140131d625689f48f4703ac25bcdb308423692247c4b70ad615b43d1848f185d1e8e3d1848f8a7e14f425b80eb00b215cc2b88403193a123c2468cc927a64ee40f68c7518fd33262ee8c850ef1327664295788f4712dc2b5856d095612b463282b513fd12de07580592b4a12dc3d18461001e20346d247a3896e56942b987a318ef02642304c418ec207240e9875723ed1e8e25b95a508b61e8c27e8c4103d61ddc24d4c41896e1e8c28081ed20f6124406b84fd0ae2562c265801100f6108421c8c9c8f4712dcad28cb10ad648fc22d87a309b6309c23d8c7708421a9c66447a399021a9c2108dae8d4f141424781ec8a2315bc2b58c40896f56940758cb10a6e14fcad6924308b215cc2b88563190a372c26d84b70f46212490d80eb190a0fe402c95a72b5e04fc0f6848f09221444ac486a6ab5f03ac02095a9887232aa63ac43918e9486e67f920708f6108421c8cd91b6632ac282921aa48732c407595a52b5a490cad4847b19b1569e0098023024d56960758059196217f4ad284572b4e56a423c95aaab5b03ac02c95ab88063692ad4c56f0ac214a460d8c230d0a3082ad2c5fd2b4a569e0758de2ab4b18043028059080603ac658856b0ae232146d2877908f213fc61384db1b9548d623c8da49b731e3432f4d91885636426dac445193133363c985768f7317f42d445f78cb61de21f8cccd1b721ee46da40898ade15ac04485f707e134463168b558f1a4d721a4c64324c505e615a80bc821703b465740eb80b232c42b5856d086e10ac22284410806364464c8d9d00c60934688810b1b32198c07584d709be3684677804100f603740bc8127030606c40d98cc51af600d41a4827f0fbe1f9c42b87b30982002405441798082198c2b5856d01ea007c260885f0fd20d2491a8cc48217018c63f93bb09fa166c65f84c5252205e4008810b00f6080c83d40eb81d612dc42f87e900c601ec1a480ed19890d262d78035282609446b540eb896e217c3f48041008633bc1a48d1080b303ac5aa80591ba6110c9998caa994b1e342bb405996aa164c65280591b9532963a79333002232ac948842d194313f46d94b5588821114215858f00b21d3c999800d193a32945aa8ca080b301643a7434980720d22ad1c7910cbd567e35986e6a44b02449124855809e2152968c5f125a14d46023959e9b5b024402380ba99e7024405d40eb81d6))))) (q (q (q (ReplayFast.packedGroup 6 0x15b43ab81d30392073c2b5856f0eba1d8402c867f011226842898127189214442948a83189e0fc4575844f06620d14603925f01fe49843a08c5087e315bc09380890ad626842b68c490a5205f402c41578962310a093c12708ae01640ab817da6021a6a0abc12708ae497c4d0808900b219fc3b0856f0392074c3ab84c30f1a1bfc53f857d259e0fe40ec85450ce2189c09488d102ae170439f817d096617f427f8021012216a4427885307e21904576855b19f6062466a462795b629c460d8bfb10b23082261c12708ae497c04480590cfe1d742b781cf03921d5c46884c302ae189a261c5c128021a5c3cb866f0ce2519a22bc9a1011215bc2b6852913de3072093c9a10112016446884c30a52049c65f84568987130c02c4859868a113a427c9a10a2602242b7897313d91f4e2b191a28c4f189c56d46a78f1a15842bb462797f6308c53887d3183514fe2b0812e889f045c29293fa87e336146bd84ef19d5067e1018578811302243c9878d113503ae2e08626811303ac044856d184a067c2558c58833f03ac044856d033e0ad44fa419f8ada02240758c2501ba31d2075c0eb096212b44d0852900b223ac28980890ad6309c4b98c290ac20f3442c40eb811201642b5819f0afe4d740ed81dd03be27dc46780ea833f02242b5819f13ee0ac42b5852918be2a2428980590cfe1d840e481d30eae302c1f8884e833f14a44758561256e144c044819f13c630ac1588a7300b219fc3b081c903a61d5c5fe8c4507e30d142229448833f016446888eb0ac214a404484ab033e0fc43ed869712ee113cac343f180b223442b085290ae627e4a0080cf24c6113c24d853f0d4d067e255805911a2190c0cf89f9019e0fc24bbd3f900b123ae04480590cfe1d840e481d30eae15dc967925f0a2623ac2948977131a27ec4ec834511a25124037845692ef23ac2bb85290a26497c044897380b219fc3b081c903a61d5c2568a7317fa30ac039897691d702244b988ea92ef0d14a24497381124b3c2b68c7491371a6c02c40ff822e03fc9fd837f0662498242cc6432b0e1f6c34b466182fe123c26486608e0705fc330c70906f10226330808900b22344381852b0db2049c22b93b90b1e166c325869f10a71bfc2b087791027077c2be47d3873e03fa330c56b011215b402c87d30cc227fc967881318ca12ac61748138c86197c24c85c10e7a3422330c0890ad615b433047d3811215ac2b680cf13fe19862568c2e811301642b5808903ba07ac06786610fa615fc294857d140e12c463786432b0e4fd432f47db8b82197a3e9c05911a2049c04481dd0afa1b0c33080cf03d601642b584932b0e4fd432f8a0288af115cad48da48cc302240ee80590afe14a42be84c38ac21a6a260c99d096f12c45704457886e36d20abc1571b4211e46ee444f98fe11e464343f189320fc426186432936115a044c9a10a520164044869a889b12c4224c2b1133903fe2ae87d32599022602c8089134223442b08a7f0afa076409784fd01fd055e23b847d1b5103fe0cf849a811311244d080590ad6022407f8499092e191c32183f709fa14a42268157089d11362e3880d002616a20abc56b02ae130c25589750b51055e2b581570bd230d20abc51300b219fc3b0856b0392074c3ab8da50d9a372c21c889b09ba1f240ab8a7681ff268402c88d101fe13f409340ff80b2234407f44498c96104424d40ff81fe067e2468127896e10dc6c840ff9342126c09383d1033e36946e5843901fd067e4d0849b0a060f443bc84130a52016421b84451b323264224857d0e4e1a6a093c49b082626842948127086e11146cc8c99033e11262b982031b4201ec26c804119dd067e4d0849b0a0610dc63f87790c0a141404480590ad615f435393f50e4e197c6d4870b0cae4d2c1b98a9518de2bec5f08c71089a528a093cda51342126c21c8c851b9603fe65584dd09aa33fc6ed80410ae61a9c8f6819f024d02264d080890a52016422484c101fe561a260c56b0c86113e63784ab186d11263ab81d3039215ac3b080590ce219cc289867f089203fcac38643091a21bc22693fb152a12ac53b444d889a0d1419e8bcf17c20ac425889d081ff19c433986610ad615b41e683d1191a320463c80ff09824e4442f8c7b1026293c6ab44498ad6016433886730b26167c2898449089a113c91f8a050bcb0944a7d444f9ade13742018d6a889b0cc49068a57067629a415882b3132212c454a44498ad604642248331067a48345c3444980b219fc3b081c903a61d5c368889b0f92057422284392b5502264d091eb0932190c22486610ad62be44b989770a5231bc21b85e70bca022457b8d9507e217bc3ed844c811301642248445086e022442c444980b219c433985930cc21124429408980b219c4339859f0cc210dc57b8d951aaa0224227846919892be602c86710ce6167c33084ab10a6195c21b844510b22bdc6aa8089089d2bde2c98402889f15ac2b68d951b32331407f84c123ce113a044c56b0ada35dc69a8d951b3234f407f84c123ce022242ccda926fa32b2429c56b0ada36f46b08dcb01fe130442c8853089a02242278de31a924cec66c49a180b21c0c468c5c708051ee61fc85c10f71233e2e387038e0636742208da48e0710dc21a8dd2898701642e085c707e2115e6e084631b5103ae46888cf01d6) (ReplayFast.packedGroup 6 0x82e0908d8107a60f3c9f18db719ee03dc1748d2b08da16dc1f68c8d041633441428083031202bc3d787b30f3a1f9c02b82231946093468c412187a60f3c9f18db708da001c6eb85b707da323410583d11a56334401b8083024233dc07b822d27e21d046e7818b09de2ac45628d0d045649e2116c0071bae0f4c1e793e31a5604840ef81e5079a06e43a083b8824336dc0038dd70ee2079430c85471b9e4dcc6e2852f09aa0a42003c3cf07a6048426d84f309da371467b8dcf2746041c6ad822f046234640038d4327c634ac6db865519a1001e1188d19007a04842798cf709da373c26d8dc5020e4e8c6ad822f0cca16dc1f68c8d0416320c1e185f104ee088c3ef87e70fc6216c40588710f6621f42e9822d1b9a12e407e835d1a2633442439395000e187a116cc8d045a097c1f742318242136c6e284f319ee041c2768dcf04620fbe9c68cd0846304842798cf709da373c26d8dc5020e48046c087152746356c2db8487050a08c46db93e51a86115c3f78e80846304842798cf709da373c26d8dc5020e48046c08285090e18349d18d5b045e19941f685ef10f508be17782eb08023462090c5b707da0f3c1e883d3045e350c9f18db70bde11b46958cd1006e22940418847109a21248ef87bf1102114c0a18a9519ee048417883031ab6360416b859f28e9048642b85ef191a082c64183c30462356c9d18dc50cc603e425e952f0a620fbc438868f02421aa427d870f0ba62192118c80b0416199407b88710f3a08c46e64a95991a082ca128d5b0cca2baa117c479045d10069008d80845f2a5468c822f1ab619942db8af7080200c41268ca295ef17c42db83ed191a082c4238aeb90e217446e8422f8be216dc1fe83ed191a082ca1293a3010a33dc6e280370102229407c8663108e1e7442d8871045e097a54ac3cf07a209dc680830505de33dc58c8d5a9513136c2768dc50a6e373a541c2bd216929fe33b82dc94d3029c5914a57828a1afc11c832e9447198c07c8d04940f47b409548278b7a209a4fbc4d513ed2816101809124c61da43bb864b289a4d720ddc1fb0375280e5f18a9893ef16fc671456593ee15924ffc75906c127de15884b1131927be2c7859b0d3d047e1c6811e8acb0acc54541bd82ea4b742b281bb1b5a06f24e8c2691343024ca5c49918cca0d641644977869e1ad437745398a72131232ac5b90ca925cea9a953a921f192c9dc487590ea3d9c23c8f3a9217475ca3d947c920f044443748eb84a2233e12491e2913f227ca508a7a913f0d041a28a4082b7056c44dc1f72585225635f852a912311fc23e8f3890eb11ec240917890c311ec240917490b317f4230485394c62f2419a8b94909f4494215911a906751540f6482d8b46165c317481b9dda09cc780454f8a9e32e2261c479098520561ce8c3c90070a1476e47618ec22d341c38b2a8ec30e741c18bee8a231444693475d84323e5c86882ed1f9d1d5e2df85b321e916c62d8953c8e2343c488284dd1f551c1e24084791e65195601a82830e0d189e7a18f5908d246322eac6130c2a318a2c4d35316c6185463945158a2a29cc612851f1855145628a8521186112ee5a084a516910fce10a957287531a1c184423787a204f4a2880fb8d6a0caa02dcef9213e411413a8f38800f00d410d87df10b6097c14785f10b721f8c43e880b0fd61fa410593e7279607c43bf80fb046e001c02d86270fb903ee2c485d5059621d407d81d685830eb405483a90e2207e490e42bf89be34b49bb42098caa343c1e882bf07e647bc6c98035058233b425d8d5327d60c141048b08897732341e882ed0eae1d7458442c18caa343c8f780351b260fcc15f8c8d04160f3c1e88b191aa61d5c3ae890b16120b041708d6904a2368c64b8057097621723aec20b05860af411589072a711d5e1e883d315fe0af458043f38caa343c3b581df0eae1d846bc8cc31a5634ec13b8da7029215f2104c3d1079e4e846cb83f30caa343c6468085006a364c07c8209192e082c1e983cd04361f7c3ce822b160a09446b4833914450afe32a82bf000a1d846768d0f079e2c2c1769428857f1d7432a8d0f191a082c1e783d107a6200c581890f045620546c9803516322c2c6a982bf0f3a1f7ca05821e902b0f3c40186551a1e330c0428d53102a35e41738b0a902b0f3c1e68ce090070f3c1e687570ec235e46708cc28ebb19541e783d1163a1d8404280050eba354a3b0c6551a1e0274141941b1a4a369a3aec3d1079e2c743ab8d790caa343c1e68b7d076e0bbc0d78dab198601541418da68eaf1954687828104e6369c6928d3a8cab368c1268445192d189e333921c8adf0ba40c48ab48aa316e464d92de8a670ce4518451187aa4ec2261c47b08ee3d7a25fc0ed1399115e2f8861e86bf03849f343078b7a2244a9741d381f2137c33184be838b170c9cf4169a85e087a08fc337057a1aac37b877d0d0e115c40a889511463ab418393c50d9e1c7438d84e50b5a071441692d906c20d7c0b482770072087c3f387bd0a4e047a0e2c6870dee1df415e833708ae228c38d871d0a961aac44a86cf278a144c40181c5113e207ca2391fd03a620cc32a8e372b4229aa0e2c337057a071222bc81b10524a0a227c71b0eb619621f8c17503fe158c0dd41c98aa214ca093c3b1252903fe434886081130f4c326877880b3)) (q (ReplayFast.packedGroup 6 0x174e34986950b51173e82e86c720c115be82891a88acb1e544bb453d94920ccc53545319712296419f8bd0897b3f3c2718fc8897312e47f484e71fe912e627484f32359114e13682690c0e0de2207c5dd0d66107a200c86108023d8a1f7c47907dd100643084791e6d0fbe233915687db3f2c27591768107020c05543c39ef20ba480c43bb819e032422f43ada0521b1481643ab8aca299a1c9c88f0e9d0d763c9852926b90c464418658859b1afca3742c58eba411a160c5e1048e483412142bf8c0a0a4629e846084bf026c304826c84bb562c26542318a7a20aa117c5c70d3d08b629b84ca84170bbc18083051f2907260e482ed05fe43220e4cfbf05ce3e820c3c4b50eb6072207ec1370faa511a07ac5910b3e1a7a057c3392639001e11780f51b9e061c6ea8d19000e36040578cd11a56350c13b85b901fa0f3c1e683b7077206bc3868cf70072087c3f1887d08fa187a07ac0af19a2001c6c081b501e902be0c38dd5045e34641058035050608b46a1808104621f9c3d98481015d08c61178d19030e4b7c6ea422d830e37541178d19050600d42dc80fd0416001c6c083cf07a60f349f18db70772020c23a870d262d061e0038d81030e08b46e7420b800e36041e783cd16e903f61e783d30be217bc6a193e31b6d03d61e683cf000e0edc6c04007800e08240ef81e506fe03f467b80f50462082c0c4936d19a108c69b681b68417082c1e783cd156a2adc1c18cda841703d407e8cf705d250b46ad4121a70a2b44a738aca81eb03f467b83cf07a20f4c6eb8303045e346401c85bd046208843ef87e50fd2220407a8dd50e2a48545c98947171a2dbc6e293a31ab603dc3328359024103d607e8cf71bae0c0c11880f5041508c61bf800704121dc43b587470b8646e43b8837f0ed61d1c386822f1a3203f467b8dd70606001c10483cf03be079466881b703122ad466e8dc52746356c9d483591a8508be0038d290411082e07e8cf706fe0f3c0ef81e5079a4e1c66840fd800e082407e8d291a3103f60038209258a03f20c3c76b03be152c2bd414997262e8c1c18b1a824334cc6a140fd9bae0f3c1e88b191ab60b9c1bf800704121dc43b58d171baa1d1c38a8281163503d60038d35041101561e883cd0a21001e02a8cf701ea02740038dd507fa077c0f281211b0206dc07e81891ab650b49d18dd7255e0c0c55d40fd800e375407a809d00aa04846c08d251a860d6407e4121879e077c0f283cd076e56041dc40fd80aa33dc07a809d079e077c0f28d81036e15ba02ac0071baa332c02a40f5800e375402a939919a101560038dd501ea015407e40f581fa34641058d5b007a16fc0038dd51b020524090825f05ce09fc11187df1016216c0408359041a0b1493d858b1b8a36dc16686710a6e03d42654149829234641058d5b1b02001c6ea80fd0b8200f42df83d319a24cec6a1835904e60b146e286710d3d052668c820b1ab6360417380fd007a16fc0038dd507fa0f4c386873d02423344002933b0442350c3f2835904e620d416283ad1b8a060c31841219b9e34641058d5b05ce03f401e85bf0ee2079413f84850446566c90887e71b8a33dc3d993731ac6151c9f28d4281fb34641058d5b007a16fc0038dd5190632341e18dd705de19940a482311b0209fc41387df0fca216c4058881106a0484386868d04be19941ac8991250e097416683ad07560c3c18885f30bea0a3c07e81870b9d048613f820b1ab60bbc09080071baa08bc12fcd251a8508be2df803d104e1f9c425822f1b9e1f9441a87b30fbe202c42d827f0416356c33282ef190632341e1808106b22644943825d24f60b3418783110be617d41478db701fa0b045448a9e8463082c6ad8dd705de00f42df80071baa0f3c1e68d251a8609d411187e7109608bc6e78743046213cca048cf68463001c6ea8dd70416356c1778d251a8609d4090422f89da338a0a4cd190416356c177803d0b7e001c6ea83fd19a200141178d8102924d446e78db70b0213b42358cb4845f001c6ea83d32676350c1058d5b0cca0bbc01e85bf04e621141ac87df0fca0b1442d88811b8a49ec6db85fd279a4ef454487171b9d08b63a1938284170f3c1e8942d1bae082c1828b1919ed082e9d18dc5285a375c33184db07fa021401e85bf03d20f3c0f581df03ca0f441e983cd16320b5c16a8cf70b3e03d400f8b83173209c42078d431ae209d415f412188f63402003c3cf07a2001c6eb8121273a356a090c0071bae082c118822f10b61f7c0908d430b6e00f413b822d044508be10580071bae08bc118ccf11a3108be105809d0242350c2db83fd043200f413b8005045a088c3f28835045e060c0d781b11b02373c1ac94d8845f04846a182770b6e00f411682230fc621f4105809d07fa086400280071bae342c13b870d27e236041ac8719058a49ec6e78dc50bda36da116c20b013a0ff410c80050242350c13b803d000e375c2db83cf079a0b9c6c081af275e0eec6e7870d043e120c968420b99a200dc24381211a8616dc1058183273636040c4812919ed082e13e83cf079a4e543fa87b51b0221fc22b870d0771048609080371a563342090c1211b020f4c1e793e31b6e11b40038dd70b6e082c6958cd1045a4e5c68c422d81060a142f782e7244e4b4c3ef87e723be1ecc22980af0a5a0e4c9b982c51b89) (ReplayFast.packedGroup 6 0x257a3e5cf7b05c6406a3e1c023002604aa37ad259076d1a8e46588c9070a22fa18ac387121904b609682ab062918d631a88e9070a243231ac383073623ca29fc2cd0a5513ee48889670722254218ac31502590ffe948853e862b0c541f9d4a918661bc4009859710190d3e0f382a6862b036432783f281ff03fc453412d825a0d3c49c412d862a0ffc096882d0e8624bc9b584ad11850ffe49789030422165c10a8013101a016c1ff8932825b04b446184ad125d04b609685970b46102e15a862a878f541ca8643b5856a02da096c3b5025a08544818211237654321dac34f056a24e21a7c4ab125d0c5615a91ba825b240c096892d072a24920dec6ff0e91064e2ab871c825b240c4928193078e24a446d834f12760cf418a812d0dea24ac15e811f288e24f440e83b5102e23b408a8eac83270f1c49488db069e24ec19e83150dea24ac10b8211042a249415e811f216a404483f893d032609d449b8f0707ce0ac40108013037a02da1a7c3c712520c5410b80210426004c3ca83530562230c1a78ddf11da02dc0508ef11e1a0c34783434f878e24a446d834f066a24921a7c2b104220acc1a983c712521bd44958217124a0af41a7900e878f0d3446d821704260b3449a8139062a1bd44958023042208540098afb06520c9c49d86a30ee6079c28f83c7127a220c4768125124a240c0b2811506863db43e182751f0d0f1e49d8315025a1bd449586f70efa0acc49c83c70f96240a1e3c8db0ada1bd449583c71152228c431887309f618d4205849b12611f2e3bf86110e350d3e49c8903025a085c2cb80210b460854009834f05f21f3c3e586291b1e220c84180b704ea3c2a3e7c903042e008410a82770c220a0c7c2893d1de6220c43347cb842e008410a8f9f210209d46c68f08869f085c2d18215217e41f46c78277217904b609683158dea24ac4928389120504b6492812d127a1a1c49d8353124a04b449e868712761bd449582170422165c2d1821315f624a415e8903056624e43148611217a0bec80d412d924a04b4476867f0f1e0ed44419077126e064e37a892b06a60d3449d88db12520af45d69359288d04b649288db025a24ec0c180230422004c1a18115024a064c18a83e11edd0c5610b83e10415064e10b82111f260bbc7b6412d924a04b408a88da825b24cc0098183004619fc09689250dea24ac0b282170422165c46d831503de064c276880d05890c563e588290f9e207c49286f5125605940c180230026236c09288a506620d3c4948137057a27fc18a48a5842e084c57d8929124a0cd415e81151f251c863bf88a48deb085c10a8b7511da169c2cb89250dea4a941ba893d03b2078c1d28721115a1a7c0e4c2170422072481b48ad879a004c8f9472191da24941d282170046084400988db024a04541058f6e8deb249410b821516ea23b4602893702ce008c009837f076224f448185570dea236c0929205022a1f44456893d124a169c10b82110b2e0854499869f0d162df47be82770e4130160bf8c048e471c8c3a88720986b045c08c8ab89867004c00d807a9863193ca624c2f89fa32ca610c37906ea30763038d76982705cc5ba837b0cf61d9416c834d1bbd302e36c86df0ef12a5627784dd220d29663b987690dcd22e695788b914b22a52603c4e709a2457a266c4e309c213348b24c05842e0854384837c97f707cc0f888ca97e33f5c1eb4bef97de39c4219912497df109c2128e7a97c331f40db4971886643aa4b4c2510de11ab678c84251e211686213843f21f91656a8b8e6c89f3108473043f98d5a13e21fbc73d0c5d005600a8be087eb1e443744015802a0fdc1fc80ed28d20ad42ca85a107ea0fe43158f4912e212944b44b6d9bde2db2412c8250fc1007621f90a2802b007400a807b17c30fd41fb86f097a31ad419648af818a22bc0ca4bcf875e377a5d4c6b50dd12e4e8e78f1694d3059c2aa839b14d12e36893846322612e268ca8f4b22b611d479d436383860d8a548c7830bd22a425c3c1f72a0505663c2834502b113e625a84f896ff3a2474a84251d692df67b48f8505de3e425bac3af15f12dbe1f0950c9683134c8af4b2b899a3f12581c441229d2c069e0956a8e3b1bd43c0871c95ff0a0c8184afb8d6a0ca257cc17306e92bde210843723012bae8a5842b22d11e9e2df87a695a30c0417f8fea953f42e4177910c8baf494415c405d8bae017254acfeb09ba4662544c6e914cf1db43a34a598a2655720eac39103a926461d0926492ef082c0e44947826e0f244579204914b18449b7488383fa0ed4949487ba33613747f64871a32e459c26d91a690cb2194803906490cb09cc14090ae909310cc8a648478c861252422c0d923d120d6156826c90570c0480b48278cf213123facee5281d1fbe37f84ca8fab3ef481a830522911efe3df830103911efe3df8f7d05d63daa3dfc2e9060640723d7c7370e561de23cec5dd0d7e4ee23b8c72d1a351d766f0848719ad1d6e1c3936e8e33177435993b88e2f190caaf42c59f2e0b12387c2032acd1aa62fc85fb0ef11a3e23b847f1e651a36a6194828ccb3fac7bb82ef1f35196617d82f3227d18c655e8a1d0236292230cc1b1234517d62fa904508c6414a2fac47908ce40ea29ec79329b514c6298853d06720cd45cf45f38ee61da437745edaa6e538c82285ad2085))) (q (q (ReplayFast.packedGroup 6 0x7260388217042a4a942d380230391081e09680c50796085c10987a903ae20e4404956b07ae1d543c2833104c22bec105895c839305840b283ff12b1071e3c69310832b037410b821500e24a944a8812d0042004c05b8911023f095c08f419180e2085c10a92a50f9d05ae1768f88823f085c10a838f20fe3bdc05088cb114a231c15e88c4810f029c4664071825a021c038825702d6084410a882d2a1a065484b4071823e064403889530ab2255208fc19100e2021c0e3811f0c2a254a08fc0870322071c08f816b042e084410a882d2a1a40d4863914303623ef4176893e838f05ac043812d042a095c10382150422021c76c8195a376021c03886150c220ad44b7411f832205ac0388087023e04b41088021042a004c0ca88f511e6095c37b81c711fa07241da8ed883931bdc3c0875b06c64c2a0cac19102d601c4043811f025a09644a8825702ca4c3c418882f10521f4440388a3032a1c8446589650456072212cc0870422085412c95071db10966043812d00e24a6441c883b10524c3c446819102d6085c108802100261c8c33f8259016e20748e2893e84b305ac04382110b2e168c10a82b50c520f1a115c16b010e084410a8013069249f440b4207905a425a0e4c63d12c106460c88087039201c43c08217042a0dd40ec83770eca1bcc0b9816b0422008400980b704b23b6441d888d24521c7a0e4c217042a0dd40b08173039230140b58071010e047c09683cb0042084c0098963129623d42b585570322232c05b8bfb014222bc778830f1e0d06460c88217042a0dd40b99506832305ac04382110b2e168c10a8d672a1905ae0388087023e085c10a839d074e13ec57c88f480e3021c08f8217042a259c03883830736257c57c890080e3021c09685a7042e08442cb8215128a01c44af825720fe3ff415e82ef129e42641ad869880e325140b5833100e22354043811f12ce085c10885970b4608541ba817302c224040f983d710821f44103907f1ffa0ad4176862903220274a86420782d60cc408f8967042e08541ba8173120207cc1eb8841180a25e42b581c9129e058408f8967120207cc4a2812d0796008c109801311ce049409b811503ae0a3c7bf416b810e04b408f8967042e08540b5825712be30141ba81c902e625e40b0894f120215ac0f989450666096c42083d682d7047c4b3821704260854836907f210a0c344a7835b12fe0d144734071825a021c08f821512ce0e344af838304ae01c44a7835b04223ff410b907f0b4e165c34c894505de4262038c12d010e047c10a8967071a257c1c182571a7208447fe821720fe084c83681f9018a22f41e58207061a08ac18782bd05860f5c842884104a2075c720909511ce05ac03887a50f550e3608f896703f204b406280dd010e0f2c10b8021042608540098c0506ea07240b9897902c2253c05b89010ad60e6c0508ef11e0e0c34187831596e20f5a12dc12d0796085c1098215066642d48389085061e0a3c0eb42598f0255ac94c88be83271e4c2be4087920a047c4888923062a09644748087253220ec44682170422084c8df838d0cfe2bec0c989091236208c602890c810f4a6441c882910821f440f98251120a021c4868c0512364cdc48b4259823e248c18a89110f021d8c4868867066209441ec883910522414043c6f70f0222ec10b8213010e2424166835b1232247c46b851f04b1021e09682170422081c1098215057a41fc808906f218a0d84728825b04564b6c01780870fbd219e3b1890d023e248c18a8911042e084c482838d10462bec484482386662a0a3b1c217042a2be218ac911042e085418a839f06ea05cc474438d8b4e085c108859729390d6e10b821306a22bea18ac3151221073e01b93948393085c109821506ee0dd43b69460823f0ac409682170b2e168c10a88a510ce047c159894d03922dd44a48629121218441c88257212d0726433811f114a0acc47882110b2e00842d18215002618a405b8909074e543208fd26110ce04b41e58353115a18dc3bf811f118a0adc46e80c50d5607d40e4838d127e1bdc45381cf0ec621dc403882324ba0d6ca2348a7825a18dc06281f5071a24fc4e48904871b04b41e58217042a30141bb8375114e25020e4c867039223bc1d389048393085c10a81c8823f0d4c2cb85a70d32085c0118211042a004c08f87bf024a07265ba838c823f219c1a985970b4e1a644568653042e168c10a81c916ea230c08f86870c5224343089148918704b410b821512ba0af483f820b84ae247a0e4c21700460844009812503921a1c10588ff11ca04547b748ad91860acc45688d291870acc4a148ad825a031410b82150566238c4bd81f5023e256c6028b7506ea25d447e81610ad6155c1d2894690cf2354452894f0566219c4be48a5842e084c1a68329064e1d9c0ed83ea90cf239c0fa886712fe04b406288ad12be229449148ad8f0604b431b83cb042e0854602837706ea25e4453c6f302c215ac9e148a591ce219c4bf812d04ae4974402881f288e0af44a24867842e008c109821500260d4c3ca8ddf07d62bec4738945120204940ec894f022a0dd419a838d1f45207647980a11191205e416950c8f9f1f3c40b890d074223ca40bc389071623a23e7c905127e0e3c477438d871a241449f839112890e363e7838d074624323e7c9230712) (ReplayFast.packedGroup 6 0x1ebc31749218c3a3d2248fc08f184209a248ed38917a9246e0a9814d1fd12466723814d1f15245e1148c8d0cee0c84354830e811b0234a46452fa23a448c7da852f223d24561148c8d03da0c5480949118f121d1a487ce3b088a419a486c76d0eca1ba2484c9091c5a11148214909886e10e471c4905835a068c0f6490392060e741cd8af4920730441d38ad4920327a44f1868513d523fe0a381ec87ef17041fb40f981f233a247ed12b087e39ca47ad0e9060a3e8a479c40b06b523c6398958691df0bf481b48eda98602ea474cca70dda170420548e7820a009a472c0ef01ce07b2471c8e311ca261408d898091cb045c08c899891c726344e28115133d237e1a4874491bb04240a3421ba77e086a46dcbe31a5e280a46ccc0906722f6a45ac5bd1b15020e01a88b50105235e5cd8a4706722e12041c03501052356182913e91a719dc16c48c5918a234c7a082752149234e13b82831df5233614088cb84fe3d62464c665060a0bb486c48c785da0be485c48c59dc6413413e90008a17142c99748c386720d145ec48c1878e03ca45fd23306ed22f60fd934a8b3b25dc2ce8f6e91772f0496b9252916f035415348b1852e097a457c0f103d922b60cd81ec914f229c4568fe309da3f12456c4d509ae3f3a453cfdd1fdd229635a9190913f07f40b983af036d21de22f845d0c0a1512433c1ed02de47ca428c5c11a7e03d4336866f0bee18a20a7c85110ce054c0a78f6c90cf38a40a88e0690a3548471a421d8b7208723e6c77d2909021e0f983970f9a021a004d1eb2661000e0048003015520de3c985292b3d20c601a80331ed920be944825f0c12026c10a804b247e488c9a4861d07764da40bf81fb1a464d122c6c6730b1920b66bb859124e5208e0829404903b007c137481784ee115a404c5bf05f22f14a2b47cf8b0216fc97b94568f7f003c00f812a8f6b227c6008a6306862e52297c52f09b2309a3d8c59f0b2618aa3d5c00d193d1e961e7878d0e020fe23ccc74f080600342c7841a8ec7158496745f78cba17da390d4d3060a4f6231ac1ab0c41165e17e814d1445123e0bf870919760de412f9239091d0fce20e86f08027004c390863507e6190c2cb85a30cbe4c04317475ba6020ee2390c7990eca1e2c10546358046004c15983c1076e168c01083f3180a085410b925903c6190c31a471f9dba3c741778f048df30c147c946eb8d661baa33cc27d20d5004e37c801b0422084c00986788df3008c096828d0d451bde7f291b51f911a8e1f082b88cf301ec12946498f26126424a81dd0afe14a420e463588c212622e9c2b3078116c60358e968b53033ca7d9263121e125a2d3c7652645167681b82f1202115b606b80268ad71e0430a839d2609155637f87468a730234a5a45358ee61da437444fb82320cfc28c813928ba0f5a1fcc5d92aed03fe07f83f8802b00542e94171802a05c20b7c01502dd138e00a885088170054ac24409802a4bd21ffc0152b2d05ee00a817a87b3005475043c7802a4d9a1dac0150c910e3600a92b286c70054951435b802a49520e0c01503810d2600a9244862b00548ed413f802a04fa013c015004d0c3e00a85a8858722dc38987b10f6a220443f86910b1622c2160cb6b1c710af60fb9276851f07943bc428989c6301a12dc37f0f7d096603682c0845716cca09420ba4ae008a103c6790a71075e2df85b0839314a454041958d5e55f20c8c08f25e1035600a828d025a03520b6d52d0f8d05ae1ea8ac880d3176c034411f867a53ba043c1f3295901c60b6932c8047008c98080708047008c10b88ef042a01c495288f30322569c08f80870259047e10b8211042a41fc0b58ffc810f095c47440238046085c10a8071254a04b40108013023e065446086a3119202dc12b80871ded065608f8217042a01c49528195122218d40f98217042a01c4952890d02ca24542cb85a3056a18ac48e81c70f0e4a8448d88410df2155441b853508d22c8a0cac0712a0e047c10b8215254a08442cb85a3032a254431a840b2a19065610882151db204b42cb85a304ae0e3c2059096823f0f541588023042e085403892a5025a008400988c1119202dc08f4023825a0f2c2d382170b2e00842d1859d0026037406281f1032206541ea92610046059405b81c9114a0d4c48489051242236415e8d5101f9072608f812c8047064406e8217042a01c495280230422008400980b7121a02847838edf024a24fc1768ec6832b00540c880dd042e085403892a50b4e08442cb80210b46167400981c90a5a02dc0ca890d014254344a98a4b1e4210242318f1e832b07240ca81910416059c2b5812d03e2031410b821500e24a941e5822b0f52075c1038839101220c4484956b07ae48f43aa830d114108ae10b8213051e24241668258839306540c880dd0042004c0e480b7051208ac12d8909051f04dc46b428980e2085c10a92a512b224342b080a11e4a254c2ad895484b706541058165039204b40c881f1018a03741e582170042084c00980b7121224540518f071de233041868314841703740108013016e08aa0e4c195032207c406e8217042a01c4952812d0042084c00982cd016e072410582070ada34e44ab82571231082e105822b04b3246409c88d6845707c409680c5042208540508ed90511082e0388217042a4a944ab813911bd)) (q (ReplayFast.packedGroup 6 0x145c9ad4bc1875e304a0acc52502b11546141855092a30bfc1808fb28e0f1c1c8b5847b1eb1118e23c8463220513862708bc0897b33dc4a884bc99ef459c8b684f11f8d33be6778fa509a643ba5e0c4e7178133be26784e91f512f66195949906292e165ec8213064d11962328b8495272a4c56b496f89b225bc8b2467d8cfa512c8fd4409a9321022676c343181d33ae1a0833f151932066408ceb08fe3c3a52ec3450676297249bc93721c911b623690fe99d7320487943db8f020f6a65ac17b04e11a3e3478f5508f6459a138c09704e1259e94f8967255a229a5c2ccb521122e12674d4791466528459e438d8c4a1e2c1c683492629338e212910e97b71e2c1148c8d04262f6a464c8c90ef128d658d8a35161933865978d1e955b2ab48f88b3e99bb001c66c4cdb808e505266cc40b0dce1c943bc4cd586d20b5a5e1c4671d05283e5078a28917b0f0445e83b895430e145e14a35873e2a82507ca35073e283a556c399072e2ab2668ce77088a44ea046c04b0119332e23c84811e3d1bd637a83c0999334c41114cc5a6d213243844cc3991a4a5a660c1a111c9292e1fc8a4a89f707dc27d4cb5a1123cd2575caeb083532c613a8e4095832b6455b839d1581026600f809911fd0e3e1c78ab687070e0c1cd8acc994702cc05a8ca2995b54a4484827329f92ad61c1839b156932ae31286230cba102c49687250bed05de1bd817711a60dda651c3d1062a009c0f6810d065d328638c86e8993f551464f8efd04e63ba264fc27904fe401234bc5c10d2d12ce00f84b2993b118c7a34c9988d244ba501cc7d14052c0e79f82752145119623f846508ee3cba57bc17524cd23fe91788fe8d2f561c34b4aeb802e1fe2214c42915ee2baa214c43508522c0a64bc03b1d81321e84e82751e6d320e21a92088d771aec2f14c8188ee11ec78b4c7fa10e3c3c13a902098f704e415e4c79879e07b200ac023002a1d1a63ad52904f653f262bcc570502315c13b90949897312c71d4c718ed61ddc32f4c6d98da111421c90f49897312c7254c6fa10a407c13b90e691131d9c4444c6d9cbe10dc7354c698b32107a633c4671e8d319613b82831dfd317e62f8e2504f638aa62fc2770502390262bd33d2011206ea86881b04f209fc80548cd9dd223347914c518b1e4afa627c4451c5d3136215842d1c71165e2cb9185088a3a622cbc42b085a3aea016c02d0b2d312e1398e7c989354748554c47a11e09cc8734c45a3c614aa620ce2f04ee391261fc42100b509ae303826a986f3bb42349052919744f4465905e98675594a8a4c279be238a41418e6c983309fc78d4c0985020a0c7864c07850643da600cc0126fd3016141905c98073bac13e9008980311d48e54bfb92ea007413e893297df38d41418dfc97cf554c5f3827d2ac12f9e76e82771de92f8e1368591080504865f181208ec31d845f3839118052f8e1cd83a7071e2faa5edc24117b52b661ca83a107462b625edc6230c4a0d244bd48c3a7b6230ca808a629187230c9eb415182a2054c7054bd98d720caa1b5c09706d52f561b282d70b3e38225e4c6b9065d2f16305830e955f1e0c36a4a11955e284408d8a36978325447f74539808e14e21bec70506f92e6e90f89d08dcf102c3734b958f161adc3bc4b8588c63d125bed2b50dd21ad41214171816605c257cc60715f12dd608488d28e131c249f44b71a4e251b48254949835625225b5d4c3017d2d4e0bb81ed02120df24a0c01712812c8e0d094c30d1a003405d46b787f2107435b838c95f30db41354ac9ab164a423b8c94f0ee2106a541c26904d6003c2c891dc95032af43188a8a94df3d5c3638f5a914b1e544524a4b8b621072511d5870d3a163c3604a0383f606e24ffc76d06d20cba4e4d297202526f643b84728e771cbc39d497fa81a07744bf49818a8613124bfd47f0b32404a4bec6230f161894396897b8d721de24bcc76d06d20caa178d02d201e0bc47b6497592ea552c21f94fe928f40ac4a38fb092ef3ac48b5843f235125d67968f37086637d24b7c4ef114d259e45384f3253d232698a86bb061d199633288c916a641824b2c9bf130a0ce44de491d923a30624b1c049269125861e983f92499246e48d8e2102a23ac22b7d3570add257e79d86c71e6d257626e84f31ea525667648ed709b63b3239dc73b0ef11b1678a86c51e31230e461895888df11bc7ec495b9d923b542368eca92b30cf45e4495792ae13bc27890f892af43cc279911292ab13b47d6495389e613c48b3495189d213ac2729172929f0fe420d494d929a3f2c70f84271fa525364a6843f084a38524a6ce1308663f0235cc6bd0d720c3a4a5c50325612526a1a80bb028e530a302c6050ef1251e17690bc928b12e48b546e18db61b843bc4943a04240a42129022858b0b140cc843f1f31250600f8146927f4d0c0d3819d11fd141e28381468e731cb439c8778927b0d5449dc6dd0dca1de249cc3a714dd142e035850a924b249449c91470d9244ea49cc6c70d9644fa49bc43721bd213eaac884e926b421c21b908c926750ec8a88e8d084a3a6200ece43126600747224933884a109c72449318c5e1bec187492f926224bc73d4931925e10b4895492f88561114739492d88161ba247ecbef11fa446a495cf5729663cca494c4992b261bc2492d0e921ca1b1487049238d52) (q (ReplayFast.packedGroup 6 0x2c9a244d26d1d1a12246fa4dcd85fa32aa6e5d55525563f7c26d8fca99573a6caa49153086645da40ec60706e2207453f495d8f16169c3a3495992b225747988f3a98e311e4233911c925b078c0f58a4a87070e0ca848ad290271b243658f648d231a4417e82e51f291a467df82e32191185630a8690843b160c918821c8b4351fc5cd43f78b4231c46e58797056a004c3118625125a32ac1fb88129b971e5c6388a21056a168432d8dcb0b8a094a6e5d3f71a36004c31785fd1b9528863599444927324e45108a1692730e6c49c4dc7879a2142638cdc70b42196c12985c5056631b43cb82b50026188c6388dc49b8f168432d82530b8a0ad40098d1b27ee18bc2fe8dc71b9735ac20b86f09b8f0acc63682b523c6371646184ad130d00b636385af005936b654683ab06822912638c97b0d721caca52832c92e30d9c19345a18f2e1684638852912e131c63cb85f30cbd25c62d3921718e255e4378434f869e2f42495c92b12e2380421d8df492e310f42238f368b4316841598c6d0f2e31c46d687b5002e358c7a4440f8832103ca2245a18f2e0ad463887ab1b590f6e37983da89f325c42d084f88a43148c2908a7a9b832f7c19c8c0e9b7b006406d94d49b6f24cc00e8277207104860908ce09b6b48fc2364949817a02ec00b89489ad712646b580d7083928861ce8a209b430dc46d04c4b98be312a000c7b3000136ce2438e88866f289c51983371449272e70d84f31d65255e4e594ed133525564ab8fa512aa3eca0b5c16b1586285c19e8ad692e343d44b88e5e9b5f02542304dad8b4e1bc490b894e99ef02540f648f191e21c941fc8cf69b571c041db4d15855a097a637c04d19bd1d8617583031f2511c63b08d1488db31bc238848308d931be87b911108d6440a623d4d721ed200e4018c4718dd11c6879847121d9326e2dc8c9b044536a673783051c1d369e6d382fb05ca389a6d3ce5b05c238f26d2d0b720420bbc87c489980da1022412c00d0839118e2dc88988697118caa890f684430d2c41282209b47368c05380a5133d368e56e80a113c53686303870a9b33445478c40cd84060332322c7970c8935c6ac98d989447535416c46598cb235c2285c72914461de224ec50b093936768018ee704fa4162133c267054d2116327884501b255ba6ccd1e3082e464c2ee832c993f1fe464f4d938c9e364a6cbcd971d5e10dc7434d97888a10e48b44d858652142c1934c499b0a31241408277212536166c2905e9b2b111471a4d9381b20a9a360c77907f21b0233cceef0cf24032623c27b05023fea60cc6111539200e623902a8a83200c2a08c19205536461f283e315f24f3ca5891d50ef20c945cd4c09811e02fa401c5411812200a362c6c51e39363e2e087b10d3936360478d8b853652ea6c2d00504f640c26c0c6b3194d35ee73487131cd935e6086837a8cb3196481882f720c123d647a901e9ae340948708301221935bea6a82da8c031e546ef45419e1a407c14190e68923180422f8541092207b26b5c3d909292d0623d91268def1bdc7e34b2b85da430237bd03f05da4332272d1b50dee139459546f7a36a2d0437b4d699f8e3f6c26a8fe489c3138425e4d0984fe3d8a602cf57180a46a2643d50f22892bfe22084351e6e410c141917495eb3cb413a909a884310ac2108c8693eb167c68448cd93ea2bd48ec8c109197448421a91c29123232c57f88cc8987130c4484d67807e092445b49f5a76a2bd228fc9f5131a147c4fd4891912245c42408f349ac7197c90b94c49a43348481e4d61894212bc4f64d5b89a213ac7ba4d579aae46842698ff29aaf13442758fde9aab0ed41534c7b984a29cc63d8bfc98d714646354d53a0aa3ddc26f906095ff0a1457f481b9db2206a1b6c36d0771326664c8f26993b046c08c8a18966b0c641b381ec8b3b46c41418f6484b7096c2ce4aa988f63272481c90316b62cd41cf8aa89aa32dd48194d499a923cd40c68ec89a93063c0c48fc89a8704748f5482f83c220ba69ec4970f8e191c7184d2d85b6529c8c74c13a9aa009a4b7cc130c59259e88b82ef2175229e4b388a709e225ba5c9c7930f1a1a6a4add1cf172634b42358f1288eb3ebc81482ed217511be4ad846f08ea121c7e146298b821aa439286289a77180422d4d39a416167c1164c79821a042463c82d69a6718042304bb18f121ba2302d4a72b0d18063008604858713c416144c78a6e131a4e1cbb1095e12844e14bb1938e128c5d84ba5974a2eaa698c4211fa534be1a294a097470e9c1cd8ba29a5b473c7874d13807a344a695c789125925ee1e8897a9a4f3d540c48fe49a470afc3bc4d1f8a6e474a68cd1691fce13cc8d54c97806e325a689c03500723b22138c17304e1343e5188b5d0a322d5a686c4d52331342e2d9942a99b31e2466c4af5959e2bd41c38ad49a13164c3144c138b821cc4354862a96eb2dd417f82e71f392dd686282ed1f7520be0ed81b68ad74f94417402d89be00b22a9c5530ad51fbe37d87ee95b307dc6094ab5a95e4eaa551cab515452ab656c8aac956b0e5455a495389d6254a4bfc1e916e90a8e151897e902f16e440b4cd58cf63352682c13d25cd1d8e3c6876299ff14dc2c88461003e164c2654cfb86ca164c2c894d104dd33de3128623056a004c1874cc38452330a580c1f1160103f61e480fc9827) (ReplayFast.packedGroup 6 0x2d0c5fe8c2916e6501c5f645d58baa4ffa781c5050a553c06aa6893a9c6b300c2238b6c905f20bc4e8882f269531a618c836f03d930f671a8caa954b162461e86111871156e555855b16ad2a8e3598de88777525459d438f8196033c63483ba837706ec8e6912c87132a8c1c48aa5071d322e2808c8a9b4319dc6d08778967f4e9c59f4efda77210a277dc7690ede1d1a677c7590d9d1c4667787108f771c043dd4ef987f2107220fc2cd26c2107a5e9c78d0e8e181c3808bd28da717a43694907920e48325b3c87d08ad2c6ea3d8b6716353bde6bb891f0b3e31e277ad44322e91c8639090dd20d60bb47fa4ef3842601b40134ef1a116409c13b91109ddb43cc54a8fac9dd317143d04ddb850a38aa489cb6d00b610fc601401d91fa007413c897486df025c1b789131add35462e39338980309cc140909e9713376c17383011cb528d65568a3496572cac8174b7596ea396421b8e5296eb111421c90ce958345d42228e8c946b2b0451a4b2985620f021e1cb7507863542552cb2907162a923facc0117120c043fa4ee799660a9c6c994ce980330049b146298eda1d94314438987120e3a771cc031dbf2db421988c49dbb32cc12945af8b6616bc2d6906a9bdf18b49fe8dee858716d41614c65850a3baa601d159180631948ac4ed9a9920f5a726c2771e05038e0e880e2999709dc8484b4199962d025e1c4791c052e8e5e18e8c96832d0479444b389661aea560cba31581234e72688d28d1b02f4023868c972f1aa45cb4ed7833a049275cc08b01b5330eaa3902e9823562c36040898d7a0222532cfd7142d294e5298a6497d713648774bcb9986090a5cfc1f9251e038a597cb9f056d2aa689f913309be3ee2266c4cd182111a6554846894b72cbc52d91bf079e19da075d40101d61b7c36c86a891b32f2c46c4b2fa68223ba270c51309c1139628984e495b30d1456c4a2197d62cba301c3af2515150e325854284cf1e4c51040d181a2099a151c1e305450a9630182a491cf085c4734cdd8f12337235bc7670d6d328e0fd8ca2922b084c48a4917842e245a00ac789002915be198856e9d6b362c40e4eada12209d478f4a5b91de296c8df4bcb868a2f2a0c7ccf7031e06347624ea19da23d8426f8f4e9d3754fc715421b806a086a565c23d054d0e261d08aa307122b2a74cc2471b260ae26bccd8b0ef12fae1ca838907462faa6b0c2d91af20b5a6a1c4fd12e533de7d190e303163c325c2c101170933468e490f887070e0ca854c7796622a9ca858b4b145605645a14bb5814626c258ac5ff269a4bca40ec81d0ef12c4e6a18d9290b325444a08858944717fc979947f14464d32086c2d905ae04349464b1184964982586c23905710e3e5518b8f071e2c320dec78d0ac206f255dc0a1161d29a655d8b11176e2e9c5cc8bb50f0e29a2585c0a513310a96152947e92a331dc67b885881ff2c2c5898b0f16222c5407f8b0891eb08e48f148ef91ea33444a888ef1edd254617b82f51ef923d647a8951205a0c0c7b64cd185f20bcc17d8fbe97eb2fd475c4c55a90e094a348c69129952e7e55b834514252b465cf834514912a6ea6a82d491ab2354568948b1eed2a4e7678f5b09be3d32535ce9519a1287654982b6873f2a6c50e839f14d5308e24a84970ed23582251cc23095e128c62a4c23987612a46114d5b9ab6416c2698f7c9d2f07ac3bb84989d2b11042218e7a91ab3ee446a90309d17126424b864b0839272666a94bf13913a269e481b893db27e425289ec83333e6422281989d0b134c27591368a7f14fc1aa4e81834e06749174d31886e34c22a6c0112881075e2a681d7208e16bc82149f18956127c25689f09cef0c6c1b487789ce715b424d4e719f6a0c148944a47948e0ada72ac6ab026e5122726c3cf05a939267e582ed219d391e2ec93b89c8b1e349674e438b62343271ac305129910962128e549c2b385421b84391d7935860ee857c98d735844fc84a31885263e2928c6a8a2f145c4c742eba03240cc17590689a4715c46914e2f806200ec7034e27835247e25f4ccb323fe4f4256acb9917d20e2c56a4e2589fa13226cbd3dd17920d5257ec1e303ba06da4ecc7bf02560c54082832e93ab2764484437393aa365a147c31906360dcc14781ec95272bf45494e159d1e11148bb456d81a615b26e8c49b01a6216253fd4d514fd1aeeaa18cc68a87104435d44b3898a4a442598542925b3744286410f840e24b4525853b021d276618082ff28e12756221843508823a2a4cfc9d9133e0e144ea4e0baa6611146e54469a2ae11a479b41698ba205a2523c5170a4a291a6f7c3490e91378e58c8a5b0cf6314a1b9c1ed06e635ba6eec315065d209e37f88269b9f06247ae454d83ae16f42d9917681ff153407f4d0d8a521062266d5751a190a2626682889a1b458426b9176982346bc8b784db23352fd6aa08e8509ae3a3a438d56d18220e045fa44cd899a21c42768dce90e31334686916c899f1d9c6ee428990e20a248b984cf233937763b687731191376e71e82eb1c4d375e7bc830320d1375626294a716b1374e6e9882b9baa0bac4154dd5a1b20b9c8304dd3a27e430c17790309ba31db43b98775119131de2fe8c7698f331e416c4dcf89ae45725cbc3f9061d290e15b8a43068a2e5a346c1a511d906b60d681a30d190cde19b83350686)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x133e4a089a0845b1b7429541c98b8224c4605416b8f2e0ad4009816b0392189439e86230dcd07260b581c925ca346c3cb857f03ba536c2b485370f4637520e4cd1b03924b9477e837282d70ad43cb94db017a2a1c2bf81dd24a2133c9fb8d1b25ca4c0c517842906e6375438b80630a9a1264128807b045a01048ff88b9011a368c72d86c5086a05aa72dc4ad13f5375621492ff06e5133e54387970afe077c15a80130c4a188c39584cf0bed06b63d581ad017937466e88cc6926317ec4984dad803e003c13188b69afb0ae41f082529af306c492f4d55808a507a676d0db1aaa43443a7804519d9355621b90da9a4f1e741944d0da89e289267ac6b5176109662f0806d04b210723a3c24d0e8d33b62228e5a8e8f092c3a34ceb9a520fda457d3930e864c9a3f0c0e9115d161e96f85510fc2161ca014533856a14ca658ccb11d7a3a3c21d8eb2996332c421e843f235532c68bb844722d9327e3bc8c0b265207023b0c761299a3eca64bcdad192e33ac6764c97856e0d145cc4a678ece299a600c7992b260fda235c46b22592ffe5ff943505b52ffe74481be904b100c3a7858f1049237e4eb84b117fd21962cc85912652237a235c0ad18022194139828108d6429a11dc23b057131de15c8c3f853a094a603c211057209146aa4be3991607b25e9c1cd06a92ef64868744893b079c24e4bb5976a2d0a596cb170962269a4afd3b91db905ae0b585111186029c4af4b2984ea42321d6c3ad0d961b248344aaba5220a22553c84505710a3e1478c78953748e49b48bbc9407193c15c450b8a161a6a4ffd4fb132f4bec63645a58b4a0ad44cb84ad154d169655584ab154d14e649591c10b4a09fc13c8539088e40224eacc9f112125468108c071e1d24f6a4c83290ce60c3a497d2f11af108362f8820c918b3b0c76a82771d8122fe6898c96857b0cfc15e488f987e2312299cb3b056a14cc592448389064692242c339067e2e02241c483290245aa241c48509063d62437c56326bd208624a849b03ce25423d2c779063656323a3c24507ed1cbe2828f068df7047c41094468a8f07642a3467d8a860e3230cc88f1d491696a7a91c08a733a6c13f8cb088a7114c40d837519c1146e980812885af146c980851b055618642d282d706a20ac402985390e1e07ec07980c9049631f437286dd0cfa3ad4229467d9bc60dd4382461980a6146c0d9819f00a6146c0d982d70dca4b3a2d2d3c700a514e6029851b03f6039c8f68d7c85af0ad416b862d2602146a16bc51b00a60b5c0fd80f301921694574930124ea11749e38f490a71169616b851b05620d540298247036653c498092cf0ece0cbc082933f098614e64858e148a3704a402944bb84da09a4303938a883f181c13642d780a614e416b8023008e23943d68619016604fc29542d79b06014a0ddc1bb26aa349a0ddcfb91e46062c89c408d9856149c539405380a6023407fc51316a9023620f8053011a0aac158824b056a2d5472294fb01fe1cacaa687af127622541aa40ffa9f61d8ca8280c908ba032c722854b0f1a2d545f0824705621d1c5e987010df6206c0dd8351106e343416b8f7301fd06ee1aa8c7703760b347a491fb0f3221ba20fc08d05620aac0298c7d29e2080c5aa8e4526025414a7d83b70196107ca8987a50835107e39782b50b22531c2d0873b12761bd418d835480a70234158805317c228d4a948be1146a53ec3cc892e80a7023415582470562092c02994f1117a107c06780cb0e1e3434378441f80a60f0450182b529e222f406780cb07821c3c3c988370ac634346ea819587263a42029c3b929e20d544ff820b117a033c06581dd032a014c46082cf083e1bc20ddc52b150e4ba425d419586aa0f0450194f1117a033c2b18195063604443cc94f1117a033c437852b0a350656a7888bd01920ee44ff8be3248102360469301011a092c1588247055606540dd835125f616940b993810e0916960fd80e70b4a4bec12d81bb004602cc05a88e51dee308409f867c8e0b54a46568ce08cfb1c3c1f88513195a03fa2d2ca9b18f205cc3828ef706f506ee01180e7056a02cc05a81fb06aa0c54482934b0b4a3c348fd8d6f114e167c59681bb1e09169678685a51add065607382ab0562023405980b503f622f433e8351117e065410b94d5027e3c1c37841958cfa065457c9423127a14f245fc0e7016a07ec45f81950b4a31e245fccf51aed06561dc8195117d19f607388bd016602d41aa8315041606563b2925a811b2ca40ca808d06a20aaca1c82d301de039c3c482b516aa1d8c41b86dd028e2394a6181811a661c047458f01122102360ca8b2904960ac412380e701de0d5478a8c69063223947228763011a19f473889d52a5139c615a82b714d2372c65685e9162d2cd6738902e832b2ca459a82b106a20edc07380ef1e220d9c63c88e5032a0b4c29488dc9e230edc1698f1100960edc3808789106e3be43784b3596520ac412380e701de0edc1aa8b351e2b14fc5aa4f11a7663c42789c08f26613c4605f808f24b13c361978767259d2ca659492fb056228d4a944be183f62f8228dc51b06e53656a9194f305063652785c7cd1e131d64a494e9396da111460140c18bb20302225ce93088a112a749d187085a3af228dc7990a1e2a1c74944bb856a12ec28d86269e0f01ac0a34f05985a) (ReplayFast.packedGroup 6 0x1cc3e487b701c64bf20abc4a702ad07c65c9857c83d31d4438d41e583c225c20efcda3176a16920dbc9fd13f2183c4f140f7875a173c81240eb81d650c452a833b075503ae6e08a8c810b001439e80ea800b02143a780048157226c8314085810a00143bb876b25ca197a042c005008a012c923937a810323645298a8480bb07c4a2f8a6480ab018c5dc40078b7e00dc10f84870fc621f451b93e6800b06dc30f8ca9049a001c002849719ad001e0db861f1952093468e8c8d000e33f4a1282511abe35d418682e100aa378414183d1161101560db861f195232340038cfd04a235d402a94251abe0c3412682091a3a0b842c087df0fd601746d880630fce1ecc01b81e903be0f4c2d08d47010209d423d80ab01ba2ee2003c61f00aa06dc654824d1a3a08240f483cf03be0f4c1e680070b4202146a382f9010209d423d9211043637640c1922a800f082401b809d0c3e01540db8ca9049a3474642837f191a1d746f08391050650746f2942d1abe0bb407b87f30f9e326c90892d50fbe001c6ec877f1016157c3348d7524fe0c3445182330596083c31b866726e1015602a81b78872082202ac4711a4a015430f8085995209446ba405584f20cc4a05847104120f3c0ef81e5079a187c6c48d471a3a09cc01e821f0fbe1f9c405884b05924e8c6e4808513ee027402a8dd926f2351439e8cfd036e137446642c985e6351c1988c8d1abe161418683590b160b2230fc437041109e6104824d04f210dc65442798412092c13c843f1ae909e610484711a4a092c126861f087e36246a38279010a335c24b8c8d079e0f446c48a3d1a8d187e6928c8d079e0f441e6861f087e36246a38d750a224de49cb942d147b33f46af814d061a293230fcc8d079e0f441e68c951926323c2889379285a32441868359163911c6104843704120f3c1e68d891bc20e442db8afd1a3a00f4140821f0fc621f451e861f0e1a11c251ecde104121d742438a3c95fb08241269420947b125c0024a37890e12c49104a258b8223a41b18c0a93a313f4a0b427b84f60a041398f8e84f73dec13d8f6890bf217ca8f47138b3e118223ec71308fa30ea0c5c9d1031a062c79349d19b9e45024a9c4bd12a6138427791a6800f0824274800691171114440c4391e6d1c16a9584450e091c0e08e8703251121ae02480be905f2bf4417485f90be0a04665485f9ffe09ec817449d9bda376c71d426b84be274413594b1093a1de2406ca3d146e095c51247518ea233ba3f2c35119aa24ea331d29d1bd1185624083ef87de34a477543ef81a211f47ae83ef1ea214b667f880d001e004469c43ef87de23447b243efa78e3b4c01c847d1eba16e410c80d10c1a0c1430a84df0a5a0474601886b0fce1f943de888124062da4a9740d187de4bec0684615860a16d433184df03a6217c42b87e91116185443540d18902319a010c02101a11e3e0f1878e96a70f3c5a9468d892e1a3220fc41f25d531363c68c4c893b1dcc24e48bf87fa22fa04bc2b5012d02de02380b7115b069424b88ac93b3370c6cb44918ee612423bac3d91ad51ade3ba86b68f871f0c4ec4177879e05da0b8c1fb02e1085610a8cb491e31e2c4784a0f89ca35a249cc1e31a7913fe49c8a0e83d7190c3cb8495093652240ee81eb01a64a14ac58d3309fe4fca627c793040653aa626c6ff29bd26264d0826c83e307bc0f881f313110b061608c4d189d17fe2ff90fd085a39aa2ffc42b088a3982191cea10646388c26c8f528647135c2788ecc84e3135c70c418f8b860dca04bcd11055617fc1918d4d0b8651fc9ea933b04e254142ff826d012e349415887e127a60f0451a884e8313063c67b8f1703123eb25d8d32504a50c8e722933b0bfe51fc7808f0504da1d0c58a80972a0a0f443f08251028a0c8c5d8852a9e0b17fc136801f0e862c543d882d884e317fc31682ab267609c413687bf261116862ff8d250b413c062e087a09dfb4f849304ead9bc618b2661cead198610dc3284ead9d5a551c139827f086e3bfa756d55b086e3ab20eac77f03a91946775900904f2556a2fcc5f90ca12ca659490289c3f0dfc0df89028e0b387c21b8e12830b0ee438241438bde119c0a1818523be12c49094ef7888611047354ee79f6a3a5e21b8fba8baf163c32584950932077412885d70bba3a5c2cd87930ef21ba42be87270d3d3b5e18291769dab1e343d7857c8baf192c931849923d6077476a92850bad3b563258495082214aa760d2810be6182a711ce2328e11f4e3e993211019388e76093331c453b062228ff29d7b159c1e04de3a60202f26ddc2e119d93386294957a8c3318648cd843322f519f615a80130cf933468598f6504ea41a2645c1e303ba06e248bd20d122e478a5c7c1292602341a338c6711915019e6598d9300ce3b9a26dc4db19a2444a26dcb8f220e136c8794b8fa392135c87744978ed6077c09481b10af90e466dd8de0829328840a4870d19c20e441ce8b8e86eb05cc6f18374854b125415284969d670a5c1294ceb99d6094a5cdd16322f2137c7e6478f83c207945cd410382063b5a100c78f04013a6e73782ef1c9d080610083ea851f19dc1474e918cae40a2744c1ef03e628a2738c3c9078a2c7a609c21727ca026c6094e5b99f223ba45cc8ef12e629a20eac6370c220752068c30f076a0342373c7411761)) (q (ReplayFast.packedGroup 6 0x19cc2e3830f0e521cd401083b10e820ae41b1959510c90086044802092fb0a6413449538ce6085c270832d06c62b2a49dc70512120bfca94493181ce05c2436c2b500260d8a096c28d025a0ed23ecc29b29611f5e1da831386c60ae202cc05906251ea602c886c81fb016407e467580b21f5a2a2c0590fb114de02c87a889c31cd439485a0897b239c5ec42cb8f122ef20f5c061177106b629b81eb198d061627084bd12a60b2c7f2412f8cb6189415a80130bfa1ce4205872d119225f43a1812f149a06142a281d9261906162fe8461002e2a12097c7390e8617f40c286750d76126c0f1812f1b5d061615a80130bfa18943968743119252242594179856a004c0bc81ad030a1a4c311880b8e4a28923c8c2490de106b60bc81850f221b6c35486e30b820ad4009869306c624ea0c2c80b02f334d432d8791056a06140bc8677286a06b41a888d2835b1ba435a82d8830b0ab43c882b5048e1eac5be4179856a1eac0bc8185176624341a882ad056a50d441b8567028e06b20c2c2b50cb624c40c280bc9263003406b8cf3093106165d981852602346a0c2c2b50cb6243412882ad26760acc3a38013126218940c28709279a19225d9c747056a17dc05e8bb3195e094a5d9c6dd0a790a3e147825a915b526c3f9940083731cf43f9930282eb158c0ba81ff037121ce030805f1159162e29d858a8dd714a43c986ea86271ea4439831317652ba6067817115d10c76192831d07ed2e469a589f6955339b42408df090e30b5c7428aa8870f21c45cc8b91070e2eea407c6f1032a340c3a74195832a1bc2115c6c7101e08aa5cbc76f057e12625c1cb83082e1dac0b99268972b388c67684d305da416a217cfc1085e3f2a5c1c5b108312e060d9926096e70d4c30049bb96b226ec2568b7296b30aac5ac4b778c0e1fca522cb7714aa0ccc5224b77867e0ce45c14b6b86762b725b4c5a10dfe253a5acc2b516ee12ac5b948f5866223d407547a586ca1e9259fc01305720ed46ae4acb853e0ae23a2c74d1b561d12206c87d081927b64bd88d28df3231413e82831ed1193632682b885e30bc437c8e2305da33b237cc2ef0df119363268aca82af055c4f64361a47a0d840b28aee84e349ac71182711c392c8e08a82d68fcb175c9dc88468953267456d84a915c1001600287e4944b0014512426b800a09aa338c0050ce1133e00284ce8133001404c4b21800a3b5233ec0050cf92c760028e80835b00140d649a1800a2682584c0051645142e002850a95fb001464f4ac9800a390a3f0c0050fc12a860028d90925f0014497482f800a20ba029c00500a520860028820939300144e447a5800a1e92542c0051df129fe0028c68851f0014147436f800a0dba532c0051b41294e0028e7694a300145cb4a4d800a304234bc0050d2d25f6002897c929300144a44a4b800a3ad242cc00510b12076002881c94470014511410f800a043a51ec0051c4d28de0028d22835300140d44a0f800a29fa503c00516b123c600288f0920b001448248ed800a23b2248c00509211b0600286c093fb001456449f7800a35ba4c4c0051a6525c600294d482e300140b84629800a18a24b7c0052431253e0028d3a8c0b0014302493f800a25ba1c6c00507191ce6002873891930014464493b800a336247fc00511fd248e0028a4a922f0014660473b800a1cea479c00516d52396002893e8ee300143b848d9800a2e52466c005129d1b8600286e09147001449d489b800a23ca433c0051245214600288e490670014433480b800a21422d8c0050b610fe600283f88bef00142fb47f3800a302a354c0050d510976002825c8f5f00143d747c9800a20ca3dbc005140d1de6002918e8eef0014ac3476b800a55e23aec00520251d46002907a8cef001433b4669800a4d0a333c0052551187e002922e86b700141ad45cf800a47b22d0c0050ef107b600281ec899b13344538bb9088a2fd22c5c00517c5161e5078711029a3a8a165c4ef0595161651985e91461160617082f91f3913b617d8e22892f0014696801f1b790b261d0811b0591121608692a4815f07dc05744719976071c93a85a515422cfa1fac1ef28b50f4e5f78eb0879f0ac41a9834d079e0f4c5c0930107ea2b121e9d30107a629041a9834d079e28641fac3a102520cec1e843d3869a0d4c1e783f5056e4c041e98ae287eb0fd45d5834d06a60f3c98083d3092d0fd624283f508e1125e2428ae107ea2ae2242c1f503de4c044ce4471952227021fac6ab026e0d341a983cf0f0650449808add07a704a41d0811507a30f8416b43cf96922c845158b4b161e26b409b86ab0f0607d4a088b428393001465381c907e905a62d98168879b07cc53143ad94820ccc5284391890a214a1acc4b1094a278219dc183067629cc64e8a408677045408b8ba6861b2ee473742cf80220b3c5ec42df89ce13a471142a5a68a097c15242d79f760b2616484451c210b2674b8fb5059210ac6aa8fb6859713b471142c985ae3ef416484811d8e03b416542c985920b2e1658e1085933b9c16b8fbd01da3eec76385ad0cae09349be8f6f04a2388c164858685af0b2c70895571dcd0b2e2228fba85931b1c7d14279922e4f42119c00505ad086e10d8233206e0a0c8a4423384fe0a14835421b9dde3d9c1408f2a841f00144c4420985e60b7c17a8f6a81c7) (ReplayFast.packedGroup 6 0x3142018c037006200f46f6416f82de0a846d4416f9c5245f47034141808e173c779406d8096024403685e10426488c05d893102de03bc1c782ab122904d60c4800a8267005c41a412396a228b41a28b32823f0ccc51340e39a521d1a06fc7270e66168202cc00b1456298c3c083cd0c220e9c06f929910761fec1438255111a1c3402c936f19720f0452f8cbb14ed037e38686530c5a28ac308800b074e037c4c580bd01420f0479440df8e1a194c3168a2b0c22002c5319299107622341d380590e4619fc52083c105f6439c04fc251046501662ae8a7280170abc5698a19035a002c56f8ad915b9002e0a08797023e2b1435f82b5133a06b41578ad31432129c56d86430b421bcc1a2878503ee0a4c420852701c620f43e294e900664bf409a81330396037c44b8839078a23dc47d82ad0b4a2ac404f800b0f3e478402c875f0c7218ec36a86d10bce1f743418681024501664008059114105061578ad3035a28641a2878503ee0a4c41e88970a4e047c56286bf11f22b8425886d3133a2bb433f8203019e23ac1199505241a05045028971004e012c63642af88920acc25b411f943206b419e811f15c2149c35585e9155e22744218b8715a62a44224411f835a04dc1e482b5133a047c0fa86fb0f820aec400842d0eaa1e143be8ad315ca0abc55885a5018a098429b825504ae058492c8acc885b06b415a899d0a4e4be41598ad2882b138c31186250b36202c69541ad95c610b415a899d035a129c56d41ad835a1e4c47c928503ba1e8c90b85fd11d209449728372835b0ad44ce84a715b6190c20a8793242e06b436c87db0d5218ba0d6c79314320ad44ce80730a52129c56d921725ca05e43218add082a194c47c844d098216ac2e280d7098e10741f994891faa2dc40d6824904a22ee47c18d131b9625cc115c5d10455131e006801923f239cc4fe93b92a65035e24c80d70c91130690b88f90c5e167c2fe8774889b0ad44ce84a715b6346c90b4415856a26743c988f9089a14a456e84a715b6190c90b86230c4a4b9444d840b0f5e17dca4488270e4a1054266444d94322b7429188f9089a190c3208a5911a23752226cdb90c46189466e442d95c62864570844d15a607dc26084c706620d445c38ac5107a04dc3e2886306ba2b7c28e92ed085a0572263c4ed0a160aec50c8ae1089a2b4c2638ac506721482263c4f504061e4c07d8afb027a32cc2528adb28d215f426382490329142e50c8ae1089a2b4c285833f1571142e570850b06ba2b7c290ca1915c2113456981f7170e20f43e281390a3a057403789ff15d9142e50c844d15a60cc41a88b87158a20f440f8abf09db0d7456f41e98efe113c44b81e90d9e22ac3af94f8889f1dfc44288a9089d056e3c2852702b5132626491e32471115e8fc8bb8839f121c01b85b70fce1f8c3d9884b10fa073c449855d08ad136602f80611479135e00b889888df492c43b445b80ca3ae222ac455087a10ec75d4455a2ea111c74643b59c0637b41408df2816f4d1c0f58bb900be02da1b7c8ef0f6a1504587408d8a420232017c02f2a350c66482927c83a700e40e9430789ae136471141d3916a1f9c3de87df10ae0c1418381d30aae480a189ca3518a60522184d347007e27349db84550c3d0a8617c84ec841f121c3d341c78fb21de400f897d12e10226047931a804b0ac4010867304a2009415083550632092c0e380ef01ce02244b889f7269646dc65687530e09071e15086731ada0a8415581c706aa0c649948203041d071e15082ab04960d5418d802504a20ad41988021057619fc40d83130b221e34a7d81c72602531c22d85a50ea604a42d0846f1d121c04184431385424ce2184c38306110a8601086730db61e2410bc351042d009601086731aa21e2436d8025042f0b64086801f1495022607780e706de2142012c3511aa100863a087350aee1d0439a92cf0e7e008401287410e6a1ca433983130b924774008946b0b924774008858d001e19cc9e48217048a092c3a391e30572301ca0b896101124d14150887717890c4e3a093010626497c1db431386260ec439f80210e82378c26180250e6a1ca433982170f6a1a543eb959486271cfc01087411bc64c0433f84c307620d941bf82bb00ba0c245f3825112250c262d28a2b161e2cc408a8ed90611009639f867305b2004411380250e6a1d0496740258ce64f246f1874105b2007c91c8021062626f49ce83b106ca2a6c39a87292602009427087f30a16223c2f140258ce64f246f1874105b2007c91c8021062626f49ce83b106ca2a6c98083b5004a1a542f184a980b610dc60143b58ce64f246f1874105b2007c91c8021062626f49ce83b106ca2a6c8e89301042e0ae41da86950bc612a419d835514761be47d845e38a2216945988b47161e021c5a1450b8a061b02189d39d07621d0439a8729042e15f418981dd14061cd439484e10fe6142c281849a8627190c3ed8afc804319cc010831305b50d8e50f8a170682284a010c0210627004443c40218ce60b6401083b106ca171c33993c90e821cd4394821706260d8c15c80891b2604b418795950c161b5c43b43638b8e1d0439a87290ce6085c1b1959510ca25ea189c3b1062500861d885c700420c4e18b8321063e254a010c3b10b8e1cd43948673042e008451283f90d7a0c4c2f14a25842e))) (q (q (ReplayFast.packedGroup 6 0xe4cace959287274ccc675433b96da2f9c0a684a286470cec15743078e6e23440a18529266624341e287370a521d3c00884030b264a4446887930dd21ad4486853507264ccc97d8d29278e050c97295830ea6138c3a286190eaa29045d38baf064609c42ae830700e6342a3aac8d31ee51d4e8249057086638ca3a2c2831e7a3d442198dfa8e6f2344376473596622d2c5a28b4315b228aa24ec3ad264d0ed61da849d050609fc73e41778e0225ec0bb4731a5e61fe458a8701003e27b2206c40d0fc513a620284e9055d1c8e17c82f31d2d022617e82fb1ef5009e01f80891b7e21cc01343ad803a39121a0cc151a5e29241a08a988723214c1c883ac8df7287c19f8ad68df31ddc69f46cf8f262ea2317c2e51db512e63cd8205258215f2018c94509723f342759178805700a401593c70c5d00ae01885eb1c5a00ac770468182524c0407a40298c5e00a434080cf025207ec3db46818c5e00a4340462f917e00cc99991b28c571d141e044778b8e19cc43640339a263b840198f70886b0cec16b412f8bfa18bc097862a8427101473682190502165472e82130d9e383c21a86d51cbe11dc27487ce8dab012c9a444359cda08642ca82811cba023c20280e701de0aac6bb878f086a166472f804b122a094a367c2190b2a39b41408e5d0c73023c66d42138426393c17684799b060aba23bce5f08f211dc73444799cbe11e423d8df088f3397c31c84791cd918e631c88af0c5a39741fb82731ae638fa360ce31131236bc4a081ec8d4b1ad4204435986b2307c25389e68c0f2d2415a89ac83971d4c0e542db8c0e0b6a0b2c16517411a0e58d90408ca3556c328827304fe3bfa013c0232536023c0cd81a511ce009c48f82990b9d1a062a6812a8a8b0b5c95e82f905c64042299cc870a62342483345318502319227ac67300421a7a107c283041d0f262a2880704c1006e006801b00320b4c46043a78e4a0e9a100c1bf1cf2002a052c201014a345c31c9301003a1d0c01187370e561cf422b83730de20fe429891f924c213d431283c88a6356448fc8bb907e5029629985308147028c05285a48a6318e400e82010e86008c29884151b8914c631c82010e6e1cf42989591147514c600e863904021d0c39e92e50d0223bc29884b112c91a0615c824d1dd2019c37845338e864982100c74324c2007410086390f6a12b44e942018e7a33d200ec73d0e6e1cac31c874304021a0429987af0d0600722e8c8db0956230a00ec2b527fa4b9404b93991a6e4c9400686a50ba21afc6748a8500391a9651d959107e51a0e2e2853384062d5439e8743037a1a043d78201056a18e4299852b0a061afc410842d885a236a299d2e5012e1d0c2998cc301da32b2340c2b50c724c043a182010e7a14d4a4b85c502521ed447782b709562b42324c14d101919160058b0b0b4918ee0948f8d055d18e6972874324c24c0439e81bd0e6e1caca888c6d0c6a0fe49dd93b925fe15cc2818b210d52190c249862b2922171445c4635880a320c22090f48c43544497f8c6c8a671cf43a185350f5e1acc3c4872b2b2a14cc10181bd10b24b94931876b2a2114ce39e87430a6a1ebc35987890e56565410085330e861cf410181bd10b2498ca3145e78ea604a415740bf817e250447945e3972e248a2e8c62d0d6a24fc67a42f785ee0bd47114405a41e101488584071ccd16ae7768a9517d5162e74d8e28833b06740d381ec8aaf00f47174549807600e49d6454794760d54157453b957a04a416b453797ce128c15082fd20d5128e37c88c51ef609d47c7444b953201cc50441b7820a4cfa0abd333028623443a7819508064b9422580110b22164c2cb9291099614040ab959d19c2313425181b70d0a14dc25684ab141114de4808527896230e20dbc1b70a4312c42568c288947128c48084b11875128e25684ab1415055e00892910a02132c007845f19c23134290815713e61a142518a0b095627aa290c0110996169c32294c10a4215cc2c545218a8e4c32285c0b3062a25ba278c5a106d21de2183c307234213c47ef428f851e23ba271d17f233e10cc75444c7922e06ac476414389c6050c999839325ca131a27aca850a0617dc3d88a5089db0bfc1808e2289c713f441242c38466094a0a1c74f001a100c2c7841d09fa34a49e3933325f646cc1c988d109c60b0c694839326661d3c00684030b1e107427e84e30a061e64245800f0b564f1c97d91b309da18547a88ea705060d7c0a190a92316097c14d8a3689db122c2228dfb0506050c74e848d146d138e719844520ad0b0e2718f511fbe466c75391a10506038418282c289c7111432b8dfb1d4a3aac141848108c5074e7548e211d7e074c75b44c7a33e1114754413592b604d2260c2fb1b7512de3c6862c889b1f0c1aa4449809633ca216c4a501010f264c384b111b502e605c8621116d0f1640786f1032a1d3c2018cff0a7600442c98548871f3d24005431d863a2f2a16dc37104dd0abe16d8fa5078a383c1c782ae878b11147d742af9f5e111470782af02163b121d3c7310b410e3eaab8fa505b710dc7d742af9f5e3ec42d68657090234a47b6883105061a942a8896b0be23e9c7c38d1516910a1e1b282f0825f1974097421386ca38240478bd50b3e25f416d93c913ee004409e88510c69072e0948e22835b1a2c711418989c2) (ReplayFast.packedGroup 6 0x1b9c00a40298852544437880f128d21f1c3b982490c8e01dc12682b101da0a9444784fb04ce24e43f08769268a00a4360809511ba158c22986f5109d00a6378824d0bda2dc407682a5111e10a4a8880e901e251a43e38773049201e415884fb0052087c3f387b30fbe216c29a82b5014603743528237065204ac03e845919f215a41ab8183015250fc55a820d05f23b0a27dcc450a2112460529326885b1bc4a8884290492311415a842c87df233c46143dd849a1bc21e8c4af13a50eee1cc8679050639321d4c54d17722c749a7417b82f62d4c47f4399a3620e64215918887330ea40a18398842b0aac10a87e0875345e421b91b0873346b422091b0826b06fc09a43678e7a391219ec4a114850c463c4872d07f25644659841d277200345d8430d882e10642cd8de6859f0ac451d4019803206042d8429f87de3d8a0bfcbc31be9028e0518b5d146205fc0c18b57053e2cec58b874509f505fe0bf8b3b053f2d2415884ad136505fe0bf8a31067e2c5a0bfca3101462d7409c817f16ca1e045ab8d0f0156046458b417fa6021692061c1ff0325028e51880a301864c0414f852902fe2d5c5b28b630d0a1df429180dd03ea01cc1678b25162e1a6c08c83431c460d349f6830c859f0cf472a429fa4a2030e59d80a326022d945ab80c307322c5a061c0a326022d943c081f707ba20f441d8897111a030c14f82cf16c61e4c4378b610e3a1a2c58b42cf868a1f342928f08853f030c051930116ca1e040fb83dd1076223441e88970a2614a45b183451e15030e051930116ca15645a440a38146030c1dd83c10a75030e06185a501462d9458b83a507c214ea061c5a5162e04540518b65074a08143cd9261077e030c59283350bcd030e58b86bf028a478c90682cf04520aec27883670c660a7c0f68b0701860a54133880516c620641a183a882ff0ac44d940a3962e169408a8b57025205fc59283350bce028c29d831116760d5404385290d4e2d82051c17f164a0cd42f381290b4a04543a28b3b0b4a0ac44d980bd04a201cc0518dea82ff05fc1bf874516760d34930417f8252169408a853b02fe0c461588b4916ae16944d98491017a1d04a4783d10dd61a245b1417f8a76051435f812916ae1e342d2811516760edc19f8701010e16845b0856102fe51649b48311092326cc2d28b49017a028c2ad8ed08623080c33384908147028c0508b488457191411583108a2b0f8c15c42f185e2145417d861889af135c34845d59532306451945898baa1eba0e1c58903851ebe5ab860f8baa2d6c3078b428f3f102c3774799942226ea3c7cc7117191dd6047892e891312243ba477f94ae0d52346c1a5008e1edc0f380e70d191de63b3857c8eeb37fc6d98eb68ed7092c40d456fa6ae15bc2024761865a14423acc445222d1d5621d84048ea70dfc6298a208e6f04a447182d70e6e1d144d3839b13311d161cb83950b491cde4df89ab0742266a38fcb490a6312c44d6438b89822a7a13ec5312a1d05961c58164839f09f40e746b18d621bba38dc2971541135e17b8760806722fc0194093812625f201ec00d09ad00be01e802e859f007c16746d78b8e1b5a366c1d90f1d114e1bf84528d6f06ac5844671804637ba328c04b0fa512463b4849081331db435b4095812a0262207c793081d18be0f38670850f0a1c477432191a60c84278461985ca0bf47b5455d855e40a418291168a2b388c67682e305e1135628a8fed1f9613547ef4515aad213bc43d41b98e7a27d431481b88a1f3a4481544e38eee1ee225ad3b919660fda227cb6f17cd10d61f0871f098218bc77743cd8142279c30889ea86232aec4e0422b8c8a028c05389a683872a945a540719fc2195c7ef40598456002a015c02b14f2016415883cc80b301c453e802b14f228ac3088a730efe298c02c839d038629ec04686850bd2113c44b86cd0eb21d7c188871a838707fc0388a7d14560e740158a790c2229cc3bf87930afa15fc95b854b0a5229dc53a84b51972070c45d407180e2152c722802b079a29e2038c02b14f201c41e6c4b1131501c6980800b00e2059c3b18a7680e328ac0388a63005629e4980800b254e21043e883cd14e6264452043938f6a0c8e0058129064501c601583cf14560ac44c58a7924c20dfc1d882a914be28e4038959914ed08ae094843483af35045ff402b85660ad44c581d714e20ab451c80c52b3a4b943a38a2b246e298c0158a7b0f0a08ac1c980bd0f56159c4e688af19590e4e661837f11164b8a115c1d714e25674972874714560ab491b860d056a262c53181f9013a0284661800b06fe159c98091e50a9629f465c8a7683af0ad4253898a80570ad44c5802b094e29c2015d59d055a0ad44c5802b094e29c40bc92e5147203141598747246e28ac328837f03ae53f44848275110238020ebca2b14c60ad44c584a714e2190c470806f04a210541338a7d1a361f943c093b91ba24b8c8f280a1001500ae15a898b094e29c40bc92e50ca6238421b8445085648dc3a38a2b00560e4c1248251082a099c63f93f71a361f943dc93b922a6075c83a822b24e10e4e6fa94fd04ea24221b7c2ad09c64ccc67592fb1a520acc1c9830725ca1d3c9e3840311a214ac006836f0b1e090c4838c4d02ea0f02271c79705660e4c18392e5111215fc0ed850f0a2a1ed42024393a5ca)) (q (ReplayFast.packedGroup 6 0x318407f8c63056230343c081f702ee0a4c41e87c5112e01b45ee9453088a02ba036c0ff18c60ac4606878102ee2a2c0fb82931072200441e87c528ca2d6404f822900da031c0e88c4302ba01bca7d8247132d027e07f91e30d36027a036c14501fe318c0bb82b1181a080c3c08a8b03ee0a4c41c8801107a225ca328c6116b208a4063829518861d7c31987c724c61d4436888eb18fa19fc119806d18d903fe54582b1181a04341588c0d26022bc45db80ff072e2a2c0fb808d07ae20f442087c50fa24e940538b5683eb04a454082ae83bf107c662417795160ac4606810d867e2eda058c76f091a2044466400584a24b941b992e502ee02c40868743055a196c32e82b30abe15cc0ef8351000a228c36e83b90bf62be438488370d82346c8aa802883bf14ac08680b102ee1d0c123865b0cba0acc10b40b182ee043432d865d056a004c0fa80b1041a188c312872d03bd085e1aa83b914a60b32106c177021a0acc75e40b182ee043432d82b3056a004c0588ebc83eb5684086417782ee04349fb8d1b1a7e0944972824b056a00a448495291c2a0c040fa8cad134e12b458741f5821a0ab491b8aea82ef4c0408681f50c4a188c97282ad0cb619741598251056a004ca94873102ee0e220fac1f5021a0acc51a41f584a24b94a9441bd89fa0c320bcc68d0f5904360fa85c3021a09441b9410d83ea17043168179041a170c08685c50b2606f49808129042e08ac2628111048e20dc29f4217a6021cdc09481bd04b6085c41b91c7045a2c4c15c422d895a0d6210bc78d0a5608b410b422b817a08ac4ac8a6882f308c40fa862d0e861cb4980820d017a170c2e085930d46193c0bc8837025212cc4c0823682f307d431687430b86083411886a30c9e09440bc9301017a1704094852b046e13f43784237914e1aec232808c846307d4316874302f2170c39c82510dba14ac28186f0841b07d42e0809e83eb07d410683670c59083604f81f58c5a1e849fe87b125ca07d40868e99167e52f401441f58f1a1cf492f857d03ba2cfa086c2b1069a4b94102825104960acc1f082a90f62288c08693010252096c6568b2c83bf232429541d580c62a120bcd5a1096e15da0adc3a5164505563c48a88826304a447182ae81af07544dd408d811a05e44f1408d811a4c040ef408d95ce2ff401581f701ae30a43c3813106620a4c41e87c500162dac046835117ae04dc1fa844302a902365738bfd005607dc06b8c290f0e04c41988293107a225c615808d0da6056c33f806f0465077e5a181df15ce2ff401581f701ae30a43c3813106620a4c41f888716b218dc30794f7088a11042f48c7b06ba30aa0efcae703be2ff2098cae717fa04c45a181dfaa9e0e749808c2c826304c40e88ae717fa00ac0fb80d718524a8441f888716b218dc5d3833f06464c0430781de82632b9c5fe802b03ee035c61492a1107e221c41c8801094a306c0678b590c6e080c1308b4304ae2fb45d3833f06464c049a5860f0262077ea7b844508820af20bcca8f01af0ad44f1896d005601cc0fa82b317fa129c60d82ad0c86567491b89bb0c1a4b940628b430e8e00a406b8c2b011a1e1465e834525f230945cf8bd7082202740ef86bf071a330c2b385f7185a0dfc2a583da81af0ad44f184a71836567497280290e8e2d0c3cb82ad1376031491b864305662ff4015807312da05e4661837f016230b468d878101ae138c97185fd106e077c20e91cd03fe16c20e6c3690771072e34181ca82f71e543cf412b8256109472c412b884e10fc86940e98b92334a058c6250c46102c39c4095886a471203bc68d2535017e0e6832a808713645dc4029808604ac9a280f1108e0254321849b0bfa36bc0bd86f1002a017c5dc802923ca02c2021c6f1002a04ac9a280f10c86126c02f807b00862dc4152807701d10256378801504a25444124812b268a03c4321849b00be01ec02181e7054a025403b888f1112568c3b0417b8de20254095934504a203c4321849b03ba5674a448821014a479427f817a825701f4156807d002a1bc409593470ff2362c228412b80fa01dc00a86f1049a2dc4329812a82f70f04427412b81d251cc4d7849f0c0d03a621080e881e3025400a82b880fb0f745b886f1002a0944a88807d287903a6581843715e901f600a86f105e60be403e884e812b25a4a8882b307ba0cc403b801508522dc4154925f012a03a40788efd27aa17e40dc8fd505f650f2078c88f12420d62074d4370145025603b8015054a025444780a3095614c204ac3311dfa18b203ec3a9005101de00a8caf0de100a66988fc108563f2a00ac0290de2094400a80f101da0ad4155824d0562092421682670f264b3c03b807d0462187404a9595111e2beca6385352a4a13d4238884e80fb01dc00f86f104a20054158842d0f26099c1268b71049203b407880292a220ad47a4807d099e1ad457d86e90b1a213c1798ba480ef1bc41288015056210b412480ed00f200a4a8886a500ee02a67a4839080fb1bc4126802904a2005407682b5111e2d3a03bc6f104a20054158842d049201e43528793259e099c07880e90462117c30e845d0b4605ec2b187630782048442740298de2094424e40158f8e1da400a8491259d00563e38769259e1f1c21495110de21dcc124864b0c8e093415880ed054a223c27d876f0052) (q (ReplayFast.packedGroup 6 0xfc9998001283e00a203aca6b0002055ca9440438c2a1124068403b9a5200de1269528803b0ff4a9482d7240e21343f485bb00760074872824f199e40ca013c25121c9007612682d72666449427988092065001e69495288003000497d800700020ad47938615193211fc8a281c52282001400e4007800e3c9c97d8000800f0004999809d000e4b942998424800f00ac0009333049643942e58e7b029a4b2c16b4001aa4e39ec1269125000e45142db95271cf603b4793847b0056094487280dd206614cc001803705ae1c8c1118d010fce045c0004007a24a549c73d80ed1e4e11ec06e8097049a4254a8c9032800740cc8a285b90a663c9c2408003212a0d7c0038e7b26664492001d1451e4e40cc299804320e6009c00191250872094473d40038662120496f87e70f6616e401a81131b0e4ccc73d80e1068e48b403a800302c601fc2218a6b03de2e3c0db87a9228e431409b83de808740cc8a285b91e4e00d496f853312d622c48974027a0e6009c7939033228a4b7c3ef87eb0b7214cc01a896b225e097c146823522560b1c892809b087239ec1558042858f4ccc129409ba512182404d84610e064da471288ca804f009c23282c70b2239ec21c92cb22491196013825280ab01540144459813236e2229ce5b0411106667382f0882b359c5f3440799f647721e5c6c70775071e1b281c68793008434d43878132568a174c0990b4d0a4621b8d9884f309e43cb80990cbe1c5c014427986de4ccc15a8caf0f2e026415a8f49268e358a058c0b10399075604c862c83930f2c1e4418fab3a026697280990051041e5bf9183087e2122075c081094e261a04cc0990b86101c083409981d60264002818f07ee018c68d841a831f03acac9413589b60232083c0eb000a564c97283f681d703ac124810701d6190c002865d039a4b9409a818f00c610742cd80991a7d063e486852a826b075408380eb0a8600148f18643031e19740e6876d05660ad40318bb90132004c13c82910f4615b401f84651916072446183c102690a460c78005020e03ac32e91e30a86075413c84fd0c86073415982b500c62ee404c8013244a138c48688a71476387c2b383c1126d09e6083864301d607342fd82b504f21e8c9a3829084f3152c08384fd0c8603ac0e682b3056a018c5dc8099002607742b6803f0eda001413c86f90dd109e637980050c1a1a5c4698a3b05e225cc1c38b99138a2eec0fc930a83ab03ac15a854c839b168428181d4831f0934075c00519d609140838cb30a0617849e9864301320ad40098005055a197415982790bee48dc9e886a90b26170c0e4818f078225e4075418f98da05ae6568ce881d74adc3854099820e00140a180990c8603ac1fb8bdb05d103ae04c86430c4a041c15a8013000a018c46c84151fee19f42954099820e050c3c582b5002600140b583f700c632bc20a8bb90ee2026446690d51ae232fc159872b0e4a2da427e8135114e03aa0b5c1070c4a252c7fb85f6820f05ac6598005020e555c6948252820f00140b58cb3031e106432e865b07ee12d43f281d50b36177468d92252502219c4788107150e1a3c046418f800a163c2e184b482d707340c78453049a00148f18d81055a0acc15a8005195e56840b59347080a27542884453800a33aa0c7c249031e09e220cccbf08324f7c1fb41cd839a018c38b8453056a004c04c873888a71974a6d85d2839b114c69482ad000a07341294453855a00141fb81cd996607345f444519dee10120e6d5930c86142439c865d2b26190c15982ad0b42073412c42e9855a4f4213cc5e1000a196c32e82ad04f108262a28209055e0bfc174900e886b134c2688e22885b356c6a944279a420a844b982511c150fb62138e8f1c2613ac74342df9a320b7c1f644299c2a13cc382442785be272a212c2b5014653eca3143ef840600a41b995670c6a0fbc65f4421805235c4101821511860d745648cbf18f908560148c6d0c4232fc12685990a0a08545f382b5169d107e6d2843d0b15040e0068102870f0dfc1c392bb12051046125891287ff28d40b9814887eb098c49743dd986a00aa1edc2b519d20d0430987b487a3163c62a43a59702497a013c0ed004d0e3614e824285ab0f840828ce506ca069c0498a7f05a90e16027882286cf0f441a043638a821b2c299434599c643ea19cc6290b8222b2199c7cb20550c3610c8283128e0c0e17c82e11f3d0b3620282af09a613ac88441ad823206b215ec02f04450a9614d881c852b0a4c71183011c0d0a4e17f83031c7909ee13d8ab714260ce4559427b84f6285c1998a1484f70cfc19a8ac284c32cbc1b183430df508de28b8994818330c406042318a321494500422d85c23e6a0a8c151123108ae1ff835a8453381c6f58e170caa3882090c699024219bc1bc42178b723322106c0bd0769077e13d82d683a316ac15741858a923dc20bbce1305da394a0bac4ab11b5057692f874124c1041e5558289020e06120a2c96f120a1d3209cce9f174504361d58a61070a286a07fd2310445031e5a0923f0f1d02ae1ff84e0813f01b4255808c80db023403684ad13f101b6036835d02ee2a2c1588c0d01fe318c3c08c590a3a04e40558a81022602340fb8b59051a028c2a98c5d07e205d42b183b90166077a036c2b1181a2a2c630806d197a3162036ca8b28ca) (ReplayFast.packedGroup 6 0x498a060d27300f902fe03c80bf086e510a05fc0791581020e03c8c7501be2b0203ec07d25f60aac06080be80fb02fc03c950500ca31f4a7d820305560ad404187930e1e2b245be88d100f9020e05f807929f65414ac9849d056206fc9808e450ec6071404189070101020e15a81e50146020c39a41e58192117415a87b503ca14cc094834104c2325c16481f083cb0ad43a0812906820f6c0f882a1186d071603c94fb017e564c2ff41bf817e01e4a7d9593037e17fc1588081007a234403c94fb05620ad40e28be1068207c40db91be838b234405f807929f65414032849d01920ac410182b506820f6c67481f1038a013c96087790979071620c8536837f01e424e94fb056206fc0e281e503e30cf43da41e5955a0f0434d812907b61f520e2c0790bfd06fe03c849d2a0a032405f82b5014607145f384f711620a8c2c881bf259600f20e2c2b1056a0d020dfcc33055e06e61ee808c832f184c04641718a3e08c40b8418b9d9e12047f441759bfa12047584171846e26320b1c94706060cca0a2ceb304bd03be7e8842f084610ec7e9400781de001c71540ef81de37cc01a81632a524b9410c83b502e239f400e85b3028a25ac156825f1ce903be0b1952901de1b520b8c0ef003a058ca9492e51cfa195c10c80a30daa0ed2077c2b5003a058ca9492e51cfa195c05192e504320ed4073804b01de091c43c82c281df03bc047804b04320aac1298d772702166448a81731811058ea94816325ca39f20b1ce410432317c2f8817102c600742d986570c3621fc3f49427258a0b5a0b1c01d1c8217c432b821918be05c473f81630cd505c624092fb1be5058e999830505de0b5c0db8e50828b16cc96d8d4b1be505062448200827f0bb410e412b8256433c86584331ca5048e70082851d75046e0da856681e7026444440ed848e446205fc07904a502ce73680a98cae39aa04ec09d0152046c10880ed19e2012407380ef05620aac939882d0b2631e405f80b327661bd2059c145016604fa05fc0ed00920274054930101de02fa076c20300f203cc158824b0196493c04e80a91a52048c98082cf076e1e2438088cd00290276158824b048a02a40768cf119ea046c07382110092142c04e82b506fe086465b83b703ca214418a8091028209841a08ce90f6a0a2c3ff87fd0fa220fc72292a70a963e340cb414186960c8a076c0ed01960914694817481db01e4a8240a980f2050463e94f102c6092c158811b042222f469483b9048a032c06780a9002208940ba8a3b01da05c4920837d0d3e24320b8c921072103b61b480ed02e105d603c94f123c60cb435e83f282e328ec16c85350b3e1e4c4f640a9819e0324694821123ba0f1c2c88d0508be02a20a0c2b104220124073814101ce0124678816304960ac410883c10556142c4168a3b121a49020b5cff1088a38820b1c24b1a52048a0a0d1dd078222f42c9850b2655048e03c8c6c82370ad431680050759020615a88db00f21294a7d808081db4ce45e894b681cb29141d58bcd066a2e6206fc3fd00f210e421b8c751d75037609487048183005401e93d0812f3a242d240858b9e4cfa041c4a1024500f600a8083007a099c659403d810601e400a86b5007a52646b880cf23c62f4474594f10122328c4358252810701e41b98083048a3112041c083002a35c4067807918da0dcc29582032a0a281435f80850ae22e5c93785a107d636340b54085840607c2041c07906e6225400a8d71019e01e4a828a050106091402484088107020c03c80151ae2033ca828a0505564cc4a7e849d056200f4a4c82031c2a31b41b982b512120b0c2e682fb185e09640a08705010a15c45cb85a101820f6409c82d10c9102164538c96810701e415887b518d901fe3c98ca080f3094403c82670406064c3c99333002a1c649dc8e470dd2037c4f7407980f24ccc00a94a925fe32fc0318203056a4ff40418505010a03940b8807e810b0ac404180151ae20ad410a81750841020e00a8d71056a18d492888db09560fba03fc03f11e501e6076807f056a0ac42e88083019e080c124807926660054031824d056a23ac69385a9083a304c9fe84a881070ac403f82b50146144425588eb0e6901fe99982b501da093403f80a309560ad40519333049a03b406e82b1055602148148f1921ea16fc9f38083126a097c880407f80fe10dc4a8809718fd02be8f18a3a810b17a459e82b50b0a2e1c41e87c503ee17a40378441015e4b8459388eb16bd01fe78c8b29012e366203ac28305810156715803b888a0072013c01d26661114715401d80ea009c042807f000201d402a81bf0076007429991452666449479390330e46071200ec0752666449403f8f2708f600ec819800521ca058c16b801d0e4606e48a3408580ea000402a811b013201d4999912500fe3c9c23d800b05ae00740c59147010a232a08dc0752666449403f8f2708f6002c01d9033228a14cc11a82d70316046c0e2c655038a44ba08dc0752666449403f8f2708f608d400582d70236023211ac03b00fe000a0e2c0752666449403f8f2708f600ec8198001119600a402a825105ae007487282f9228e340426e913509fa347a0dcc09900ea4ccc892807f1e4e11ec01d9033119600a43e784dd09de44d48a093bb0bb206e20b1c0750002015699980548137094413c407f80ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1214304866123a6146c04b87f30dc21cf402e930101ca09ec46b813107363432098ca3f173a3e3428c94e481cb02f42f387111a52150204fd3010711025e98087450d2a1c9c3c485a1046a1acc37095950e82017434993010712121412a860904ca198404b83a104f618ea04bc5a5160a39c40ca8097163e2cdc59c80c50276059c33a81c910d2061a02ec0e500ba027c3c486e12b2a4c040468a4502621164257806c81cb01743c4809f0dc25654217930101ca18ea04fc6930d2a21b404f41658d261a5405ac86d08b1017602e81e505d2148202ec165105220e43808729085e4c04174805d016a01b41c092a082cb1a5410386fd0dfe1c0439487270de610bc9808789025202d41c082d7084a05941b082bb05c6112c22486e30af6076c120834a88972b1c52a4449803a04a4104824d1a52001c21f90de885f0acc04f40b5825202d2212ca61022a2b3a1c0c381072e2b3a0b2c165175a2bba207c261263d05460a88b8a8587103c161422b8d2a08aa211c0050ed5108604c895c81f3137c07c441f898e02f220ec0050a69106604c8ee8882f026432f441383b618ba207c0990c5109c604c8d9e83a709c40e9440b84f230021bec0990ce1029e053837c81f316f407c43ef9b4e162a1e7c2b3079d0f76328922286670ccc05e42ab855624f21edc0991b1d0c5e53f8317054d09d679d904704ea4282161c3c701321fcc6cd4231813208c4972800507ba31b4157824d07b60b0c2ae43db813208c497283dd00524b941e38099000a14ac6a183da84630d04258823087d712c45d543df81320d221e6c63109620a8a1a4c3cd06910f76002802906b631b2052c00501490f6e03684b103c9040e12181030eb90e2e260841f07150f1e00281d5014a32921adc063067904d6640813486731b144098a6e85a702641e342cf81320ce2161c4370079009e013902e8107020c38681290d3606b4066418592de0b4a0bfcf4927e6130a09cc13902fe1204746413988f605fa086ce0b011a031c09c810d00e60b0a08dd301017900be2ab802f030902d67c68ad505ad02ae05583ad057a02f40da81ab2602064c2bc92fb016a036414c802900ce13f434d835b059e023205ac0bd035606d42bc92fb032625bc78189688157046c05e4077895a12ac05a4001800201da021c0010085002600480aa87b3000432640eb800203aa106c00104190d9e000836684570024115417b801205ea1e6c00113e10f1e0008eac8263000409843a980020ea21e2c00108ad0ede0008514875b0004351439180021c7a1bec00107990dde00088de82af00040ab40b9800202e21b4c001089502de00080b686130004184435f8002116a0f5c00103d50d760008aca86b7000426643598002125a02ec00100b90d2e0048bc8869300041ac434780022c3219ec00117710cd60008d7c8667000435b4323800231da18cc0091bb908ee000823a862b000455341d78002075a187c0011ab90c0e0008e9885df00044a442d180021532167c00118d50b2600489d8858f002449642c38002267a15ec0010f550ae6000895682e300040b842b58002270a158c00112c50aae00486b885470004471428b801220ca130c0012691093e0008bf0846f0004a1a42358012102a119c0012ae108c600089d2844b00044c3421d80120f6210bc001272508560009346842300044f9420b80120d6a0e0c0090381081e00483488407002418a40bb800202ea05ec0010179036e00080da83f7000415c41f18002264a0f2c0011389078e000898480f7000403d41c5800226c20dfc001136d068e00089a6833f00044c14195800226aa0b6c001136903fe00089a881cf002418740df800226e2067c001135d033600089fa819700044ed40c98002278205fc00113d102d600089c6813b00044e0408380022652040c001141901f600089a280f30004504405380022772012c0011349008e00089d6803700044d640158002277a009c00113c90026009800180120054000930103f601e43c9835d03264adc5c18019878a081c0ca401580f20004980809d002900261588001260200542f280cf001206d492d819f0eca082c00c4009802a00042f2868d2602008c1f8816d003601f4004401b800201e42098ae88013000400a85e5016a1d3c29580088033000400a868d016a01e4285938f00a5005e13b80ff102d002603c8372800302043b18079000253eca8280c908ba31f40668e4516aa1e3400a8005056a08cc15880250dc6157c302929526320e247a48058800302043b18e450f1a080c00a807925f608cc393802907f20024000841b002e0062000c2ab019e3c4c00040098102391403c801504661c9c3c68b5525f600a41fc855f004a1d8c101837706f2023c08e81e30036002420d400181022d5403c92fb002a001412585ed1c8a08cc6bf855f0e1a020c00a800500f202fc4848705000253f401782ff0be20af410b87e309562d9a040c2b10101030632b861481030f04040409d8d3608ca040ca35000101f600a85e502da281406782030f260d740c98c4f0346178a000c079000e1114000403da0420c1487c401580fa34a403e809d24c201e401e94fb2a0a032c63680151ae2103c040403d80f231b4060807d013a498415a803d0ba10306101819306ba1c3c03e8049002a039c060858f0b924f4c20b85350632) (ReplayFast.packedGroup 6 0x10c60b413f808631ca05ac04326021cf43a0856100120474125881b0b4a028c9948daf027e02d425783ce827f010c08e83032a4a0c3a09dc203064d04de1738cec81130a84044906a8267002433140f39d5603847a940b5816a071206fc37f01bd03965c4800681c713a405440d186362992067c2931c0d026e6258447189102661da84471121010e071804280eb0dfc1aa8a3507fe052418981ff06f24cd453f406b9c0a0e641418e3c8087063c3cb841700361904021842b088a026404d80751b1a312c067841b297a01ac0c240cf9882165a03ac09b0c7e010c21584450132033c2cb80751bed033e32080990e2e106c0998b6c803751cc00d849f019d028667283650eb5010e04c813701a202f405080430801037e02e8a34819338e41418e008143034400582b3004607cc05e82ad01ca092c09f83310132063c09d839b18060f5c12a8839100200ac06480a100e63802064c0df0c7a0322068c56701ca092c09f813701320344079802b0282148c04641419d5e4174039801b180a0a040a040f381a204fc09b804306e5034609b814501a21e5c0c7856301e6253a0a2c0e50566092c09f81370046055c0a381451afe4b0413e801d26022d3438a8e14828f00ac0fb8513066219fc2af86e3178e00749808815169505160ab813f031e00a470a8705011a06f495541418156007209fc25101c904de072825101323aec09b8443235104de04c859701323aec0a1843922e9039609f827901ca050409b89748283063c20540e5827e039404c92fb053d04fe13c8ceb013204fc75d8141235210c48c2818f2b25050604c813f01ca218413c80990286165a09fc48101cb09e4072813b831e51cc00d40e5855a038c072836f01321e5c0c79593126640e46db8283050225d400e82bd183a0ccc18e8774826f4bec0144131ab2652f415340b3855e0ff4274895503a213bc4e88344815300e400b80a90166408410a802900c612fc787895118fe09fc3fc90df055209c403f82308167005c13c8039002e02a481087570052018c19e84bf055e3c3c05184ab0962067ca158117038902a6126801680734ccc00b4035860a0aba00bc1311cbe4b9473681371cd6195c09d80170072012c613836f0145005e0548017027638a40988e5f25ca39b47358657016639a409b86391be2309c01a8463258a39ba01cc0a9002e04ec71481311cbe4b947368e6b0cae02cc09b82af007204fc3868d7b1cde05042a88df1032215ac6c68e63028a084c3f9869a828b16b4206821e828304c472f92e50276005c73685ef028a398a09fc0a9002e04ec71481311cbe4b947368e6b0cae04dc0a085ef1cc622cc97d8e4f184e04fa0a0c13b1c5204c472f92e51cda39ac32b85ad026e185c43f87e9116a21e47374017828237c405484790262397c972813b0b2a38a47368e3f0be204dc01c80170b8e39ac32b8c9b05da028c7278477070e4ce200bc13b1c5200e408981311cbe4b9473685b91c7e02cc09b8e6f02de35ec00b4141827638a40988e5f25ca39b471f85f1026e39ac32b85508153050415780b31cd204c472f92e51cda04dc1b792c51cde1d34054847c828302cc08981311cbe04dc97d8200816704c472f88d1016504ee0988d291cbd02ce0988e5f25f604ec0988e5f009e05040598cdf07dd02ce0a08e291be200d40988e5f25ca309c7368e6f0b6a04dc11180b30fc621f41b78307011a160c3428c38828304c472f8d4f027704c472f81411be234a409d414182624bec72f413b855e39bc09b81311cbe4b947368e2902de1954731852d1cca137c04641378262397c97292fb155104c61fe8c6c825b1e1c580410d85c204aa083c0ff0d12149c05f40ff87d60272011c02306ee063ca7040e586de0fda06dc3b5088a14ca05ac19f03de02d40b6834d01fe068c15981370d56028c3c19410816b067c0c1812903460f840ad805d037d027e00486ec812f0024165405d812e094404b8009000a1d345338de9260204a448886fd0e021e242aa835106a620dc02e8573104e1b04086409780121e240aa890d014a1d2202ec0090806170c3a7814312221d3477d800f057e108424a8348801302d4371815d012e329434a80e5040e1ca404b851b0012027c02e93010dc614a4201882703a2094c1208edd01b503960b286930d2a02d43f9812d03f5036e47e894d020e063413d405186460f62004c69523ba027c04b805d00220144026804901ca1cfc00486b30db21b6ca0b84e50b0e120c01540098f12002412586ee8013039400484e10e52003c04b8693298a036c294898081b74c0404b80e50012003c27094c50dc600343498695025a036c010801102ca1fdc12281fb076e0ca41d8818103da14a40a340e58092013402880110d261a5407286d902620e9c10e83de82631e2404b8693001e0044028804d0092039436c809f00ba4c043a586ff099613540a0898908e610fc0058d490a5d039604b805d26021e241e3874b0fde139424181bb0015027e04f8459069202d404f87f30dfe1a5436c820b0f12175c10a8988813f1dbc9be809f005102d666680978d261a5405a8096813f1e241fc92ff0e3208aa04bc0970e820174980812905ae18c409482d7054612bc02c40978d261a5404b886d043a0d2204bc7270e821b8493087270f1216843598741013e1a5411a95950d26)) (q (ReplayFast.packedGroup 6 0x22c0da80a50046017404e82f123f6229c0d0888303fa08dc0ea81d7011a2efc2cf8db4813b016404e40b19b9a253204ec08b049a4e640248cf1004607f40da91dd0b26075c04e81b511064bec05282ef083e140428288a7042624ca04ed20d0a55022e44181fd00ba029401186011bbe1d9c3b2809d0092477467882450552164c26b882d13ee35840458408814b35e43d6402380460ebc05e4023804605cc930834d05520fa4610823711a6508c5e040238046498204ec69b010f23bc02e4023855250e48db805d069a0d4c00283d5091e1e6c04e808704964bec128825b0576044416c88d3084e19eca11837b1896077c3cc844b075605840a582a30046031407e409d80b2002c34d81ca805700ac2568076810f002c34d407f8bd207a203bc02b095605b202ec05d00ee0512038d3ed0679017e9cb825280bb12c403b809c80b3002c0ea83530062494402c86d90d5e497c93092c1085e34a4133821700ba00ac1a9803124a2016436c925f24c24b042178d29040a1e6c133824d00521c1463684291c2a043c0a6953080bb05fc05a405986a600c4694879b04ce093400586e9044e27bc00683f280630d4c154803111a24ccc3a78403114a0f42021c4b924c100c692883530552497c133803101e2085438c8e47277232fc51b85d680630d4c92f826704a632cc00c402395e60ada00fc10d2071004e21e90f48023003c10a822704a5002e3c69301014a02c492886a7194a15fc2a5812903b2076c018800b00124ca49b685c70dae1d0400f869d03820b1c3399295017e189c0b88011095e07ea008c05f0a8d002e01880b1260204a4652854b0d4e494403f80a50022002c011808d037200ac009804300ba1eec05f4013813a004c19f80868087388c6948043086a0dfc2a580591c32044429689cf042e08a202cc0e102a651dc924824e8087386c10b80e11d9d00460838043016200c43c6857f03b64c040948ca50d4e494403f80a500221dcc77d80590a1a087416680ab018210d45238171095e01c407940c182522a4c0ba818b01c20a8a02ccd29022214b406080590c4e50e496484ca818304a417887211f3202ac23384810cae07ec7654059856e14940ad84af03c5004605880310f1a1a9c02c825d00221d3a02cc04301624c04094925100b247fc51d83550599016605880311a524c04094842d00863294928821d059a0d5402c8a4702e213b4438873b06362e5425780718d1206440b24059816249440218355006234a43c6857f03ba4c040948ca5014a016446a866506361cea02cc129031e12641ee818b00b207ea021c043260202f405881290d4e01fc052878d15462964503805903f6062c21a8d57088a386202cc12900b212bc151818a80b304a421a8071095e0a8a021d301006204a405e806d00fe029425780c1054605aa018d301014a02c40218059017a04a408388750e0e00c427384eb09023b2202cc04301624c04094807f011a0fb422282de808702c49808ca524a202943a0801f02363d241c7802300b20e5c02140b1816201fc980812902ae088c38240b18162041e255806c816b256423d8481173502c69808129037201fc0ab870480ff4c0405280b126663224126825103ca02d403f88752ac64dd417d807680ff093405881e5016a4c0499983c504a206e40468e23020e01fc01440b184a21e342be81dd24be08549808c89014a02c4626929d1bf2262412a40b1801223442618392814b02941e3878d000a3bf41ef824903022c4c6c991eb268a1bfc30480b0814b1e3400280a50afa07741ef811700120174188841d0935045e0028efd014a4b941e383df2602065c08b85c1017a06041299345047230bc51d8134822f0f7c3c680a50afa045c1ed837c822f04bc8f58210817f0234015800b022e008c1c18159028e02fc5fb812c84ab12640f24241923a29745f2423b8d861a6a119c2f1050e249a118cbe705f2128a115ced71f950836930821724bd07369a28180832f0f7c12682450302364c00284191d6503e67f89067236203e48cf415d8f4a1e6c673411d80fa184401240a7814e002a06ec19700d9031e1468180816b007c8f580b5003e2344063811b08d20234980802b186a0372063d301017a111421b873d11a217b4980801f23d6122c3a0870d018e08345608e830fda37d2063c73d003e3d2421b84410e4e1ccc01483f90e82080c448885f0ae64f4c0e689a1297502d6128815d0301007e3a0873d00121584980811d016a057408d93291c621184946800f003e359443c82271036114c1c480c7161d03fe5178404816b046c05a4043808603fa083c043020d01de021807680a3010c028422380860f3210ec04306cd01b6021806c81e3010c07841f5808607d2109c0430b11070e02181c28423010c1db420b80860eb2103c0430ba9080e02183908147010c05140a78086029a100c043068107ee0218a8083ef010c1b441f380860d720f8c0430b0907be021835883cb010c1a441d180860d1a0e4c043066906f602183228377010c11d41a380860c520cfc04306050656021839e8323010c4c7418f80860ad20c6c04311b5061e0218232830b010c1084181808607ea0b6c04303e1059e0218bf882cb010c54c40cb8086032a03ec04300f9056e0218a4882ab010c5bc4079808601e20a3c043187105160218baa8283) (q (ReplayFast.packedGroup 6 0x50ca020c043030200b402091e300ce02846c2407b8092478c033808f080e04ea03cc00d00c300b41294041808628ea006c043005a01bc126825100f200341848031030a002c1de8365039a349c0798a3b052202a2018c043030200b4018400d80c2011401480790086018400680410eb601741d9821505a20944126818101e601ec97f90d500c63144119841480f70ecc0168d9306ca1a6c04840639ae203aa030c079061208540218251049a01bc016807b00c62c74030813b01e6017451d80a907fa1ab4186894280c301ec03c83090086094412680f300c202241b28a3b17cd02260318043005a0222030c07b00c201e4021818105a203540318251005a0cb43b982a706ca02260d1818480f3010c0c08079097e018c041d345030901e6021824d01e614cc041800b143a10dc126933300f1020e021824d01e6020c4488251049a03cc2a0802d015e14aa041c04304a209340798541260206040168a8724ea478c47a818d04820894291861114da2a5c1ce81f90a9d01e607980271e3e0a0c893404380860944021824b00860f841548083004601e2041c04307c203cc06d40658552092c1f083e700ca01e4417842280f303cc9c092fb0189010e154804280cb008c44f4043808601e425681468087010c03284b101060172032c00b011204fa021c00b00860194044c4b10101010e0c2879b179e059c0aa825703ee081400580f304d6070c0218e4a80cb01743cd8bcf24be0e942a5817d005606b406b8bf280870934930879b179e010a008c793005a1ba4008892e80a307fc1de404785f20b5a021c05d07520b4401a8cf902c500d6044902b006a4462018cd93030900b600581d5006219fc1238245005a02f40218090805b09240328245005a38d4974402d848a01946018249008e00b40c080ad1dbd00b61ea802d048a019425c881a805b00c4122806501fa300c363867f0b5e09245b682470676128c8d982fd005a3b7c1108c2f1b3900c60328245048e00c402880a7012a011c12480ad1dc5029e04a804725ca47acac98790812b091c0188051048a0194124809525ca029c6688e05087e09d2053c181012a002c6e3409580ca091c0188051048a060402d83ba80a3091c122800b00ca0a5c05e818100b249841bf805d0d360252018c24500ca00c4079805107764b14060405b801602d2028c00b052e060402c869b052e017412480bd04b203cc122806500d6014414190690866413a028d06b098203b2021c29700860602018c0a7017a0914032803101e60eea018c0a7017a091403280470ce600c402d82490b8e494402880e701764b9440d40bb9ab23b046a8405b814e02f4122806501763564601805b08764ba205dc0a7017a091403282490a7100c605e8031017502f614b80bd24c20602060c249122502f600580bc8063091400580650062021c97283bb017b0d9438d8ce68063091400580650b8e370c27a82cf00621e4c36c881b03e6074440e40a7848a002c04881d5014e1a6c11780310f2607cc3bb40a784920194122804700ba0c340b18ee501ba002c015833b052e060438d83af014d02ee124800b059e09140328912815b47acac940698b1e16642ed85df02f60622032c24500d202b406080e11b0602ec01183e10e360b4c11b80bd042e33e4441806500ba0abc6238ef102c613bc10940bb83020a7412480ba81c30924122824724a206f405d40c1848e498406040dd84120172062cc4b10be10fc62b801d216209cca0c40c1830209141248c3f017707cc0568047125102b6025887900d34bec123824500d2021c0528181052e09240de81d10376011c3d68087014a06940cd81b10f9203cc401846b04ce230a034c249048e09140238069030207cc0de823d052e03140c181af036a25bc048810901821d9497d80f30122182c2e683fb114e023406e846d015a074c07c843f0175031603480bf80160f02034c0470552008c034835f017e124c062800b077d03160da8c22817f091412380a5046e031205dd1631d1a45d47e6802d22f101a61228247014a02441f183e500460aa405d81ed063e01a450740bb834202f2048c2f100b9022e04383e907ce0a3c02e40658662022a023c2451162011c05e8249048e04a407980ba808f091c0708047017e07ca023c047048a092412380e1012206f414e806511060f94078876d17961ad434d40f1821a02440ee80e1008e09241228247037a0f943bb83af03ae0a74032888303ce0cac4f782428123043402382450492091c07088b101e2024411b92fb035e25bc08381d101e6043c015814f02a209dc48d9014821f104c237872f0935041e02380f112de0af415483e5020e1db41928bca820f011c1f28247110603842d0810725021a6a083c0e1048e220c083869a81e30914078410d808e0914124824701e622c40da81b301770cec0154047848a092412380f31162312c40d8803012202ec02381df029a00aa083c6e3011602f2070c245048e03c404880bb008e021c08381d101c20172083c20d01e1038604880bb008e08dc10b80ab01c103c612480f301e103f61238be681e7002c0ea40f191623a4a070c2f105b22a6c38940c587ca030602e832105e1022e04580bf910602d602c869a813b01941c6408b814a0174441809d011606d497d802305e247ec45380b503aa084c04440b5a5f6) (ReplayFast.packedGroup 6 0xebc00c8023000209a410a81c880470aa45414019803201741f0837f002a03cc011844f07760bf4251802d0752094a011c05d07c20934694800d18da0d0c0154019801608ec00640158552083400a801900464e0405280f307c2077c02e80378056046404640158032029400a922500ca018200cc24b041900560119381014a4bec10680f30bea0f843c781df05fe0172008c0111a520004008824d06e5004600082a9001a1b0c0798011002a30142f480190402101200cc25101e636546024015802200541288441088601e200ac01101e600b4129806f002a02a421d8d98802b0044016825300a2003436586c926fa00da008c011042e0004154800b23460f02008c001001a00441268251021603cc1b188908023000400883728027005c009840480230004008936d01e6020c00a8d290a650056079804080230004079801104a2092c00a80990a6500560088251000229ac0088251000203cc00a808100960054008824b04a20004079890f04e6098404d90b0802b0044125825100020a049f7804b04c203cc04d8c568023000400680f3124a15bc14080f7049a1144000800d124a03cc2b78285067205e417b805c8003004497d82a9001a1b0c016805d0002360c00a824d049633c4029807b149e31b200ac011000202ac0088001005a0c2412940118022005414c800105520034361802900160f041dc81ff1e064d2a008c01500020aa40508019007e092c00a801101e6012402f844500d5017e024805d001a17a4344806c8093000400c803f0496005414c805d1f3204a40d38084807f002c683403781e616748344019802a00446948eb2802b0034079802d002a0064694825318062f9c9be83ca803303cc128824b1d250056079801504a2104200ac0f3002a0934254401598da03cc5fd802d1b260aa400686c300c500060008015003200fc63a80f3006d00fe0008015007e003400c85e901e600dc0168d930552003436180f3202a24cc6b8818c807f03cc128824b018900de126843710bd006600a80010032315c1268c748033000400e801501e642c41399067049a3bd200ac00101e64bec694881a80030004005801105520034125805d1a52006400e83a3072a005425881408033017436185e9040200ac00b8073087e032c1ca90de800303cc0008533002211141da40018022018400686c300024bec154801904ca00dc02e800b007e1db418d80750786001c16b843f165500fe14c801100c20aa400c803700160174000829b001a1b0c01f83170d36096a01fc00b03b615d45e9923b01a100de00686c30022018415483548033023c137859f0b220aa497d80110002002c02e800d0d861a640a4801d000e10fc59a4011849a09440088019016e0aa401b401980320044128824d01ba0dc41548037007e103a01bc00d0d8603cc2a085330bd2080200cc011042a0944126800d0d8600b4137859f003203741688c4505b90066016835b108a0792008c251049a0034361800b00220d9402e83a90d360bc2008c2a9005a061c0f2400d806e022c00583c10116060400681ff002214f42948067032600a49998018802307fc00695670116060414d800b006e0034008836d114500460ff808b03020a6401b805f0b220dac0f68049001a00b4129801105a2187c35a850680bf00343c9800b0116060401b83b907ea099411a405181e62bfa024cd29011600dc1258181001a00b4028804919e214d405c81ab036a064a028c24d06e600a4044808b0126014401b824b049a00b40c3836500bd02260498051006e092c1268d710112017e02f805c8127022c125824d030200340798bfb04ce019a028c08b006e092c1268181001a03cc0169313272e163c29a809300a22fea049d3130b2201749cb824b049a03cc0168cfb25722bec9608097078219a40ce872f09f232ac172812a81170164006405f8e0a2dd41718c6c80a702c427c403780a6092c006805900a6017c045803701e609340498ef5049a02541428880812b03cc0914093806e09342228093050a10dc6fa4093849a03cc21b8e8c811734a4029408381e624ac8e08285010311544bb405f80a6060497d802900be0ac4033405f84ce0032029c08102160034016805314d6094c1a9853d01bd014e040800d005a017c029408181e6036c079808111221104299408181e6206c0068251042a362c03880dd010e0b6c3f9405fa5f603cc0528023018a38243ec809316ee022a029c25303024bec00680f30dc61b9436e8351018a0a9402e817904b501466c98130808700b402f4031887e111c37b400d80860034005803100a201cc029839d01010146536839d153900c6018801d088a0032020cd2901310036005800d008200c40038043143a06040c2806100a249d40168b1280a3060401682b11b250106018800d008606140038a1d01e6092c1da868d030200b41f88b128063010c0c0808300860604020803100a206148f588b30efd0146028844300a207dc005809501e6111429591a880a30144020824b001a03cc05583d3088201e607980c91d7501460a1852b008600c4020800d09fa1414281851303020a6c016800b0d360144978892f02ba1dec2b8832f17ea2f7c5468c0f25f20332028c00b04c601444d0404180f20104006801703ee03cc00580951a52405204ac611040e01cc040408986ca)))) (q (q (ReplayFast.packedGroup 6 0x40c3408b84803700c422380228027017410c800925ca01340194007800601740048007007601740018007001e013400d8009002a08640c0803f04a6010c75981d1008e1444009400f801201b2003c01b00060174004821900420374026800f002a001c179801680430864001801504a600b400d8009007a01340c081d11d66011c28880210809011e04f92812481007e00480150432096400f403f8012005410c838a807b0864001801504a60174004802d0146086417881f3058600ce32b8162806300c40048015002e0be4706401b800601740048033003600ee00e82f305ce42ea00dc05d0012000c019806d006a171c10c801504a606040f98eb3047a006c34080e6806b002426089668067000c02e8009002a086422280171b4e0b8417c92c51c1900c617082ed055d008e00488c7045a101200dc66d0cde1384920400f801200548e0843f088e0b9c8664003801e000c00d803100ba00cc01a803f0876008a019c009002a05da018c05d007e00c4004843d088e3922018c05d001208640188c5a801f017400192c50066003c0118441006b002400a815e8047002400a80231c3500ce00192c5001e01740048219088a110c62d400f807e000e02e8009002a086401a800307c2096c0268e951ba5000e02e8003001e006e026801a801f002400a82190589000e97d805d006a001400480150432003c019804d000603942238dd2806b002418081368067091c007804d009e00240c092c10066069c01a83b900a615ec1aa87670ed236b418c4035809e4b040268247000a04cc94e844c80670134002812507820404099929d17a5003e02e8009002a08640cc400980124bec0074009801200ec01a82a900ba003c00a821907c60f841f281c9139200cc11f831f009e04141c2812511ce0a2c30180d303dd00d601a80098ce6003c1178009263100d601a803b80ba003c00a81b709da00ec0034035807a002c6738034807b017400781b70067005410c816f05420abc1828758805f0a6453f400f8036013402e800f002a086449d40218066005a007c021005e05e402683c7048e011c8e88b19247252fc1b2803d1b26337c007812903660a244de808c808f00bc1a88021009a0f1c10c85ed002a05e42f583e10022087c16a800b078206cc9af8b93145e1a0c8d391ad22da42b40e78f5a807b082c017c02f07920084026811300ba005465882fb002e018c019c447002500be010804d002a086412986ed23a215940e84021803600bc0108d07006500e60108ce68067017400a8c6d05f21c12017c02f015600ca01ac19f00a100be01983e1002200bc02e8005002a00d4040892b1962121ca0e8039087e10f47f34039802a0fb43d34035808e10e400a81390f4e3894a99402f80660f84008803300ba08ac10c8015005e00d4123803d060a00e483c403d80ba091c1158035007a3e02023c015187900f610c8015005e00e602b8169051a082a01ac0151c260c147474033802a086402e816f05420abc182803d087e445a00dc373002b005405b825100ba01bc00d8047055e02a417f84370039006e184801580e2094402e806f00720864079805d002a011c2a082af0066028a00ac0f30432006c02e806f042a092400a806b07ca0aa403d8231006a020c054807900e9020e168805d05f20cdc07791e30f3a391c2788d8480f70f8c1f281c704da09a4366812727b900d600d801504920b4402e8035188a0cda035c2d1002233a401ac06f015203cc937956301661e9a00ac21505a203cc02e806f04320a8401a82af015208cc18280151e3a445c107811903e1006e079805d0d860034051801b008e0abc019c2ff2379006e02c824900660024361800d043203cc051805d0302006c67381630cae01b200dcd93003500ce361800d043200cc07985ed043e1f9c425806a807300e49be82a080f3101421d86a080eb01bc05480e30f4d01ae10c803301e60174150956300d5011e179804680db08642c0847480d70174037821901220a8401a84c9015225cc44940678056060402e8059001626ec34d811924a201340d68e230d122dea032c05d022a0d0c031c405009a0aba030c05d0cb2013404340539c6e00143c993650c550146008801a803f007c27c404d80a20164028812926024fb419e8061030201349cb82530db21b7c75981bd047207cc2d087770d3e14a40ff88e50f920dd457b404d80a20184486805304ce14d409493ed00ba1e4c36781ff11ca1edc0268a5a80a70604094930127da0cf4030805300ba036414c8c3f0ea64c4c637858f2482106c47e406180a21b0c006835300c2060406c801a80c304a49f6805106a201840f081db0a521f22030c1a90185014e02886c3001a04a499f805306a601840ff85ce80c34b2c2c892b9033e006a029d33f05a20404965858f025206dc02788791a9e014402e91bf01f6069c3db809d04a50146029818100a2353c0db8129267e14ac0ff82d10b9e1dfc0de405180a60044005869b03aa05e4028405f802233a4636405380161a6c0ea80a5025200049e3805184061a0c43a401180220602025cdc3024101262768041088a033a020c4ed1bad008e1768e56803352ac514401581e60eec25182fd17cd00061548015000203cc00c881b00ba07f4005882f04be2dcc3df869b0976086c0db87f5121500665888001805a) (ReplayFast.packedGroup 4 0x1d540544005800a001a007c013003a10ec0074021869e019a001c0030a1d007e0018f708037000c814401780063dda00ac0031ef1004e0019030801f000c01340098006005c81484332045001e128824b001e00241f483e100ba001ca6d804d0025003e005800906a61a6c02e800907c2092c00a801280130174004800f049601340058d070027000c0248054801f092c009853d0012017400193ef00161a6c9e3800e8013000c12589090012000c125814305810026009853d06aa0c2c123824b0026004400581ff003606041dc835702fa14fc341802f0156002200dc0030016092c008869b145e1a0c83040138496000c05f801301be0152009c00b00ba02fc1258247002600560018055009a4fbc962885505d620ac2238b888027000c02a8a1d0026341c15c8295008201cc2f481948027000c02a93ef001e171c02581e10591003e0018055052a010422388d48013000c8348e3d20d63fe4777900d10ba17c43f89286800f01640be400380ba00240018013007601740018013001e0134003801f000e0f8c02e80030026003c02682a90012005410c8253004200d2009c0070006498410c8003002a094c00382a90026006a00fc05b007d006e00f805c80270f8c01680a300ba002400a82190026006c010844507dd00862e38069267e)) (q (ReplayFast.packedGroup 3 0x446748634801f01740098009800600240088ce901fd0026001800f00361014133843b0011003e00885f30dda031c02e801903a22bec5e8802104a600e40f5813d042a003a001c015000634a4126805e802b017400180139a520934008800b0026006463640038022005467480a301e6000a00ac05d01e60044051800b04ce00544f780f512be005c00180198032513c08f401783a20aac2e38028802b1e4c005804d0a26018404885350d9e0f04469867712fe07fc16881bd1721004e12286cf01d22bea004c7930d6202a4037895f0011003e03780130dda037400794b705ea1a9400b8015008a10ec00f40138036) (q (ReplayFast.packedGroup 2 0x34004805d0a260004005926106fe01dc1a18065004a0474343807e8013000c0049250801f4944001400980060014000805d001a12c4015834303e90016001925100060164005805d009a00140df8077038a1a6c0d640058006017402680590016028c34d86831c4612bc01b4003800a000c004800f1a52) (ReplayFast.packedGroup 1 0xf3000e000c0048005001a002c0078513000201f403280768017000c9288003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30796 : (runProg 6 (evenMask 217) (s30796,get4 s30796 0) p30796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h76 h84 h86 h88 h90 h102 h104 h106 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s30796 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,Z7193,(R u1 Z4 1)⟩,⟨(R u79 Z792 79),Z4892,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1737,(R Z5723 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2738 113),(R Z6728 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3823,Z7421,(R u1 Z200 1)⟩,⟨Z1094,(R Z5030 u76 76),Z1094,Z1094⟩,⟨(R u40 Z1940 40),Z5931,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2968,Z6839,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z434 65),Z4186,(R Z7664 u116 116),(R u65 Z434 65)⟩,⟨Z1306,(R Z5314 u86 86),Z1306,Z1306⟩,⟨Z2219,Z6162,Z2219,Z2219⟩,⟨(R u127 Z3154 127),Z6944,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,(R Z4733 u76 76),(R Z7788 u116 116),Z669⟩,⟨Z1501,(R (R Z5512 u90 90) u102 102),Z1501,Z1501⟩,⟨(R u49 Z2509 49),Z6514,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),Z7058,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3578,Z7228,(R u65 Z29 65)⟩,⟨(R Z888 u20 20),(R Z4920 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z5794 u102 102),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2779,Z6746,Z2779,Z2779⟩⟩,⟨⟨Z261,Z3868,Z7452,Z261⟩,⟨(R u88 Z1165 88),(R (R Z5074 u86 86) u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 Z2033 40),Z6007,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6862,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z483,(R Z4308 u86 86),Z7692,Z483⟩,⟨Z1382,(R (R Z5343 u86 86) u102 102),Z1382,Z1382⟩,⟨(R u36 Z2256 36),Z6230,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3202,Z6984,Z3202,Z3202⟩⟩,⟨⟨Z705,Z4762,(R Z7841 u116 116),Z705⟩,⟨Z1517,(R Z5540 u90 90),Z1517,Z1517⟩,⟨(R u113 Z2535 113),Z6555,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,Z7106,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,Z7253,(R u65 Z63 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R Z5818 u106 106),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u127 Z2837 127),Z6782,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z3986 u86 86),Z7578,(R (R Z299 u86 86) u102 102)⟩,⟨Z1241,(R Z5114 u90 90),Z1241,Z1241⟩,⟨Z2109,Z6059,Z2109,Z2109⟩,⟨Z3068,Z6884,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z555 79),(R Z4402 u90 90),(R Z7727 u116 116),(R u79 Z555 79)⟩,⟨Z1407,(R (R Z5382 u86 86) u102 102),Z1407,Z1407⟩,⟨Z2339,Z6326,Z2339,Z2339⟩,⟨Z3222,Z7007,Z3222,Z3222⟩⟩,⟨⟨Z723,(R (R Z4817 u90 90) u102 102),Z723,Z723⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5586 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2572 113),Z6623,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3432,Z7128,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,Z7286,(R u65 Z116 65)⟩,⟨Z1048,(R (R Z4995 u76 76) u106 106),Z1048,Z1048⟩,⟨(R Z1922 u102 102),(R Z5850 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2912,Z6820,Z2912,Z2912⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4086 u76 76) u102 102),Z7638,(R u40 Z366 40)⟩,⟨Z1290,(R Z5162 u102 102),Z1290,Z1290⟩,⟨Z2147,Z6106,Z2147,Z2147⟩,⟨Z3110,Z6907,Z3110,Z3110⟩⟩,⟨⟨Z618,Z4522,(R Z7756 u116 116),Z618⟩,⟨Z1470,(R Z5409 u86 86),Z1470,Z1470⟩,⟨(R u112 Z2377 112),(R Z6439 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3242 63),Z7033,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4868 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u88 Z1643 88),Z5644,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2636 113),(R Z6702 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3489,Z7161,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3542,(R Z7199 u116 116),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4901,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5730,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2745 113),Z6732,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3830,Z7429,(R u1 Z213 1)⟩,⟨(R Z1100 u24 24),(R (R Z5037 u76 76) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1944,Z5958,Z1944,Z1944⟩,⟨Z2981,Z6844,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z446 65),(R Z4262 u86 86),Z7677,(R u65 Z446 65)⟩,⟨Z1311,(R (R Z5327 u86 86) u90 90),Z1311,Z1311⟩,⟨Z2229,Z6182,Z2229,Z2229⟩,⟨(R u127 Z3166 127),Z6969,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,(R Z4740 u76 76),Z7796,Z688⟩,⟨Z1505,(R Z5518 u90 90),Z1505,Z1505⟩,⟨(R u49 Z2515 49),(R Z6522 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),Z7071,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R Z7235 u116 116),Z35⟩,⟨Z917,(R (R Z4941 u76 76) u86 86),Z917,Z917⟩,⟨(R u40 (R u36 Z1823 36) 40),(R (R Z5799 u102 102) u106 106),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R Z2801 u86 86),Z6752,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z268,Z3876,(R Z7476 u116 116),Z268⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5081 u86 86) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u40 Z2040 40),(R Z6018 u116 116),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3024 63),Z6872,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4318,Z7696,(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1389,(R Z5352 u86 86),Z1389,Z1389⟩,⟨(R u112 Z2274 112),Z6250,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3210,Z6990,Z3210,Z3210⟩⟩,⟨⟨Z710,(R Z4786 u86 86),(R Z7846 u116 116),Z710⟩,⟨Z1521,(R (R Z5553 u90 90) u102 102),Z1521,Z1521⟩,⟨(R u113 Z2540 113),Z6563,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,Z7112,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,Z7259,(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4976 u76 76) u90 90),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u36 Z1842 36),Z5823,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u127 Z2847 127),(R Z6790 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4002,Z7587,(R u79 Z328 79)⟩,⟨Z1257,Z5125,Z1257,Z1257⟩,⟨(R Z2133 u106 106),Z6067,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3087,Z6891,Z3087,Z3087⟩⟩,⟨⟨Z568,Z4422,Z7732,Z568⟩,⟨(R Z1418 u20 20),(R (R Z5387 u86 86) u102 102),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R Z2347 u111 111),(R Z6339 u116 116),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3226,Z7014,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z730 15),(R Z4824 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5599 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2576 113),(R Z6662 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3437,Z7133,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R Z7291 u116 116),(R u65 Z128 65)⟩,⟨(R Z1070 u86 86),(R Z5007 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1928 40),Z5856,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u49 Z2930 49),Z6825,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4126 u86 86),Z7642,(R u88 Z385 88)⟩,⟨Z1294,Z5166,Z1294,Z1294⟩,⟨Z2151,Z6126,Z2151,Z2151⟩,⟨(R Z3119 u116 116),Z6912,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4592 u102 102),(R Z7760 u116 116),(R u15 Z630 15)⟩,⟨Z1480,(R Z5419 u90 90),Z1480,Z1480⟩,⟨(R (R Z2399 u102 102) u106 106),Z6454,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3250 127),Z7038,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4874 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u88 Z1650 88),(R Z5656 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u36 Z2664 36),Z6710,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3496,Z7165,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,Z7216,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4906 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1808,(R Z5737 u106 106),Z1808,Z1808⟩,⟨Z2768,Z6737,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z227 65),Z3849,Z7434,(R u65 Z227 65)⟩,⟨Z1142,(R Z5044 u76 76),Z1142,Z1142⟩,⟨Z2019,Z5978,Z2019,Z2019⟩,⟨Z2990,Z6850,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z452 65),(R Z4270 u86 86),Z7683,(R u65 Z452 65)⟩,⟨Z1356,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1356,Z1356⟩,⟨(R Z2241 u111 111),Z6195,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3190,Z6973,Z3190,Z3190⟩⟩,⟨⟨Z692,(R Z4746 u76 76),(R Z7815 u116 116),Z692⟩,⟨Z1509,(R (R Z5525 u90 90) u106 106),Z1509,Z1509⟩,⟨(R u113 Z2526 113),Z6535,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),Z7081,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,Z7243,(R u1 Z39 1)⟩,⟨Z937,(R (R Z4949 u76 76) u86 86),Z937,Z937⟩,⟨(R u36 Z1827 36),(R Z5805 u102 102),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6756,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z273,Z3880,(R Z7486 u116 116),Z273⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5093 u102 102),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z6027,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u127 Z3049 127),Z6876,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z512,Z4338,Z7710,Z512⟩,⟨Z1394,(R (R Z5364 u86 86) u102 102),Z1394,Z1394⟩,⟨Z2312,Z6290,Z2312,Z2312⟩,⟨Z3214,Z6995,Z3214,Z3214⟩⟩,⟨⟨Z715,(R (R Z4792 u86 86) u106 106),(R Z7852 u116 116),Z715⟩,⟨Z1530,(R Z5563 u90 90),Z1530,Z1530⟩,⟨(R u49 Z2544 49),(R Z6590 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3376,Z7116,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,Z7268,(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4982 u76 76) u102 102),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1894,Z5831,Z1894,Z1894⟩,⟨Z2855,Z6807,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),(R Z4024 u106 106),Z7596,(R u79 Z340 79)⟩,⟨Z1274,Z5137,Z1274,Z1274⟩,⟨Z2139,Z6082,Z2139,Z2139⟩,⟨Z3094,Z6897,Z3094,Z3094⟩⟩,⟨⟨Z581,Z4470,Z7739,Z581⟩,⟨(R u84 Z1429 84),(R Z5395 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2355,Z6407,Z2355,Z2355⟩,⟨(R u63 Z3232 63),(R Z7024 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4833,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5605,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6678 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,Z7140,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z152,Z3765,Z7332,Z152⟩,⟨Z1075,(R (R Z5021 u76 76) u102 102),Z1075,Z1075⟩,⟨Z1932,Z5867,Z1932,Z1932⟩,⟨(R u113 Z2946 113),Z6829,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z396 88),Z4138,Z7647,(R u88 Z396 88)⟩,⟨Z1298,(R Z5175 u106 106),Z1298,Z1298⟩,⟨Z2155,Z6138,Z2155,Z2155⟩,⟨(R Z3123 u116 116),Z6921,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4612 u102 102),Z7764,(R u79 Z646 79)⟩,⟨Z1491,(R Z5436 u106 106),Z1491,Z1491⟩,⟨(R u112 Z2492 112),Z6474,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u127 Z3256 127),Z7043,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4880,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5688 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),Z6719,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3519,(R Z7170 u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R Z7224 u116 116),(R u65 Z25 65)⟩,⟨Z864,(R (R Z4912 u76 76) u102 102),Z864,Z864⟩,⟨(R Z1813 u100 100),Z5752,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2775,Z6742,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z238 65),Z3861,Z7443,(R u65 Z238 65)⟩,⟨(R u88 Z1158 88),(R Z5054 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5991,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z3013 u90 90),Z6854,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z475,(R Z4290 u86 86),Z7687,Z475⟩,⟨Z1370,(R (R Z5338 u86 86) u90 90),Z1370,Z1370⟩,⟨Z2246,Z6214,Z2246,Z2246⟩,⟨Z3197,(R Z6979 u116 116),Z3197,Z3197⟩⟩,⟨⟨Z697,(R Z4754 u90 90),Z7836,Z697⟩,⟨Z1513,(R (R Z5535 u90 90) u106 106),Z1513,Z1513⟩,⟨(R u113 Z2530 113),Z6547,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),Z7098,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,Z7248,(R u1 Z43 1)⟩,⟨(R u84 Z948 84),(R (R Z4957 u76 76) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z5814 u102 102),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u63 Z2821 63),(R Z6761 u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3886,Z7573,(R Z295 u102 102)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5106 u90 90) u102 102),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2104,Z6042,Z2104,Z2104⟩,⟨(R u127 Z3057 127),Z6880,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4358,Z7723,(R u15 Z519 15)⟩,⟨Z1400,(R Z5368 u86 86),Z1400,Z1400⟩,⟨Z2327,Z6307,Z2327,Z2327⟩,⟨Z3218,Z6999,Z3218,Z3218⟩⟩,⟨⟨Z719,(R Z4804 u102 102),Z719,Z719⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5570 u90 90) u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2548 49),Z6615,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3412,Z7123,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3701,Z7281,(R u1 Z92 1)⟩,⟨Z1037,(R Z4988 u76 76),Z1037,Z1037⟩,⟨Z1912,(R Z5840 u106 106),Z1912,Z1912⟩,⟨(R Z2881 u24 24),(R Z6815 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4060 u76 76) u86 86),Z7626,(R u79 Z346 79)⟩,⟨(R Z1285 u90 90),Z5147,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2143,(R Z6091 u116 116),Z2143,Z2143⟩,⟨Z3100,Z6902,Z3100,Z3100⟩⟩,⟨⟨Z588,Z4494,Z7746,Z588⟩,⟨Z1452,(R (R Z5401 u86 86) u106 106),Z1452,Z1452⟩,⟨Z2365,Z6426,Z2365,Z2365⟩,⟨(R u63 Z3237 63),Z7029,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4852 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1628 u24 24),(R Z5623 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2632 113),(R Z6690 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3463,Z7150,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3794,Z7361,(R u84 Z179 84)⟩,⟨Z1084,(R (R Z5026 u76 76) u102 102),Z1084,Z1084⟩,⟨(R u40 Z1936 40),Z5903,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2955 113),Z6835,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4154 u102 102),Z7651,(R u1 Z415 1)⟩,⟨Z1302,Z5180,Z1302,Z1302⟩,⟨Z2212,Z6154,Z2212,Z2212⟩,⟨(R u63 Z3140 63),Z6936,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4706,Z7768,(R u79 Z657 79)⟩,⟨Z1496,Z5506,Z1496,Z1496⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6494,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7050 u116 116),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4886 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5705,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),Z6723,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3527,Z7187,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,Z7196,(R u1 Z5 1)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4893,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5724 u102 102),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2739 113),Z6729,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3827,Z7422,(R u1 Z201 1)⟩,⟨Z1095,(R Z5031 u76 76),Z1095,Z1095⟩,⟨Z1941,Z5935,Z1941,Z1941⟩,⟨Z2969,Z6840,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z437 65),(R Z4254 u86 86),Z7665,(R u65 Z437 65)⟩,⟨Z1307,(R Z5315 u86 86),Z1307,Z1307⟩,⟨Z2223,Z6166,Z2223,Z2223⟩,⟨(R u127 Z3162 127),Z6945,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,(R (R Z4735 u76 76) u86 86),(R Z7791 u116 116),Z671⟩,⟨Z1502,(R (R Z5514 u90 90) u106 106),Z1502,Z1502⟩,⟨(R u49 Z2510 49),Z6518,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),Z7062,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,Z7229,(R u65 Z31 65)⟩,⟨Z889,(R (R Z4937 u76 76) u86 86),Z889,Z889⟩,⟨(R u36 Z1820 36),(R Z5795 u102 102),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2781,Z6747,Z2781,Z2781⟩⟩,⟨⟨Z262,Z3873,(R Z7458 u116 116),Z262⟩,⟨Z1167,(R Z5076 u86 86),Z1167,Z1167⟩,⟨(R u40 Z2034 40),Z6010,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3018,Z6869,Z3018,Z3018⟩⟩,⟨⟨Z484,(R Z4310 u86 86),Z7693,Z484⟩,⟨Z1383,(R (R Z5345 u86 86) u106 106),Z1383,Z1383⟩,⟨(R u36 Z2257 36),Z6234,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3203,Z6987,Z3203,Z3203⟩⟩,⟨⟨Z706,Z4765,(R Z7843 u116 116),Z706⟩,⟨Z1518,(R Z5541 u90 90),Z1518,Z1518⟩,⟨(R u113 Z2536 113),(R Z6558 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,Z7107,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R Z7254 u116 116),(R u65 Z64 65)⟩,⟨Z969,(R (R Z4971 u76 76) u90 90),Z969,Z969⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z5820 u106 106),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u127 Z2840 127),Z6783,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z300,Z3990,Z7583,Z300⟩,⟨Z1247,Z5116,Z1247,Z1247⟩,⟨Z2121,Z6062,Z2121,Z2121⟩,⟨Z3071,Z6886,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z556 79),(R Z4410 u90 90),Z7728,(R u79 Z556 79)⟩,⟨Z1410,(R (R (R Z5383 u86 86) u102 102) u106 106),Z1410,Z1410⟩,⟨(R Z2342 u111 111),Z6330,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3223,Z7011,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z726 15),(R Z4818 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1553,Z5587,Z1553,Z1553⟩,⟨(R u113 Z2573 113),Z6626,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3433,Z7129,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R Z7287 u116 116),(R u65 Z118 65)⟩,⟨Z1063,(R (R Z5003 u76 76) u102 102),Z1063,Z1063⟩,⟨(R u40 Z1925 40),(R Z5851 u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u49 Z2920 49),Z6821,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4110 u76 76),Z7639,(R Z374 u24 24)⟩,⟨Z1291,(R Z5163 u102 102),Z1291,Z1291⟩,⟨Z2148,Z6110,Z2148,Z2148⟩,⟨Z3113,Z6908,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z620 15),Z4534,Z7757,(R u15 Z620 15)⟩,⟨Z1471,(R Z5415 u86 86),Z1471,Z1471⟩,⟨(R u112 Z2378 112),Z6442,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3247 63),(R Z7034 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4869 u102 102) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u88 Z1646 88),Z5650,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2645 u116 116),(R Z6703 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3491,Z7162,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3553,Z7200,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4902,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1765,(R Z5733 u106 106),Z1765,Z1765⟩,⟨Z2750,Z6733,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),Z3842,Z7430,(R u65 Z221 65)⟩,⟨(R Z1102 u24 24),(R (R Z5039 u76 76) u106 106),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z1977,Z5962,Z1977,Z1977⟩,⟨Z2984,(R Z6845 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z447 65),(R Z4263 u86 86),(R Z7679 u116 116),(R u65 Z447 65)⟩,⟨Z1341,(R (R Z5328 u86 86) u90 90),Z1341,Z1341⟩,⟨Z2235,Z6186,Z2235,Z2235⟩,⟨Z3175,Z6970,Z3175,Z3175⟩⟩,⟨⟨Z689,(R (R Z4742 u76 76) u102 102),(R Z7805 u116 116),Z689⟩,⟨Z1506,(R Z5519 u90 90),Z1506,Z1506⟩,⟨(R u49 Z2518 49),Z6526,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3292 127),Z7077,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,Z7236,(R u1 Z36 1)⟩,⟨Z934,(R (R (R Z4943 u76 76) u86 86) u102 102),Z934,Z934⟩,⟨(R u40 (R u36 Z1824 36) 40),(R (R Z5800 u102 102) u106 106),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6753,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z270,Z3877,Z7481,Z270⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5085 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z6019 u116 116),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u63 Z3025 63),Z6873,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4322,(R Z7702 u116 116),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1390,(R (R Z5354 u86 86) u102 102),Z1390,Z1390⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z6254,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3211,Z6991,Z3211,Z3211⟩⟩,⟨⟨Z711,(R Z4788 u86 86),(R Z7847 u116 116),Z711⟩,⟨Z1522,(R (R Z5556 u90 90) u102 102),Z1522,Z1522⟩,⟨Z2541,Z6566,Z2541,Z2541⟩,⟨Z3352,Z7113,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R Z7262 u116 116),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z4977 u76 76) u90 90),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1871,Z5826,Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z6791,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4006,Z7588,(R u79 Z331 79)⟩,⟨Z1259,Z5127,Z1259,Z1259⟩,⟨(R Z2134 u106 106),Z6070,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3091,Z6893,Z3091,Z3091⟩⟩,⟨⟨Z576,Z4426,Z7736,Z576⟩,⟨(R Z1420 u20 20),(R (R Z5388 u86 86) u102 102),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2348,Z6342,Z2348,Z2348⟩,⟨Z3227,Z7015,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z731 15),(R Z4825 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5600,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2577 113),(R Z6663 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3451,(R Z7134 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,Z7292,(R u65 Z129 65)⟩,⟨(R Z1071 u86 86),(R Z5009 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1929,Z5860,Z1929,Z1929⟩,⟨(R u49 Z2932 49),(R Z6826 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z390,(R Z4127 u86 86),Z7643,Z390⟩,⟨Z1295,Z5167,Z1295,Z1295⟩,⟨Z2152,Z6127,Z2152,Z2152⟩,⟨Z3120,(R Z6914 u116 116),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4593 u102 102) u106 106),Z7761,(R u15 Z632 15)⟩,⟨Z1481,(R Z5420 u90 90),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6455,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),Z7040,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4875 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1655,Z5662,Z1655,Z1655⟩,⟨(R Z2669 u20 20),Z6713,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3498,Z7166,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3561,Z7217,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4907 u76 76) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1809,Z5738,Z1809,Z1809⟩,⟨Z2769,Z6738,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z232 65),Z3854,Z7439,(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),(R Z5045 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2022,Z5982,Z2022,Z2022⟩,⟨Z2992,Z6851,Z2992,Z2992⟩⟩,⟨⟨Z459,(R Z4271 u86 86),Z7684,Z459⟩,⟨Z1361,(R (R Z5334 u86 86) u90 90),Z1361,Z1361⟩,⟨Z2242,Z6198,Z2242,Z2242⟩,⟨Z3194,Z6974,Z3194,Z3194⟩⟩,⟨⟨Z694,(R Z4748 u76 76),(R Z7816 u116 116),Z694⟩,⟨Z1510,(R Z5531 u90 90),Z1510,Z1510⟩,⟨(R u113 Z2527 113),Z6538,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7095,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R Z7245 u116 116),(R u1 Z40 1)⟩,⟨(R Z939 u20 20),(R (R Z4950 u76 76) u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u36 Z1828 36),(R Z5806 u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2806,Z6758,Z2806,Z2806⟩⟩,⟨⟨Z275,Z3881,(R Z7487 u116 116),Z275⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5102 u90 90),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨(R u127 Z3050 127),Z6877,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4342 u106 106),Z7718,(R u15 Z513 15)⟩,⟨Z1395,(R Z5365 u86 86),Z1395,Z1395⟩,⟨Z2318,Z6298,Z2318,Z2318⟩,⟨Z3215,Z6996,Z3215,Z3215⟩⟩,⟨⟨Z716,(R Z4796 u86 86),Z716,Z716⟩,⟨Z1536,(R Z5564 u90 90),Z1536,Z1536⟩,⟨(R u49 Z2545 49),(R Z6591 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3378,Z7117,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z87,Z3665,Z7270,Z87⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4983 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1896,Z5835,Z1896,Z1896⟩,⟨Z2859,Z6808,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),Z4038,(R Z7602 u116 116),(R u79 Z341 79)⟩,⟨Z1280,(R Z5139 u102 102),Z1280,Z1280⟩,⟨Z2140,Z6086,Z2140,Z2140⟩,⟨Z3095,(R Z6898 u116 116),Z3095,Z3095⟩⟩,⟨⟨Z585,(R Z4478 u102 102),Z7740,Z585⟩,⟨(R u84 Z1438 84),(R (R Z5397 u86 86) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2356,Z6410,Z2356,Z2356⟩,⟨(R u63 Z3233 63),Z7026,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4836,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5606,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2607 49),(R Z6679 u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3458,(R Z7142 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3771,(R Z7350 u116 116),(R u36 Z159 36)⟩,⟨Z1081,(R (R (R Z5022 u76 76) u102 102) u106 106),Z1081,Z1081⟩,⟨Z1933,Z5872,Z1933,Z1933⟩,⟨(R u113 Z2947 113),Z6830,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z401 u104 104),Z4142,Z7648,(R Z401 u104 104)⟩,⟨Z1299,(R Z5176 u106 106),Z1299,Z1299⟩,⟨Z2156,Z6139,Z2156,Z2156⟩,⟨Z3124,Z6933,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),Z4697,Z7765,(R u79 Z647 79)⟩,⟨Z1492,(R (R Z5474 u102 102) u106 106),Z1492,Z1492⟩,⟨(R u112 Z2493 112),Z6478,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R u127 Z3257 127),Z7044,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4881,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5691 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2713 49),Z6720,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3521,(R Z7171 u116 116),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,Z7225,(R u65 Z26 65)⟩,⟨(R Z885 u20 20),(R (R Z4914 u76 76) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1814 u100 100),(R (R Z5789 u102 102) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2776,Z6743,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z239 65),Z3863,Z7444,(R u65 Z239 65)⟩,⟨(R u88 Z1159 88),(R Z5055 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5994,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6855,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z478,(R Z4294 u86 86),Z7688,Z478⟩,⟨Z1371,(R (R Z5339 u86 86) u90 90),Z1371,Z1371⟩,⟨(R u36 Z2250 36),Z6218,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3199,Z6980,Z3199,Z3199⟩⟩,⟨⟨Z702,Z4757,(R Z7837 u116 116),Z702⟩,⟨Z1514,(R Z5536 u90 90),Z1514,Z1514⟩,⟨(R u113 Z2531 113),Z6550,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7102,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,Z7249,(R u1 Z44 1)⟩,⟨(R u84 Z949 84),(R (R Z4966 u76 76) u90 90),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u36 Z1832 36),(R Z5815 u102 102),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u63 Z2824 63),Z6762,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z3911 u86 86),(R Z7575 u116 116),(R (R Z296 u86 86) u102 102)⟩,⟨Z1235,(R (R Z5108 u90 90) u106 106),Z1235,Z1235⟩,⟨Z2105,Z6050,Z2105,Z2105⟩,⟨(R u127 Z3061 127),(R Z6881 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4362,(R Z7724 u116 116),(R u15 Z531 15)⟩,⟨Z1401,(R Z5370 u86 86),Z1401,Z1401⟩,⟨Z2328,Z6310,Z2328,Z2328⟩,⟨Z3219,Z7000,Z3219,Z3219⟩⟩,⟨⟨Z720,(R Z4806 u106 106),Z720,Z720⟩,⟨(R Z1549 u90 90),(R (R Z5571 u90 90) u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2549 49),(R Z6618 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3417,(R Z7125 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3703,Z7282,(R u1 Z102 1)⟩,⟨Z1038,(R Z4989 u76 76),Z1038,Z1038⟩,⟨(R Z1918 u102 102),(R Z5841 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u88 Z2889 88),Z6817,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z349,(R Z4062 u76 76),(R Z7631 u116 116),Z349⟩,⟨(R Z1286 u90 90),(R Z5157 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2144,Z6094,Z2144,Z2144⟩,⟨Z3101,Z6904,Z3101,Z3101⟩⟩,⟨⟨Z589,Z4502,Z7747,Z589⟩,⟨Z1464,(R (R Z5402 u86 86) u106 106),Z1464,Z1464⟩,⟨Z2366,Z6430,Z2366,Z2366⟩,⟨(R u63 Z3238 63),Z7030,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4856,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1629,Z5630,Z1629,Z1629⟩,⟨(R u113 Z2633 113),(R Z6691 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3464,Z7158,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3810,(R Z7396 u116 116),(R (R Z189 u76 76) u100 100)⟩,⟨Z1085,(R (R Z5027 u76 76) u102 102),Z1085,Z1085⟩,⟨(R u40 Z1937 40),Z5907,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2956 113),(R Z6836 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4155 u102 102),Z7656,(R u1 Z420 1)⟩,⟨Z1303,Z5184,Z1303,Z1303⟩,⟨Z2214,Z6155,Z2214,Z2214⟩,⟨(R u127 Z3151 127),Z6937,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4722,Z7783,(R u79 Z658 79)⟩,⟨Z1497,Z5508,Z1497,Z1497⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6495,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3264,Z7051,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z786 79),(R Z4887 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5717 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),Z6725,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3528,Z7190,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3539,Z7197,(R u1 Z9 1)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4895,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5725 u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2743 113),Z6730,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3828,Z7423,(R u1 Z207 1)⟩,⟨Z1096,(R Z5034 u76 76),Z1096,Z1096⟩,⟨Z1942,(R Z5943 u116 116),Z1942,Z1942⟩,⟨Z2977,Z6842,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4258 u86 86) u90 90),Z7673,(R u65 Z440 65)⟩,⟨Z1308,(R Z5316 u86 86),Z1308,Z1308⟩,⟨Z2224,Z6170,Z2224,Z2224⟩,⟨(R u127 Z3163 127),Z6959,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z676,(R (R Z4737 u76 76) u90 90),(R Z7794 u116 116),Z676⟩,⟨Z1503,(R Z5515 u90 90),Z1503,Z1503⟩,⟨(R u49 Z2511 49),Z6519,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),Z7069,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3582,Z7233,(R u65 Z32 65)⟩,⟨(R u84 Z906 84),(R (R (R Z4938 u76 76) u86 86) u90 90),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1821 36),(R (R Z5796 u102 102) u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2790,Z6749,Z2790,Z2790⟩⟩,⟨⟨Z263,Z3874,Z7459,Z263⟩,⟨Z1171,(R Z5077 u86 86),Z1171,Z1171⟩,⟨(R u40 (R u36 Z2036 36) 40),Z6011,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u63 Z3019 63),Z6870,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4314 u90 90),(R Z7694 u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨Z1387,(R Z5349 u86 86),Z1387,Z1387⟩,⟨Z2258,Z6242,Z2258,Z2258⟩,⟨Z3208,Z6988,Z3208,Z3208⟩⟩,⟨⟨Z708,Z4767,Z7844,Z708⟩,⟨Z1519,(R (R Z5551 u90 90) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2537 113),(R Z6559 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,Z7108,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,Z7255,(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R (R Z4972 u76 76) u90 90) u106 106),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z5821 u106 106),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u127 Z2841 127),Z6784,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3994 u90 90),(R Z7585 u116 116),(R u15 Z308 15)⟩,⟨Z1248,(R Z5118 u102 102),Z1248,Z1248⟩,⟨(R Z2130 u106 106),Z6063,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3085,Z6889,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z557 79),(R Z4418 u90 90),(R Z7730 u116 116),(R u79 Z557 79)⟩,⟨Z1413,(R (R Z5384 u86 86) u102 102),Z1413,Z1413⟩,⟨(R Z2344 u111 111),Z6334,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3224,Z7012,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4819 u90 90) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5591 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2574 113),Z6654,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3434,Z7131,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,Z7288,(R u65 Z126 65)⟩,⟨Z1064,(R Z5004 u76 76),Z1064,Z1064⟩,⟨(R u40 Z1926 40),Z5854,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u49 Z2921 49),Z6823,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z380,(R Z4114 u76 76),(R Z7640 u116 116),Z380⟩,⟨Z1292,(R Z5164 u102 102),Z1292,Z1292⟩,⟨Z2149,Z6118,Z2149,Z2149⟩,⟨Z3116,Z6909,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z621 15),Z4542,Z7758,(R u15 Z621 15)⟩,⟨Z1478,(R Z5416 u86 86),Z1478,Z1478⟩,⟨Z2384,Z6446,Z2384,Z2384⟩,⟨(R u127 Z3248 127),(R Z7035 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4871 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u88 Z1647 88),Z5652,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u36 Z2655 36),(R Z6706 u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3493,Z7163,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3555,Z7201,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4903,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1774 36),(R Z5735 u106 106),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2753,Z6735,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z225 65),Z3847,(R Z7431 u116 116),(R u65 Z225 65)⟩,⟨Z1129,(R (R Z5040 u76 76) u106 106),Z1129,Z1129⟩,⟨Z2015,Z5966,Z2015,Z2015⟩,⟨Z2987,Z6846,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z449 65),(R Z4266 u86 86),Z7681,(R u65 Z449 65)⟩,⟨Z1343,(R (R Z5329 u86 86) u90 90),Z1343,Z1343⟩,⟨(R Z2238 u111 111),Z6190,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3177,Z6971,Z3177,Z3177⟩⟩,⟨⟨Z690,(R (R Z4744 u76 76) u106 106),Z7810,Z690⟩,⟨Z1507,(R Z5520 u90 90),Z1507,Z1507⟩,⟨(R u49 Z2524 49),Z6530,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7079 u116 116),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,Z7237,(R u1 Z37 1)⟩,⟨Z935,(R (R Z4944 u76 76) u86 86),Z935,Z935⟩,⟨(R u40 (R u36 Z1825 36) 40),(R (R Z5801 u102 102) u106 106),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6754,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z271,Z3878,Z7482,Z271⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5087 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u40 (R u36 Z2043 36) 40),Z6023,(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨(R u63 Z3037 63),Z6874,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4326,Z7708,(R (R Z510 u90 90) u106 106)⟩,⟨Z1392,(R (R Z5356 u86 86) u106 106),Z1392,Z1392⟩,⟨Z2295,(R Z6282 u116 116),Z2295,Z2295⟩,⟨Z3212,Z6992,Z3212,Z3212⟩⟩,⟨⟨Z712,(R (R Z4790 u86 86) u102 102),Z7848,Z712⟩,⟨Z1525,(R (R Z5557 u90 90) u102 102),Z1525,Z1525⟩,⟨(R u49 Z2542 49),Z6567,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,Z7114,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,Z7263,(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z4979 u76 76),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1892,Z5827,Z1892,Z1892⟩,⟨(R u127 Z2850 127),Z6792,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4014 u102 102),Z7592,(R u79 Z334 79)⟩,⟨Z1260,(R Z5129 u102 102),Z1260,Z1260⟩,⟨Z2137,Z6071,Z2137,Z2137⟩,⟨Z3092,Z6895,Z3092,Z3092⟩⟩,⟨⟨Z579,Z4458,Z7737,Z579⟩,⟨(R u84 Z1425 84),(R (R Z5389 u86 86) u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2353,Z6346,Z2353,Z2353⟩,⟨Z3228,Z7022,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z732 15),Z4827,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5601 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2593 u116 116),Z6666,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3452,Z7135,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,Z7296,(R u65 Z130 65)⟩,⟨(R Z1072 u86 86),(R Z5010 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1930,Z5861,Z1930,Z1930⟩,⟨(R u113 Z2940 113),Z6827,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4130,Z7644,(R u88 Z391 88)⟩,⟨Z1296,Z5169,Z1296,Z1296⟩,⟨Z2153,Z6130,Z2153,Z2153⟩,⟨(R Z3121 u116 116),Z6915,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4594 u102 102) u106 106),Z7762,(R u15 Z634 15)⟩,⟨Z1482,(R (R Z5424 u90 90) u106 106),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6462,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),Z7041,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4876 u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5673 u102 102) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,Z6714,Z2700,Z2700⟩,⟨Z3500,(R Z7167 u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,Z7218,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4908 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1810,Z5750,Z1810,Z1810⟩,⟨Z2773,Z6739,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z233 65),Z3858,(R Z7441 u116 116),(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),(R Z5048 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5986,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3002,Z6852,Z3002,Z3002⟩⟩,⟨⟨Z471,(R (R Z4278 u86 86) u102 102),(R Z7685 u116 116),Z471⟩,⟨Z1364,(R (R Z5335 u86 86) u90 90),Z1364,Z1364⟩,⟨(R u36 Z2244 36),Z6202,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3195,Z6977,Z3195,Z3195⟩⟩,⟨⟨Z695,(R Z4749 u76 76),Z7817,Z695⟩,⟨Z1511,(R (R Z5533 u90 90) u102 102),Z1511,Z1511⟩,⟨(R u113 Z2528 113),Z6539,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3297 127),Z7096,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3602,Z7246,(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R (R Z4951 u76 76) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z5808 u102 102),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u63 Z2814 63),Z6759,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z284,Z3884,Z7567,Z284⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5103 u90 90),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2084,Z6034,Z2084,Z2084⟩,⟨(R u127 Z3051 127),(R Z6878 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4346,(R Z7720 u116 116),(R u15 Z517 15)⟩,⟨Z1397,(R (R Z5366 u86 86) u106 106),Z1397,Z1397⟩,⟨Z2319,Z6302,Z2319,Z2319⟩,⟨Z3216,Z6997,Z3216,Z3216⟩⟩,⟨⟨Z717,(R Z4797 u86 86),Z717,Z717⟩,⟨Z1542,(R (R Z5567 u90 90) u106 106),Z1542,Z1542⟩,⟨(R u49 Z2546 49),Z6607,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,Z7118,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3668,Z7278,Z88⟩,⟨Z1023,(R (R Z4984 u76 76) u106 106),Z1023,Z1023⟩,⟨Z1897,Z5836,Z1897,Z1897⟩,⟨Z2860,Z6809,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z343 79),Z4046,Z7604,(R u79 Z343 79)⟩,⟨(R Z1282 u90 90),(R Z5141 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2141,Z6087,Z2141,Z2141⟩,⟨Z3096,Z6899,Z3096,Z3096⟩⟩,⟨⟨Z586,(R Z4486 u106 106),Z7744,Z586⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5398 u86 86) u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2357,Z6411,Z2357,Z2357⟩,⟨(R u63 Z3234 63),Z7027,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4842 u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1606,Z5607,Z1606,Z1606⟩,⟨(R u49 Z2609 49),Z6682,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3460,Z7144,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3773,Z7353,(R Z162 u20 20)⟩,⟨Z1082,(R (R Z5023 u76 76) u102 102),Z1082,Z1082⟩,⟨Z1934,Z5875,Z1934,Z1934⟩,⟨(R u113 Z2952 113),Z6831,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,Z4146,(R Z7649 u116 116),Z406⟩,⟨Z1300,(R Z5177 u106 106),Z1300,Z1300⟩,⟨Z2189,Z6146,Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z6934,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4698,(R Z7766 u116 116),(R u79 Z648 79)⟩,⟨Z1494,(R Z5489 u106 106),Z1494,Z1494⟩,⟨(R u112 Z2499 112),(R Z6482 u116 116),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u127 Z3259 127),Z7047,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4883 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5692 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2718 49),Z6721,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3524,Z7172,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,Z7226,(R u65 Z27 65)⟩,⟨(R Z886 u20 20),(R Z4918 u76 76),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1815 u100 100),(R Z5790 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2777,Z6744,Z2777,Z2777⟩⟩,⟨⟨Z247,Z3864,(R Z7450 u116 116),Z247⟩,⟨(R u88 Z1161 88),(R Z5056 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2029 u111 111),Z5995,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6857,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z480,(R Z4302 u86 86),Z7689,Z480⟩,⟨Z1377,(R Z5340 u86 86),Z1377,Z1377⟩,⟨(R u36 Z2251 36),(R Z6222 u116 116),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3200,Z6981,Z3200,Z3200⟩⟩,⟨⟨Z703,(R Z4759 u102 102),Z7839,Z703⟩,⟨Z1515,(R Z5537 u90 90),Z1515,Z1515⟩,⟨(R u113 Z2533 113),Z6551,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,(R Z7104 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,Z7251,(R u1 Z45 1)⟩,⟨(R u84 Z950 84),(R (R Z4967 u76 76) u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u36 Z1833 36),(R Z5816 u102 102),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u63 Z2826 63),Z6763,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3971,Z7576,(R (R Z297 u86 86) u102 102)⟩,⟨Z1236,(R Z5112 u90 90),Z1236,Z1236⟩,⟨Z2107,Z6054,Z2107,Z2107⟩,⟨(R u127 Z3062 127),(R Z6882 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4366,Z7725,(R u79 Z550 79)⟩,⟨Z1404,(R Z5371 u86 86),Z1404,Z1404⟩,⟨Z2329,Z6311,Z2329,Z2329⟩,⟨Z3220,Z7003,Z3220,Z3220⟩⟩,⟨⟨Z721,(R Z4813 u90 90),Z721,Z721⟩,⟨(R Z1550 u86 86),(R Z5579 u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2550 49),(R Z6619 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3418,Z7126,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3704,(R Z7284 u116 116),(R u1 Z104 1)⟩,⟨Z1044,(R Z4990 u76 76),Z1044,Z1044⟩,⟨(R Z1919 u102 102),(R Z5844 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u88 Z2900 88),Z6818,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z353,(R (R Z4066 u76 76) u90 90),Z7632,Z353⟩,⟨Z1287,(R (R Z5158 u102 102) u106 106),Z1287,Z1287⟩,⟨Z2145,Z6098,Z2145,Z2145⟩,⟨Z3107,Z6905,Z3107,Z3107⟩⟩,⟨⟨Z590,Z4506,Z7754,Z590⟩,⟨Z1465,(R Z5405 u86 86),Z1465,Z1465⟩,⟨Z2367,Z6434,Z2367,Z2367⟩,⟨(R u63 Z3239 63),(R Z7031 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4857,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1630 u24 24),(R Z5635 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),Z6695,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,Z7159,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z194,Z3813,Z7411,Z194⟩,⟨Z1086,(R (R Z5028 u76 76) u102 102),Z1086,Z1086⟩,⟨(R u40 Z1938 40),Z5911,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2958 113),Z6837,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4178,(R Z7657 u116 116),(R u1 Z423 1)⟩,⟨Z1304,Z5192,Z1304,Z1304⟩,⟨Z2217,(R Z6158 u116 116),Z2217,Z2217⟩,⟨(R u127 Z3152 127),Z6941,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4726,(R Z7784 u116 116),(R u79 Z659 79)⟩,⟨Z1499,(R Z5509 u90 90),Z1499,Z1499⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6502,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u63 Z3265 63),Z7052,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4888 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1712,(R (R Z5718 u102 102) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2732 113),Z6726,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3531,Z7191,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3540,Z7198,(R u1 Z11 1)⟩,⟨Z811,Z4896,Z811,Z811⟩,⟨(R (R Z1762 u100 100) u106 106),Z5727,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2744 113),Z6731,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3829,Z7424,(R u1 Z211 1)⟩,⟨(R Z1098 u24 24),(R (R Z5036 u76 76) u106 106),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z1943,Z5947,Z1943,Z1943⟩,⟨Z2978,Z6843,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4259 u86 86) u90 90),Z7674,(R u65 Z441 65)⟩,⟨Z1310,(R Z5324 u86 86),Z1310,Z1310⟩,⟨Z2225,Z6174,Z2225,Z2225⟩,⟨(R u127 Z3164 127),Z6960,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z685,(R Z4738 u76 76),(R Z7795 u116 116),Z685⟩,⟨Z1504,(R Z5516 u90 90),Z1504,Z1504⟩,⟨(R u49 Z2514 49),(R Z6521 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),Z7070,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,Z7234,(R u65 Z34 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4939 u76 76) u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u36 Z1822 36),(R (R Z5797 u102 102) u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2800 u102 102),Z6751,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z267,Z3875,Z7466,Z267⟩,⟨Z1181,(R (R Z5079 u86 86) u102 102),Z1181,Z1181⟩,⟨(R u40 (R u36 Z2037 36) 40),Z6014,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u63 Z3023 63),(R Z6871 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4315 u90 90),Z7695,(R (R Z507 u76 76) u106 106)⟩,⟨Z1388,(R Z5350 u86 86),Z1388,Z1388⟩,⟨(R u36 Z2262 36),Z6246,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3209,(R Z6989 u116 116),Z3209,Z3209⟩⟩,⟨⟨Z709,(R (R Z4785 u86 86) u90 90),Z7845,Z709⟩,⟨Z1520,(R (R (R Z5552 u90 90) u102 102) u106 106),Z1520,Z1520⟩,⟨(R u113 Z2538 113),Z6562,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,Z7110,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,Z7256,(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4973 u76 76) u90 90),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u36 Z1838 36),(R Z5822 u106 106),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u127 Z2846 127),Z6788,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3998,Z7586,(R u15 Z320 15)⟩,⟨Z1256,(R Z5120 u106 106),Z1256,Z1256⟩,⟨(R Z2131 u106 106),Z6066,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3086,Z6890,Z3086,Z3086⟩⟩,⟨⟨(R Z562 u76 76),(R Z4419 u90 90),(R Z7731 u116 116),(R Z562 u76 76)⟩,⟨(R Z1415 u20 20),(R (R Z5385 u86 86) u102 102),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R Z2345 u111 111),(R Z6338 u116 116),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3225,(R Z7013 u116 116),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z728 15),(R Z4823 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5597,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),Z6659,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3436,Z7132,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R Z7290 u116 116),(R u65 Z127 65)⟩,⟨Z1065,(R (R Z5005 u76 76) u106 106),Z1065,Z1065⟩,⟨(R u40 Z1927 40),Z5855,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u49 Z2927 49),Z6824,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4118 u76 76),Z7641,(R u88 Z382 88)⟩,⟨Z1293,(R Z5165 u106 106),Z1293,Z1293⟩,⟨Z2150,Z6122,Z2150,Z2150⟩,⟨(R Z3118 u116 116),Z6911,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z622 15),Z4550,Z7759,(R u15 Z622 15)⟩,⟨Z1479,(R Z5417 u86 86),Z1479,Z1479⟩,⟨(R u112 Z2390 112),Z6450,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3249 127),Z7036,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4873 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u88 Z1649 88),(R Z5654 u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u36 Z2661 36),(R Z6707 u116 116),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3495,(R Z7164 u116 116),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3557,Z7215,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4905 u76 76) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1783,(R Z5736 u106 106),Z1783,Z1783⟩,⟨Z2767,Z6736,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z226 65),Z3848,Z7432,(R u65 Z226 65)⟩,⟨Z1141,(R Z5042 u76 76),Z1141,Z1141⟩,⟨Z2016,Z5970,Z2016,Z2016⟩,⟨Z2989,Z6847,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z450 65),(R Z4267 u86 86),(R Z7682 u116 116),(R u65 Z450 65)⟩,⟨Z1355,(R (R (R Z5331 u86 86) u90 90) u102 102),Z1355,Z1355⟩,⟨(R Z2240 u111 111),Z6194,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3188,Z6972,Z3188,Z3188⟩⟩,⟨⟨Z691,(R Z4745 u76 76),Z7813,Z691⟩,⟨Z1508,(R Z5521 u90 90),Z1508,Z1508⟩,⟨(R u113 Z2525 113),Z6534,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3294 127),Z7080,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,Z7238,(R u1 Z38 1)⟩,⟨Z936,(R (R (R Z4945 u76 76) u86 86) u106 106),Z936,Z936⟩,⟨(R u36 Z1826 36),(R Z5802 u102 102),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6755,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z272,Z3879,Z7484,Z272⟩,⟨(R u88 Z1217 88),(R Z5088 u90 90),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u40 Z2046 40),Z6026,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3045 127),(R Z6875 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4334 u102 102),(R Z7709 u116 116),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1393,(R Z5362 u86 86),Z1393,Z1393⟩,⟨Z2300,Z6286,Z2300,Z2300⟩,⟨Z3213,Z6993,Z3213,Z3213⟩⟩,⟨⟨Z714,(R Z4791 u86 86),(R Z7850 u116 116),Z714⟩,⟨Z1529,(R (R Z5558 u90 90) u102 102),Z1529,Z1529⟩,⟨(R u49 Z2543 49),Z6579,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,(R Z7115 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,Z7264,(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),(R Z4980 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1893,Z5830,Z1893,Z1893⟩,⟨(R u127 Z2852 127),Z6806,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4022 u106 106),(R Z7594 u116 116),(R u79 Z335 79)⟩,⟨Z1273,(R Z5131 u106 106),Z1273,Z1273⟩,⟨Z2138,Z6078,Z2138,Z2138⟩,⟨Z3093,Z6896,Z3093,Z3093⟩⟩,⟨⟨Z580,Z4466,(R Z7738 u116 116),Z580⟩,⟨Z1427,(R Z5394 u86 86),Z1427,Z1427⟩,⟨Z2354,Z6406,Z2354,Z2354⟩,⟨Z3229,Z7023,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z734 15),(R Z4831 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5603,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z6674,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3454,Z7136,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z7321,Z141⟩,⟨(R Z1074 u86 86),(R Z5011 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1931,Z5866,Z1931,Z1931⟩,⟨(R u113 Z2943 113),Z6828,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4134 u90 90),Z7646,(R u88 Z393 88)⟩,⟨Z1297,(R Z5173 u106 106),Z1297,Z1297⟩,⟨Z2154,Z6131,Z2154,Z2154⟩,⟨(R Z3122 u116 116),Z6916,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4610 u102 102),(R Z7763 u116 116),(R u79 Z645 79)⟩,⟨Z1490,(R Z5430 u90 90),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6471,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),Z7042,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4877,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5679 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),Z6716,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,Z7169,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,Z7222,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4910 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1812 u100 100),Z5751,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2774,Z6740,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z237 65),Z3860,Z7442,(R u65 Z237 65)⟩,⟨(R u88 Z1156 88),(R Z5049 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5990,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z3012 u106 106),(R Z6853 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z472,(R (R Z4286 u86 86) u106 106),(R Z7686 u116 116),Z472⟩,⟨Z1369,(R (R Z5337 u86 86) u90 90),Z1369,Z1369⟩,⟨Z2245,Z6210,Z2245,Z2245⟩,⟨Z3196,Z6978,Z3196,Z3196⟩⟩,⟨⟨Z696,(R Z4752 u86 86),Z7833,Z696⟩,⟨Z1512,(R Z5534 u90 90),Z1512,Z1512⟩,⟨(R u113 Z2529 113),Z6546,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7097,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,Z7247,(R u1 Z42 1)⟩,⟨(R Z941 u20 20),(R (R Z4952 u76 76) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z5809 u102 102),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u63 Z2815 63),Z6760,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3885,Z7568,(R Z294 u86 86)⟩,⟨(R u88 Z1228 88),(R Z5104 u90 90),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2096,Z6038,Z2096,Z2096⟩,⟨(R u127 Z3056 127),Z6879,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4350,Z7722,(R u15 Z518 15)⟩,⟨Z1398,(R Z5367 u86 86),Z1398,Z1398⟩,⟨Z2326,Z6306,Z2326,Z2326⟩,⟨Z3217,(R Z6998 u116 116),Z3217,Z3217⟩⟩,⟨⟨Z718,(R Z4798 u86 86),Z718,Z718⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5569 u90 90) u106 106),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2547 49),Z6610,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,Z7119,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3697,(R Z7280 u116 116),(R u1 Z91 1)⟩,⟨Z1025,(R Z4986 u76 76),Z1025,Z1025⟩,⟨Z1911,(R Z5838 u106 106),Z1911,Z1911⟩,⟨(R u40 Z2871 40),Z6813,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4058 u76 76) u86 86),(R Z7624 u116 116),(R u79 Z344 79)⟩,⟨(R Z1283 u90 90),Z5146,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2142,(R Z6090 u116 116),Z2142,Z2142⟩,⟨Z3097,Z6900,Z3097,Z3097⟩⟩,⟨⟨Z587,Z4490,(R Z7745 u116 116),Z587⟩,⟨Z1447,(R (R Z5400 u86 86) u106 106),Z1447,Z1447⟩,⟨Z2358,Z6418,Z2358,Z2358⟩,⟨(R u63 Z3235 63),(R Z7028 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4850 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1627 u24 24),(R (R Z5618 u102 102) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2610 49),Z6686,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,(R Z7149 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3774,Z7356,(R u84 Z173 84)⟩,⟨Z1083,(R (R Z5024 u76 76) u102 102),Z1083,Z1083⟩,⟨(R u40 Z1935 40),Z5879,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2953 113),Z6834,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4153 u102 102),Z7650,(R u1 Z414 1)⟩,⟨Z1301,Z5178,Z1301,Z1301⟩,⟨Z2191,Z6150,Z2191,Z2191⟩,⟨(R u63 Z3128 63),Z6935,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4699,(R Z7767 u116 116),(R u79 Z656 79)⟩,⟨Z1495,(R Z5491 u106 106),Z1495,Z1495⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6486,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u127 Z3261 127),Z7048,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4884 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5700,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),Z6722,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3525,(R Z7185 u116 116),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,Z7227,(R u65 Z28 65)⟩,⟨(R Z887 u20 20),(R Z4919 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1817,(R Z5793 u102 102),Z1817,Z1817⟩,⟨Z2778,(R Z6745 u116 116),Z2778,Z2778⟩⟩,⟨⟨Z250,Z3866,Z7451,Z250⟩,⟨(R u88 Z1162 88),(R Z5073 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 (R u36 Z2031 36) 40),Z6006,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6861,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z481,(R Z4306 u86 86),Z7691,Z481⟩,⟨Z1381,(R Z5341 u86 86),Z1381,Z1381⟩,⟨Z2252,Z6226,Z2252,Z2252⟩,⟨Z3201,Z6982,Z3201,Z3201⟩⟩,⟨⟨Z704,(R Z4761 u106 106),(R Z7840 u116 116),Z704⟩,⟨Z1516,(R Z5539 u90 90),Z1516,Z1516⟩,⟨(R u113 Z2534 113),Z6554,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,Z7105,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,Z7252,(R u65 Z62 65)⟩,⟨(R u84 Z951 84),(R (R Z4968 u76 76) u90 90),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u36 Z1834 36),(R Z5817 u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2834 127),Z6781,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3978,Z7577,(R (R Z298 u86 86) u102 102)⟩,⟨Z1238,(R Z5113 u90 90),Z1238,Z1238⟩,⟨Z2108,Z6058,Z2108,Z2108⟩,⟨(R u127 Z3063 127),Z6883,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4374 u90 90),Z7726,(R u79 Z551 79)⟩,⟨Z1406,(R Z5372 u86 86),Z1406,Z1406⟩,⟨Z2330,Z6318,Z2330,Z2330⟩,⟨Z3221,(R Z7006 u116 116),Z3221,Z3221⟩⟩,⟨⟨Z722,(R Z4815 u90 90),Z722,Z722⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5584 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2551 49),Z6622,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3420,Z7127,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3706,Z7285,(R u65 Z115 65)⟩,⟨Z1046,(R (R Z4993 u76 76) u102 102),Z1046,Z1046⟩,⟨(R Z1920 u102 102),(R Z5845 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6819,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4074 u76 76),Z7633,(R u40 Z357 40)⟩,⟨Z1289,(R Z5159 u102 102),Z1289,Z1289⟩,⟨Z2146,Z6102,Z2146,Z2146⟩,⟨Z3109,Z6906,Z3109,Z3109⟩⟩,⟨⟨Z591,Z4510,Z7755,Z591⟩,⟨Z1469,(R Z5406 u86 86),Z1469,Z1469⟩,⟨Z2368,(R Z6438 u116 116),Z2368,Z2368⟩,⟨(R u63 Z3241 63),Z7032,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4858,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1631 u24 24),(R Z5636 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2635 113),Z6698,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3488,(R Z7160 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3817,Z7412,(R u1 Z195 1)⟩,⟨Z1093,(R (R Z5029 u76 76) u106 106),Z1093,Z1093⟩,⟨(R u40 Z1939 40),Z5915,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2965,Z6838,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z4182,Z7663,(R u1 Z426 1)⟩,⟨Z1305,(R (R Z5313 u86 86) u90 90),Z1305,Z1305⟩,⟨Z2218,(R Z6159 u116 116),Z2218,Z2218⟩,⟨(R u127 Z3153 127),(R Z6943 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4730,Z7785,(R u79 Z660 79)⟩,⟨Z1500,(R Z5510 u90 90),Z1500,Z1500⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6510,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u63 Z3266 63),Z7057,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4889,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u36 Z1723 36),(R Z5722 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2733 113),Z6727,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3533,Z7192,Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30796 ok30796)
