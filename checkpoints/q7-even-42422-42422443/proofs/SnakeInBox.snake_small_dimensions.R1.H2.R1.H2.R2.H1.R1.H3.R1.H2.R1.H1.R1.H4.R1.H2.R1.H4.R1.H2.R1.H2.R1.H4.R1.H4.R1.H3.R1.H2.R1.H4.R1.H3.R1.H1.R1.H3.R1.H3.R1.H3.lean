import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s22817 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277173) (lf 90117) (lf 90117)) (node (lf 1351821) (lf 7527109337371195686940) (lf 1351821) (lf 1351821)) (node (lf 7583932433) (lf 13556768842) (lf 7583932433) (lf 7583932433)) (node (lf 16980549875) (lf 127555295051826) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624254603) (lf 109964249595944) (lf 13624254603) (lf 13624254603)) (node (lf 134702322458773) (lf 1008905279020367918) (lf 134702322458773) (lf 134702322458773)) (node (lf 138003542139091) (lf 9002857859474782650376) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 134155988795496) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691175955) (lf 112163273179212) (lf 3691175955) (lf 3691175955)) (node (lf 68723570810909) (lf 8265123229802647207990) (lf 68723570810909) (lf 68723570810909)) (node (lf 106994141370981130044981282) (lf 103364025614356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293449)) (node (node (lf 86441664369572614215221262) (lf 98963563118608) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15570903176) (lf 1008926170815397978) (lf 15570903176) (lf 15570903176)) (node (lf 136355080093924) (lf 1098968476817227812) (lf 136355080093924) (lf 136355080093924)) (lf 3309885))) (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 100617462112403) (lf 8265123215508996046876) (lf 100617462112403) (lf 100617462112403)) (node (lf 16309248211) (lf 1099000917913403462) (lf 16309248211) (lf 16309248211)) (node (lf 16712130803) (lf 115461069619256) (lf 16712130803) (lf 16712130803))) (node (node (lf 13758472331) (lf 10939662382) (lf 13758472331) (lf 13758472331)) (node (lf 135802102669491) (lf 1135024762163740718) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605901) (lf 6567788564747913576460) (lf 68725718605901) (lf 68725718605901)) (lf 139104127525053)) (node (node (lf 10067542152) (lf 1117012567442522202) (lf 10067542152) (lf 10067542152)) (node (lf 16980091061) (lf 8265060189303468556360) (lf 16980091061) (lf 16980091061)) (node (lf 8929278100447367282850) (lf 6567788577942053109796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391773)) (node (node (lf 1368227) (lf 927851479636181008) (lf 1368227) (lf 1368227)) (node (lf 8043708269824413548682) (lf 14966423564) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224444023324234301610) (lf 6936804525309719674918) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227987))) (node (node (node (lf 11074117765) (lf 102265520603152) (lf 11074117765) (lf 11074117765)) (node (lf 64325524299827) (lf 98963563118632) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426915254343) (lf 6936714436824497684488) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445950943288) (lf 129754989428796) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570207763) (lf 918834390481076278) (lf 5570207763) (lf 5570207763)) (node (lf 12416639157) (lf 7896107282434980642868) (lf 12416639157) (lf 12416639157)) (node (lf 15101304989) (lf 129751768203276) (lf 15101304989) (lf 15101304989)) (lf 2056439)) (node (node (lf 12550627467) (lf 837755296490422288) (lf 12550627467) (lf 12550627467)) (node (lf 56630687948871) (lf 9150593976835685220424) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449944167) (lf 97867541135396) (lf 7449944167) (lf 7449944167)) (lf 3326247)) (node (node (lf 127005875298439) (lf 981902372551442448) (lf 127005875298439) (lf 127005875298439)) (node (lf 121509793849485) (lf 14966620196) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449960495) (lf 129753513033766) (lf 7449960495) (lf 7449960495)) (lf 3539291))) (node (node (node (lf 7305658333200028598407) (lf 810733699330375708) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103916265447603) (lf 112157702848552) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526426882121) (lf 8707610875103090622472) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615675) (lf 134153707094086) (lf 8389615675) (lf 8389615675))) (node (node (lf 1243022086335799314) (lf 102265521045562) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 103916399648939) (lf 1008905280094470196) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 8560036929110215540756) (lf 1843297) (lf 1843297)) (lf 2105597)) (node (node (lf 121508719730837) (lf 7516520464) (lf 121508719730837) (lf 121508719730837)) (node (lf 8486466154191170060422) (lf 9150593979034708475980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 8117414159328276348964) (lf 1908841) (lf 1908841)) (lf 3162419)) (node (node (lf 10920940896786378440740) (lf 1116978477548240924) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1071978770998050958) (lf 14966734898) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662547) (lf 9003056036550084984874) (lf 16443662547) (lf 16443662547)) (lf 3211625)))) (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (node (lf 1941645) (lf 9150485866255372320796) (lf 1941645) (lf 1941645)) (node (lf 7584096273) (lf 14966997074) (lf 7584096273) (lf 7584096273)) (node (lf 136905641205941) (lf 9002956961756329164850) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624369291) (lf 123158389325864) (lf 13624369291) (lf 13624369291)) (node (lf 9002839869819446395028) (lf 100063074762798) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 138003542139035) (lf 129751499767816) (lf 138003542139035) (lf 138003542139035)) (lf 114852675792889672121417788)) (node (node (lf 1237139) (lf 1008919579315667022) (lf 1237139) (lf 1237139)) (node (lf 12685107357) (lf 9298167919530025418806) (lf 12685107357) (lf 12685107357)) (node (lf 1876163) (lf 108861583835156) (lf 1876163) (lf 1876163)) (lf 3326221)) (node (node (lf 1237135) (lf 918834384642424848) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385855918146) (lf 1117015860944175200) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136355080077512) (lf 9003056033251550101540) (lf 136355080077512) (lf 136355080077512)) (lf 3227975))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 6863008549520194945170) (lf 1008892085954936860) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832787605) (lf 6124949611188743929864) (lf 14832787605) (lf 14832787605)) (node (lf 16577880279) (lf 129754720993336) (lf 16577880279) (lf 16577880279))) (node (node (lf 918820095354028164) (lf 918833290969448500) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135801968418983) (lf 1135030259721961518) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555702301) (lf 8560036924712169029644) (lf 53332555702301) (lf 53332555702301)) (lf 9445872513899808129212)) (node (node (lf 1269787) (lf 1117015863829921888) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 8265069196502723313736) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 7453232293481722200100) (lf 7047258149) (lf 7047258149)) (lf 3359007)) (node (node (lf 29139809902597) (lf 1117002666804314128) (lf 29139809902597) (lf 29139809902597)) (node (lf 1679437) (lf 1004392886789505044) (lf 1679437) (lf 1679437)) (node (lf 13429734148749317144652) (lf 8560118003799113007142) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3424599))) (node (node (node (lf 2617319431) (lf 113262784528400) (lf 2617319431) (lf 2617319431)) (node (lf 33538930286629) (lf 100063074762792) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 8117306057544056471560) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955257345633878072) (lf 990895278289256508) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10403094675) (lf 1008913531129298998) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 7600977391653600460852) (lf 16711622839) (lf 16711622839)) (node (lf 16980353181) (lf 6125057704176870785044) (lf 16980353181) (lf 16980353181)) (lf 2023647)) (node (node (lf 1286173) (lf 1008892084880637968) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 9298276015816687157320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798663) (lf 8117369123332002562084) (lf 7986798663) (lf 7986798663)) (lf 3522857)) (node (node (lf 1035927981061849222) (lf 119854284357648) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472097464460) (lf 1099000915631702052) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131407344877774) (lf 8707908129171172032550) (lf 131407344877774) (lf 131407344877774)) (lf 3318163))) (node (node (node (lf 9740205152082650513412) (lf 918841536836894748) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915996995733) (lf 113257214492712) (lf 103915996995733) (lf 103915996995733)) (node (lf 1549304248486510664) (lf 97865662087176) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16980599003) (lf 127556905664586) (lf 16980599003) (lf 16980599003))) (node (node (lf 12147925139) (lf 963880284506996808) (lf 12147925139) (lf 12147925139)) (node (lf 138001260109995) (lf 8264979114614571089974) (lf 138001260109995) (lf 138001260109995)) (node (lf 8657838169) (lf 6789203541226405904404) (lf 8657838169) (lf 8657838169)) (lf 3162371)) (node (node (lf 990895282651873420) (lf 112155286683664) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7047028807) (lf 963883577471844430) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642313) (lf 108862657576996) (lf 66528037642313) (lf 66528037642313)) (lf 3375413)) (node (node (lf 32438747488267) (lf 85769423536156) (lf 32438747488267) (lf 32438747488267)) (node (lf 5302231057) (lf 12348809272) (lf 5302231057) (lf 5302231057)) (node (lf 16846315731) (lf 7748461271151486107698) (lf 16846315731) (lf 16846315731)) (lf 3178861)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594852366) (lf 8265060165114212745244) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512453668972421186) (lf 14967079004) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16443547829) (lf 103366441533496) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944059559947) (lf 136350381572136) (lf 15944059559947) (lf 15944059559947)) (node (lf 65424633258007) (lf 102262098051118) (lf 65424633258007) (lf 65424633258007)) (node (lf 8191345281055680184474) (lf 8707908112678497615880) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139105067180253)) (node (node (lf 14429642899) (lf 1008923975214694486) (lf 14429642899) (lf 14429642899)) (node (lf 16980091067) (lf 900822187572265018) (lf 16980091067) (lf 16980091067)) (node (lf 1892547) (lf 127553281785876) (lf 1892547) (lf 1892547)) (lf 3490065)) (node (node (lf 6509830173) (lf 1008906378532012048) (lf 6509830173) (lf 6509830173)) (node (lf 120410416455883) (lf 1004392885984198664) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040960235) (lf 8560054953404329705510) (lf 16040960235) (lf 16040960235)) (lf 3244363))) (node (node (node (lf 2483101701) (lf 89620666875920) (lf 2483101701) (lf 2483101701)) (node (lf 8929061901273685835922) (lf 1134992876326748188) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14765670548) (lf 8559919828922833928200) (lf 14765670548) (lf 14765670548)) (node (lf 16577650871) (lf 8707908139066776682552) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 1008905283517022260) (lf 13892706439) (lf 13892706439)) (node (lf 1107986675685179542) (lf 6863008549512073887796) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101305051) (lf 8560117989505461846028) (lf 15101305051) (lf 15101305051)) (lf 1007735)) (node (node (lf 3959644171) (lf 136352529055856) (lf 3959644171) (lf 3959644171)) (node (lf 17181409464) (lf 963880278936961096) (lf 17181409464) (lf 17181409464)) (node (lf 15906709733) (lf 8560036937906308562980) (lf 15906709733) (lf 15906709733)) (lf 3522847)) (node (node (lf 10773348921001831055364) (lf 1008918473160097808) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59929625469003) (lf 9932890132) (lf 59929625469003) (lf 59929625469003)) (node (lf 16980484331) (lf 846767995316830246) (lf 16980484331) (lf 16980484331)) (lf 3277145))) (node (node (node (lf 10134560903) (lf 13087146000) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864357) (lf 918844280247222312) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 6272640657369000624136) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284712) (lf 9003002003250161090620) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161207443) (lf 1116999922186387510) (lf 14161207443) (lf 14161207443)) (node (lf 2039993) (lf 9298077846437966217268) (lf 2039993) (lf 2039993)) (node (lf 794719) (lf 90169885884436) (lf 794719) (lf 794719)) (lf 8658067577)) (node (node (lf 51131384569877) (lf 100059182333968) (lf 51131384569877) (lf 51131384569877)) (node (lf 113812943986823) (lf 8043744298613848326220) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257863) (lf 101166076067876) (lf 15638257863) (lf 15638257863)) (lf 3309867)) (node (node (lf 57727112241189) (lf 1135030259721961488) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028197556295) (lf 11140849702) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323242088) (lf 8560118005998136262698) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490145))) (node (node (node (lf 109960357789828) (lf 1008892084880957468) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702322573461) (lf 1008926169741606952) (lf 134702322573461) (lf 134702322573461)) (node (lf 67626206978123) (lf 6936804508817045258248) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 129756465823826) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537312389) (lf 109958679560259) (lf 10537312389) (lf 10537312389)) (node (lf 1126003273486450858) (lf 9150485880549023481910) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140752589668572) (lf 7748434233061047418900) (lf 140752589668572) (lf 140752589668572)) (lf 3285391)) (node (node (lf 516129) (lf 136347495284752) (lf 516129) (lf 516129)) (node (lf 7047159881) (lf 9150593980134220103758) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205487820872) (lf 127554355527716) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3506487)) (node (node (lf 12550758539) (lf 7527082315773431414812) (lf 12550758539) (lf 12550758539)) (node (lf 7584096335) (lf 1099000916973879352) (lf 7584096335) (lf 7584096335)) (node (lf 2007157) (lf 846774592386596914) (lf 2007157) (lf 2007157)) (lf 3342701)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 30240126951443) (lf 927827292662120476) (lf 30240126951443) (lf 30240126951443)) (node (lf 102158438020456222074355730) (lf 15839518828) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 8707709980683172020280) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887797112474236461066) (lf 107214463729710) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 93696104730989123407855638) (lf 1135017065582231598) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 6789140486433576091660) (lf 1810525) (lf 1810525)) (lf 141304224653533)) (node (node (lf 12416376981) (lf 1135024766928781398) (lf 12416376981) (lf 12416376981)) (node (lf 1548445) (lf 927843785336537146) (lf 1548445) (lf 1548445)) (node (lf 1925283) (lf 1062930883168370708) (lf 1925283) (lf 1925283)) (lf 3277077)) (node (node (lf 319523) (lf 981886979388424208) (lf 319523) (lf 319523)) (node (lf 120410416439435) (lf 122604674023432) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943787) (lf 7453286337776762372134) (lf 16040943787) (lf 16040943787)) (lf 3178833))) (node (node (node (lf 9463472261) (lf 98966985670672) (lf 9463472261) (lf 9463472261)) (node (lf 31339638579221) (lf 837768490630152232) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 6125057697579801018376) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 115461338054716) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2214731789) (lf 98963563241524) (lf 2214731789) (lf 2214731789)) (node (lf 66524279136309) (lf 7379535397975390371892) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733389981) (lf 115458116829196) (lf 121510733389981) (lf 121510733389981)) (lf 2105595)) (node (node (lf 12550643867) (lf 1135043453861691459) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 981894677446475848) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 8560054952304818077732) (lf 15906676901) (lf 15906676901)) (lf 3260709)) (node (node (lf 1026919682161262724) (lf 1008919572671741968) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6241755149) (lf 1004400584444756004) (lf 6241755149) (lf 6241755149)) (node (lf 16980484301) (lf 9002857875967457067046) (lf 16980484301) (lf 16980484301)) (lf 3391835))) (node (node (node (lf 13355835527) (lf 138551552344080) (lf 13355835527) (lf 13355835527)) (node (lf 64325524299797) (lf 1117002666804314152) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553853078) (lf 91268592222216) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315186360) (lf 115462009143366) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 7748434236364146507923) (lf 918841538850160698) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 67624059232299) (lf 8265105214304626065460) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843423) (lf 6567788569145960087572) (lf 1843423) (lf 1843423)) (lf 8658034785)) (node (node (lf 85837127663781805736280076) (lf 113254932480016) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393151111) (lf 981896876469731404) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 8707691955289546227748) (lf 16577781959) (lf 16577781959)) (lf 3440943)) (node (node (lf 31338833158153) (lf 900805692213231644) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717199) (lf 11409285162) (lf 131405532717199) (lf 131405532717199)) (node (lf 7718199347) (lf 11409227818) (lf 7718199347) (lf 7718199347)) (lf 3195235))) (node (node (node (lf 5033517067) (lf 1116999920441557020) (lf 5033517067) (lf 5033517067)) (node (lf 101716973625493) (lf 1117015860944044072) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608357357961242) (lf 103363220307976) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 15838576728) (lf 2072701) (lf 2072701))) (node (node (lf 1220741) (lf 981896882039767116) (lf 1220741) (lf 1220741)) (node (lf 1548349) (lf 8265069186607118663734) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 9002812830075578630164) (lf 942181) (lf 942181)) (lf 3350935)) (node (node (lf 778267) (lf 927840484519739408) (lf 778267) (lf 778267)) (node (lf 128106595147913) (lf 8265123247394833252438) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205353373736) (lf 8707773020082839044132) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3391803)) (node (node (lf 1548459) (lf 7379517370382741323804) (lf 1548459) (lf 1548459)) (node (lf 7583932489) (lf 1004418178241675324) (lf 7583932489) (lf 7583932489)) (node (lf 13724936101522781798452) (lf 108863597101106) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3309941) (lf 155653) (lf 155653)) (node (lf 1941669) (lf 8043681221830785957916) (lf 1941669) (lf 1941669)) (node (lf 7584096329) (lf 14966931530) (lf 7584096329) (lf 7584096329)) (node (lf 16443662517) (lf 129754318340146) (lf 16443662517) (lf 16443662517))) (node (node (lf 11476787339) (lf 112161125400616) (lf 11476787339) (lf 11476787339)) (node (lf 6936804533563976614036) (lf 98963563118638) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510733439131) (lf 108860778528776) (lf 121510733439131) (lf 121510733439131)) (node (lf 68726792364093) (lf 134156257230956) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691175943) (lf 1117004870861127756) (lf 3691175943) (lf 3691175943)) (node (lf 1423171021246464028) (lf 9150566945342316298294) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1892581) (lf 846758099712180244) (lf 1892581) (lf 1892581)) (lf 3178765)) (node (node (lf 1269911) (lf 1116991671687872528) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 9298167939321234718810) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 8560280132286187012132) (lf 128108541542600) (lf 128108541542600)) (lf 3350935))) (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 102816485367955) (lf 981870488190664732) (lf 102816485367955) (lf 102816485367955)) (node (lf 14698569875) (lf 1062972121162809418) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 12348751928) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537246853) (lf 136352529055790) (lf 10537246853) (lf 10537246853)) (node (lf 101717107859607) (lf 1008926169741606958) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398229021) (lf 6789149493632830849036) (lf 51133398229021) (lf 51133398229021)) (lf 9445872513900345131228)) (node (node (lf 12349259924) (lf 1135026965952036954) (lf 12349259924) (lf 12349259924)) (node (lf 16980091037) (lf 918844282663174216) (lf 16980091037) (lf 16980091037)) (node (lf 1876069) (lf 6789149506826970382372) (lf 1876069) (lf 1876069)) (lf 3440925)) (node (node (lf 1400995) (lf 963880277192015888) (lf 1400995) (lf 1400995)) (node (lf 8634004080183119200394) (lf 1004413776973873164) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 101166210285606) (lf 1941613) (lf 1941613)) (lf 3277139))) (node (node (node (lf 11074183301) (lf 109964249595920) (lf 11074183301) (lf 11074183301)) (node (lf 29140480991253) (lf 1135006070465789992) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 90169080578056) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950812216) (lf 134153036005436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5570224147) (lf 963870386754863158) (lf 5570224147) (lf 5570224147)) (node (lf 12416639157) (lf 8265042163909842763828) (lf 12416639157) (lf 12416639157)) (node (lf 139103322218653) (lf 134149814779916) (lf 139103322218653) (lf 139103322218653)) (lf 2056431)) (node (node (lf 14698111115) (lf 900805692213133328) (lf 14698111115) (lf 14698111115)) (node (lf 56630151012359) (lf 9298167929425630068808) (lf 56630151012359) (lf 56630151012359)) (node (lf 7047274567) (lf 7305712384087305895972) (lf 7047274567) (lf 7047274567)) (lf 3375401)) (node (node (lf 100066766635142) (lf 1008923970718318608) (lf 100066766635142) (lf 100066766635142)) (node (lf 129757137707210) (lf 1004411579561197604) (lf 129757137707210) (lf 129757137707210)) (node (lf 7449927727) (lf 134151559610406) (lf 7449927727) (lf 7449927727)) (lf 3244381))) (node (node (node (lf 1122313) (lf 878300893853155356) (lf 1122313) (lf 1122313)) (node (lf 101716973740197) (lf 1117004865827602472) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769417) (lf 9002758780282980319240) (lf 66526963769417) (lf 66526963769417)) (node (lf 8255135803) (lf 115462277578826) (lf 8255135803) (lf 8255135803))) (node (node (lf 1243022085866012676) (lf 1135014320964337722) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 103916399648923) (lf 9150593965840568942644) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321753) (lf 8707610881700160389140) (lf 6510321753) (lf 6510321753)) (lf 17249018081)) (node (node (lf 121508719730829) (lf 136347495235600) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486466157489704943750) (lf 9298167931624653324364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 8560136017098110894116) (lf 66528037642343) (lf 66528037642343)) (lf 3227955)) (node (node (lf 10920940896786378440712) (lf 1134992876326158364) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1071978770998018190) (lf 1004418177570586674) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662515) (lf 6936804531906789441586) (lf 16443662515) (lf 16443662515)) (lf 3228009)))) (node (node (node (node (lf 155659) (lf 3424633) (lf 155659) (lf 155659)) (node (lf 12684927117) (lf 9298059818845317169180) (lf 12684927117) (lf 12684927117)) (node (lf 12396716473472877428808) (lf 778328) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 16712114357) (lf 1062947375842787378) (lf 16712114357) (lf 16712114357))) (node (node (lf 13624500363) (lf 7516520483) (lf 13624500363) (lf 13624500363)) (node (lf 9002857885867424645268) (lf 1116992771199516718) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 138003407855819) (lf 134149546344456) (lf 138003407855819) (lf 138003407855819)) (lf 139105067245805)) (node (node (lf 1237127) (lf 113262784806990) (lf 1237127) (lf 1237127)) (node (lf 16980091067) (lf 1116992771199991862) (lf 16980091067) (lf 16980091067)) (node (lf 1876131) (lf 111060607123476) (lf 1876131) (lf 1876131)) (lf 3375377)) (node (node (lf 1826967) (lf 927841584031383568) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 1135030259722092640) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742795) (lf 6567806593440074252326) (lf 7315742795) (lf 7315742795)) (lf 3260743))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929061901273753084066) (lf 9150593952646429409308) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443400341) (lf 6567671468958578475016) (lf 16443400341) (lf 16443400341)) (node (lf 16577880247) (lf 134152767569976) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171471) (lf 918841538447507508) (lf 1171471) (lf 1171471)) (node (lf 828762948696850582) (lf 136347495825454) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725987057693) (lf 93467883945996) (lf 68725987057693) (lf 68725987057693)) (lf 9335178535360133824700)) (node (node (lf 3959660571) (lf 1117015865977405536) (lf 3959660571) (lf 3959660571)) (node (lf 1548473) (lf 927851481917931592) (lf 1548473) (lf 1548473)) (node (lf 7852630117) (lf 7748380198661611896868) (lf 7852630117) (lf 7852630117)) (lf 3408159)) (node (node (lf 55528894308389) (lf 1135017065582231568) (lf 55528894308389) (lf 55528894308389)) (node (lf 6241755211) (lf 1004400583371014164) (lf 6241755211) (lf 6241755211)) (node (lf 13429788193594314408012) (lf 8707691956389057855526) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3178841))) (node (node (node (lf 4765048839) (lf 117660831105040) (lf 4765048839) (lf 4765048839)) (node (lf 33538930286613) (lf 900822184887795752) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215052822) (lf 8560027915313891016712) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554793) (lf 1044938474623008828) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013707411) (lf 100066497790006) (lf 12013707411) (lf 12013707411)) (node (lf 1515701) (lf 8265060178308352278580) (lf 1515701) (lf 1515701)) (node (lf 139103053652125) (lf 6567779561946705330196) (lf 139103053652125) (lf 139103053652125)) (lf 1958111)) (node (node (lf 33537051025421) (lf 85769423388688) (lf 33537051025421) (lf 33537051025421)) (node (lf 98531217821732469624815622) (lf 8043708269816829296716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 8560090981101837107236) (lf 6912794663) (lf 6912794663)) (lf 3162411)) (node (node (lf 1035927981061849222) (lf 1117012562409111568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129757137707148) (lf 801731999512805414) (lf 129757137707148) (lf 129757137707148)) (node (lf 62129856946281) (lf 9003056034351061729318) (lf 62129856946281) (lf 62129856946281)) (lf 3375457))) (node (node (node (lf 9740205152083120300036) (lf 963877533110681628) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 134702859460787) (lf 1008923970718318632) (lf 134702859460787) (lf 134702859460787)) (node (lf 1549304248956297288) (lf 8560090965708674318344) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 16980598971) (lf 129755928952906) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220755) (lf 1008916278633300040) (lf 1220755) (lf 1220755)) (node (lf 138001260109979) (lf 7527172402059630149686) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471084095537184) (lf 6936777493816350752788) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3187075)) (node (node (lf 990895282651824268) (lf 119852807602192) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4899528713) (lf 9150548944137946316878) (lf 4899528713) (lf 4899528713)) (node (lf 66528037642281) (lf 111061680865316) (lf 66528037642281) (lf 66528037642281)) (lf 3359031)) (node (node (lf 58827831894059) (lf 1116978477548290076) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510207049) (lf 14966784056) (lf 6510207049) (lf 6510207049)) (node (lf 16846315699) (lf 8560118010396182773810) (lf 16846315699) (lf 16846315699)) (lf 3244397)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 11142328850567594819598) (lf 918820093407363100) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470404365078690807826) (lf 15570108511) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9298276040563618513076) (lf 846777890921480248) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15944059559941) (lf 136352529055784) (lf 15944059559941) (lf 15944059559941)) (node (lf 65424633159703) (lf 1008916274136809518) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029675162) (lf 9003056017858387312648) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224719085)) (node (node (lf 14429642887) (lf 1008923977362178134) (lf 14429642887) (lf 14429642887)) (node (lf 1548469) (lf 9298059835337991585850) (lf 1548469) (lf 1548469)) (node (lf 1892515) (lf 129752305074196) (lf 1892515) (lf 1892515)) (lf 3178773)) (node (node (lf 6509830161) (lf 100063074762768) (lf 6509830161) (lf 6509830161)) (node (lf 129206509478091) (lf 1004393985495842824) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846266603) (lf 6789203551122010554406) (lf 16846266603) (lf 16846266603)) (lf 3260747))) (node (node (node (lf 1409392645) (lf 107212852920336) (lf 1409392645) (lf 1409392645)) (node (lf 1482805) (lf 9298275991627431346204) (lf 1482805) (lf 1482805)) (node (lf 16376283284) (lf 6567707497755597504520) (lf 16376283284) (lf 16376283284)) (node (lf 9150697582724241866934) (lf 9003056044246666379320) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 113259295359110) (lf 1008913530995081268) (lf 113259295359110) (lf 113259295359110)) (node (lf 1107986125593821334) (lf 7896026217641687826484) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832853197) (lf 103363488743436) (lf 14832853197) (lf 14832853197)) (lf 1007727)) (node (node (lf 6107389979) (lf 138549404860528) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 9150548940839411433544) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 8707610890496253411364) (lf 16443580645) (lf 16443580645)) (lf 3178789)) (node (node (lf 88255274414891845003001860) (lf 112157702848528) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132458688525) (lf 14966489108) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906726093) (lf 8117414160427787976742) (lf 15906726093) (lf 15906726093)) (lf 3293529))) (node (node (node (lf 11208302727) (lf 136350381572112) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864341) (lf 963880277192015912) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 6567788562548890320904) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854497302812360888) (lf 8707908141265799938108) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013756563) (lf 1135007172595253302) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 7896134304032744914996) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 738671708655091732) (lf 778331) (lf 778331)) (lf 8658067569)) (node (node (lf 51131384569869) (lf 102258474024976) (lf 51131384569869) (lf 51131384569869)) (node (lf 127008023060679) (lf 8265105227498765598796) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 828752497295687716) (lf 15638257831) (lf 15638257831)) (lf 3326251)) (node (node (lf 31338833174537) (lf 136347495825424) (lf 31338833174537) (lf 31338833174537)) (node (lf 43435743043599) (lf 14966636582) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 103365502009386) (lf 1990771) (lf 1990771)) (lf 3514795))) (node (node (node (lf 1138699) (lf 1008913529384468508) (lf 1138699) (lf 1138699)) (node (lf 103916265447589) (lf 119854284357672) (lf 103916265447589) (lf 103916265447589)) (node (lf 51133398212635) (lf 101164197019656) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250171) (lf 134154512400466) (lf 16846250171) (lf 16846250171))) (node (node (lf 12147990677) (lf 109964249923656) (lf 12147990677) (lf 12147990677)) (node (lf 1126003273486450842) (lf 8265060179407863906358) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 17181712606) (lf 801722103438393364) (lf 17181712606) (lf 17181712606)) (lf 3293443)) (node (node (lf 778273) (lf 837768490630152208) (lf 778273) (lf 778273)) (node (lf 5973286921) (lf 9298167932724164952142) (lf 5973286921) (lf 5973286921)) (node (lf 108807456308923179341512744) (lf 129753378816036) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522871)) (node (node (lf 15772115115) (lf 8264952078723155656732) (lf 15772115115) (lf 15772115115)) (node (lf 6510206993) (lf 12616982588) (lf 6510206993) (lf 6510206993)) (node (lf 68727597867061) (lf 8117414167024857743410) (lf 68727597867061) (lf 68727597867061)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 92487031301390908245950482) (lf 9150512887853136592924) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14698602707) (lf 16375513183) (lf 14698602707) (lf 14698602707)) (node (lf 7986896951) (lf 9002857885863061717048) (lf 7986896951) (lf 7986896951))) (node (node (lf 9887797112474035109892) (lf 112163272884270) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93696104730989123407757334) (lf 1008918473160097838) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817037) (lf 90169349013516) (lf 53332555817037) (lf 53332555817037)) (lf 139104664527069)) (node (node (lf 12416376969) (lf 1008926174237950042) (lf 12416376969) (lf 12416376969)) (node (lf 2072765) (lf 8265105217603160948794) (lf 2072765) (lf 2072765)) (node (lf 1990851) (lf 8707908119275567382548) (lf 1990851) (lf 1990851)) (lf 3293461)) (node (node (lf 352291) (lf 1008908577555300368) (lf 352291) (lf 352291)) (node (lf 129206509461643) (lf 1004392886252634124) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250187) (lf 8560090982201348735014) (lf 16846250187) (lf 16846250187)) (lf 3260753))) (node (node (node (lf 10000343173) (lf 107214463729680) (lf 10000343173) (lf 10000343173)) (node (lf 64325255864371) (lf 900818886352863272) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587207) (lf 6272631650169745866760) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528305946681) (lf 12617187388) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10035172900632860393480) (lf 107214464221236) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279136297) (lf 7527109350565335220276) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766813) (lf 9395961868) (lf 139103053766813) (lf 139103053766813)) (lf 2105591)) (node (node (lf 14698127515) (lf 85764591550480) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 9150566955237920948296) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 8707628904894762926116) (lf 16443547813) (lf 16443547813)) (lf 3309861)) (node (node (lf 1368103) (lf 113257214492688) (lf 1368103) (lf 1368103)) (node (lf 7315496973) (lf 1004403882979688484) (lf 7315496973) (lf 7315496973)) (node (lf 1135037413930598604) (lf 111061815083046) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3440987))) (node (node (node (lf 11208417415) (lf 89620666974236) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 1135017065582231592) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 747672310840082440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410180968632) (lf 13288276038) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1220629) (lf 963877535123947578) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 963869283820683316) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827035) (lf 6789149498030877360148) (lf 1827035) (lf 1827035)) (lf 8657969249)) (node (node (lf 121506572230797) (lf 117653515862032) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466157489772093634) (lf 9150566957436944203852) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781927) (lf 9002839860469435924516) (lf 16577781927) (lf 16577781927)) (lf 3457327)) (node (node (lf 57728185999397) (lf 981870486713860124) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532684431) (lf 14966669354) (lf 131405532684431) (lf 131405532684431)) (node (lf 111830139851395719213236274) (lf 127554758180906) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3309923))) (node (node (node (lf 9597722763) (lf 1135014318951071772) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025317) (lf 1135030259721961512) (lf 134702591025317) (lf 134702591025317)) (node (lf 104576584825608357357895706) (lf 846751502642413576) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084797) (lf 16375513176) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1482901) (lf 1008918477656555596) (lf 1482901) (lf 1482901)) (node (lf 33539064504349) (lf 927841586313281590) (lf 33539064504349) (lf 33539064504349)) (node (lf 876647) (lf 6936804515414115024916) (lf 876647) (lf 876647)) (lf 3457287)) (node (node (lf 188431) (lf 963869282075574288) (lf 188431) (lf 188431)) (node (lf 15570903238) (lf 1008923971792142422) (lf 15570903238) (lf 15570903238)) (node (lf 136904835915977) (lf 8560235096289913225252) (lf 136904835915977) (lf 136904835915977)) (lf 3440955)) (node (node (lf 1400973) (lf 8264961085922410414108) (lf 1400973) (lf 1400973)) (node (lf 5167980561) (lf 1099000917242314812) (lf 5167980561) (lf 5167980561)) (node (lf 13724936103172250566708) (lf 111062620389426) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3539315))))) (node (node (node (node (node (lf 286725) (lf 3342709) (lf 286725) (lf 286725)) (node (lf 1548429) (lf 8265042150715703230492) (lf 1548429) (lf 1548429)) (node (lf 6510157841) (lf 14093533247) (lf 6510157841) (lf 6510157841)) (node (lf 16980582645) (lf 134152364916786) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624270987) (lf 119857706909736) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759972) (lf 900819985864507438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 138003542139083) (lf 9127526408) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419772) (lf 1062970465587003480) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838659591) (lf 1135019269370642508) (lf 5838659591) (lf 5838659591)) (node (lf 12685107381) (lf 1008906379606097974) (lf 12685107381) (lf 12685107381)) (node (lf 1925349) (lf 8560136008302017871892) (lf 1925349) (lf 1925349)) (lf 3244301)) (node (node (lf 1269903) (lf 1135006070465789968) (lf 1269903) (lf 1269903)) (node (lf 58829979639883) (lf 1117012562409291866) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117020816129425608) (lf 9003001990056021557284) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3547567))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 102816619585683) (lf 9150566931048665137180) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 1099000919389798492) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 120958627840056) (lf 16712130775) (lf 16712130775))) (node (node (lf 13758472325) (lf 819754099167117364) (lf 13758472325) (lf 13758472325)) (node (lf 135802102669479) (lf 123152819290158) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 91268860657676) (lf 68725718605853) (lf 68725718605853)) (lf 9445872513900345131196)) (node (node (lf 12349259912) (lf 123156241973344) (lf 12349259912) (lf 12349259912)) (node (lf 516155) (lf 9150503904843137646664) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 6936723459416915230756) (lf 7315726437) (lf 7315726437)) (lf 3490077)) (node (node (lf 1466531) (lf 1008916274136809488) (lf 1466531) (lf 1466531)) (node (lf 8634058123378647646346) (lf 1062972117002059788) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930637) (lf 828753596807315494) (lf 68727060930637) (lf 68727060930637)) (lf 3293523))) (node (node (node (lf 738671712145571973) (lf 112161125400592) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 64324987412517) (lf 900819985864507432) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254295) (lf 7453223270889304653832) (lf 65426915254295) (lf 65426915254295)) (node (lf 113643491687329514818043960) (lf 8117459208518689669180) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5570453523) (lf 963877534855512118) (lf 5570453523) (lf 5570453523)) (node (lf 1515703) (lf 900818889037381684) (lf 1515703) (lf 1515703)) (node (lf 16980353229) (lf 909804096448970764) (lf 16980353229) (lf 16980353229)) (lf 2056415)) (node (node (lf 14698373275) (lf 918820090991050768) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768226848834) (lf 1117002666804641864) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274535) (lf 7748434241857140441124) (lf 7047274535) (lf 7047274535)) (lf 3424553)) (node (node (lf 126456052375714) (lf 117655261069328) (lf 126456052375714) (lf 126456052375714)) (node (lf 120960038027404) (lf 1004418176631062564) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040943823) (lf 1044926379995103270) (lf 16040943823) (lf 16040943823)) (lf 3277149))) (node (node (node (lf 40134926016521) (lf 819744752848519196) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716973740181) (lf 963883575726948392) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691900407449987498056) (lf 93467615510536) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16980599027) (lf 13556711498) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182836931262867980292) (lf 918844286085726280) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001394393267) (lf 1116991671688364084) (lf 138001394393267) (lf 138001394393267)) (node (lf 70925010313305) (lf 765693306419363860) (lf 70925010313305) (lf 70925010313305)) (lf 2105593)) (node (node (lf 846763051944411276) (lf 138546786926608) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1646665) (lf 1117004865827897420) (lf 1646665) (lf 1646665)) (node (lf 62129454243881) (lf 8707709969688055742500) (lf 62129454243881) (lf 62129454243881)) (lf 3277107)) (node (node (lf 10920940896786378424328) (lf 900805692213280796) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 6510207053) (lf 1099000916571226162) (lf 6510207053) (lf 6510207053)) (node (lf 16577880275) (lf 101167015591986) (lf 16577880275) (lf 16577880275)) (lf 3260777)))) (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 1062952877562298508) (lf 7600977378459460927516) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12396644405983100600336) (lf 1826904) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 16980549861) (lf 9003001997752602951730) (lf 16980549861) (lf 16980549861))) (node (node (lf 7453250302387237781643) (lf 10939662376) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 900822184887795758) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1044909887320686600) (lf 120410684874907) (lf 120410684874907)) (lf 139105067245789)) (node (node (lf 1499287) (lf 1117005970372755534) (lf 1499287) (lf 1499287)) (node (lf 12685107381) (lf 7527172404258653405242) (lf 12685107381) (lf 12685107381)) (node (lf 1925351) (lf 115458653700116) (lf 1925351) (lf 1925351)) (lf 3440913)) (node (node (lf 122056126677134) (lf 963870381587218448) (lf 122056126677134) (lf 122056126677134)) (node (lf 99740291233316286277107722) (lf 9298276029010826690656) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742763) (lf 6789167522324991524902) (lf 7315742763) (lf 7315742763)) (lf 3342663))) (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (node (lf 8929043885775664726162) (lf 9298167905236374257692) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443482261) (lf 6789032397843495747592) (lf 16443482261) (lf 16443482261)) (node (lf 16577781975) (lf 1044936275599753272) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154255887) (lf 963877534721294388) (lf 3154255887) (lf 3154255887)) (node (lf 1107986675685277862) (lf 138546787516462) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725718491165) (lf 97865930522636) (lf 68725718491165) (lf 68725718491165)) (lf 9445872510601273245884)) (node (node (lf 6107144219) (lf 1135030262339436640) (lf 6107144219) (lf 6107144219)) (node (lf 2105533) (lf 9150512912042392404040) (lf 2105533) (lf 2105533)) (node (lf 7315693605) (lf 747687704002871332) (lf 7315693605) (lf 7315693605)) (lf 3473695)) (node (node (lf 10773132748219717271556) (lf 927853678659469328) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7315497035) (lf 1004403881905946644) (lf 7315497035) (lf 7315497035)) (node (lf 13429788191944845590604) (lf 9002839861568947552294) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3211609))) (node (node (node (lf 79187223900077411688054791) (lf 119859854393360) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 64325524332597) (lf 1008908577555300392) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116164807) (lf 8707601867903835865096) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283625) (lf 1098981670956761148) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161191059) (lf 107214598438966) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 918833287546896436) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811278492) (lf 6789140490831622602772) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 1153058960071049438)) (node (node (lf 33537050976269) (lf 3087335440) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393167559) (lf 8265069198701746569292) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040927463) (lf 9002812838871671652388) (lf 16040927463) (lf 16040927463)) (lf 3244331)) (node (node (lf 31338833174565) (lf 123152819290128) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 1004403883113906214) (lf 1695823) (lf 1695823)) (node (lf 7584211053) (lf 101166478721066) (lf 7584211053) (lf 7584211053)) (lf 3408225))) (node (node (node (lf 13490004103) (lf 981891931620196380) (lf 13490004103) (lf 13490004103)) (node (lf 99517816152213) (lf 117655261069352) (lf 99517816152213) (lf 99517816152213)) (node (lf 1794139) (lf 8707664918298619166728) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 14093582418) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537312403) (lf 1008916280780783688) (lf 10537312403) (lf 10537312403)) (node (lf 138001260044443) (lf 8265042165009354391606) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101313244) (lf 97866467393556) (lf 15101313244) (lf 15101313244)) (lf 3219847)) (node (node (lf 270363) (lf 123151745138704) (lf 270363) (lf 270363)) (node (lf 57730333745223) (lf 8265123242996786741326) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129453998121) (lf 115459727441956) (lf 62129453998121) (lf 62129453998121)) (lf 3424567)) (node (node (lf 10994736874783047434250) (lf 6862999529118679597084) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7583948873) (lf 1004418177973239864) (lf 7583948873) (lf 7583948873)) (node (lf 16309182643) (lf 9002839868166017318962) (lf 16309182643) (lf 16309182643)) (lf 3260781)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 9298077833243826683932) (lf 1466419) (lf 1466419)) (node (lf 12470512451469747699730) (lf 15571083368) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2023543) (lf 8117414170323392626744) (lf 2023543) (lf 2023543))) (node (node (lf 42333143965709) (lf 138549404860456) (lf 42333143965709) (lf 42333143965709)) (node (lf 93694038668630720082395158) (lf 109958679560238) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029609626) (lf 81373255860236) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141304224719069)) (node (node (lf 14429905047) (lf 117660831318102) (lf 14429905047) (lf 14429905047)) (node (lf 12685058205) (lf 9298077849736501100602) (lf 12685058205) (lf 12685058205)) (node (lf 1990891) (lf 134150351650836) (lf 1990891) (lf 1990891)) (lf 3195157)) (node (node (lf 1335331) (lf 1116992771199516688) (lf 1335331) (lf 1335331)) (node (lf 113813212455051) (lf 9127583752) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906726091) (lf 6936777503711955402790) (lf 15906726091) (lf 15906726091)) (lf 3293515))) (node (node (node (lf 2483134469) (lf 10939072528) (lf 2483134469) (lf 2483134469)) (node (lf 33538930286643) (lf 123151745138728) (lf 33538930286643) (lf 33538930286643)) (node (lf 134155184259220) (lf 81372987424776) (lf 134155184259220) (lf 134155184259220)) (node (lf 2039929) (lf 108864268189756) (lf 2039929) (lf 2039929))) (node (node (lf 1140973581) (lf 98963563118627) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 8264961099116549947444) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 108861046964236) (lf 16980353243) (lf 16980353243)) (lf 1007679)) (node (node (lf 10537361555) (lf 138551552344176) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 9298122893429356281928) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 9002758795676143108132) (lf 15638241445) (lf 15638241445)) (lf 3195173)) (node (node (lf 10773348927598900822020) (lf 1117004865827602448) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551710733) (lf 1099000914557960212) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980484325) (lf 8560136018197622521894) (lf 16980484325) (lf 16980484325)) (lf 3342681))) (node (node (node (lf 13355786375) (lf 136352529055760) (lf 13355786375) (lf 13355786375)) (node (lf 33538661720085) (lf 1008916274136809512) (lf 33538661720085) (lf 33538661720085)) (node (lf 999917328870719638) (lf 6789149491433807593480) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315284664) (lf 9003056046445689634876) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161240211) (lf 1135014320695902262) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 8265069185507607035956) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 8560027921910960783380) (lf 778327) (lf 778327)) (lf 8658067553)) (node (node (lf 85837127537679366701088780) (lf 109955994943504) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118210990497927) (lf 963882477960216652) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 8117396144929766834212) (lf 16040911047) (lf 16040911047)) (lf 3359023)) (node (node (lf 57728185999399) (lf 138546787516432) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532717255) (lf 1004411579695415334) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 108863060230186) (lf 7852679251) (lf 7852679251)) (lf 3539297))) (node (node (node (lf 2885787659) (lf 89620667564060) (lf 2885787659) (lf 2885787659)) (node (lf 103916265447573) (lf 1135026961187029032) (lf 103916265447573) (lf 103916265447573)) (node (lf 67626072694859) (lf 8560117987306438590472) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846119099) (lf 14764703832) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286293) (lf 1117002671837872200) (lf 1286293) (lf 1286293)) (node (lf 1126003273486385306) (lf 918834387058524214) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 843877) (lf 8560090972305744085012) (lf 843877) (lf 843877)) (lf 3318163)) (node (node (lf 221207) (lf 900818886352863248) (lf 221207) (lf 221207)) (node (lf 7047028745) (lf 1117005965339525198) (lf 7047028745) (lf 7047028745)) (node (lf 108807751456828358694338600) (lf 134151425392676) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3277113)) (node (node (lf 1053944578863022218) (lf 810733702350274588) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583948817) (lf 12617244732) (lf 7583948817) (lf 7583948817)) (node (lf 112434676557187077582389300) (lf 8560136024794692288562) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 92487031319405306755432466) (lf 8265105201110486532124) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16309215443) (lf 16376389748) (lf 16309215443) (lf 16309215443)) (node (lf 7986798647) (lf 108863999754296) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887797112474236461060) (lf 123156241842222) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 101717107957927) (lf 112157702848558) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 8560027917512914272268) (lf 68725987057755) (lf 68725987057755)) (lf 139104664527037)) (node (node (lf 12416360585) (lf 1008926176385433690) (lf 12416360585) (lf 12416360585)) (node (lf 16980091037) (lf 1008908578629353530) (lf 16980091037) (lf 16980091037)) (node (lf 1990819) (lf 9003056024455457079316) (lf 1990819) (lf 1990819)) (lf 3326229)) (node (node (lf 417827) (lf 102262098051088) (lf 417827) (lf 417827)) (node (lf 129207314768011) (lf 1004400582834143244) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250155) (lf 8707664934791293583398) (lf 16846250155) (lf 16846250155)) (lf 3342673))) (node (node (node (lf 11074084997) (lf 100066497314832) (lf 11074084997) (lf 11074084997)) (node (lf 33538661834789) (lf 918833285130780712) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426915254355) (lf 6567779555349635563528) (lf 65426915254355) (lf 65426915254355)) (node (lf 66527500640313) (lf 120958896275516) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1204243) (lf 1135014320561684532) (lf 1204243) (lf 1204243)) (node (lf 66524279119913) (lf 837768494254080052) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101305037) (lf 120955675049996) (lf 15101305037) (lf 15101305037)) (lf 2105583)) (node (node (lf 12550627475) (lf 85764994203664) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 9298140907827865796680) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611172) (lf 6789203550022498926628) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3326245)) (node (node (lf 30239724216359) (lf 1117005965339246608) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625468941) (lf 1004406082002976804) (lf 59929625468941) (lf 59929625468941)) (node (lf 1957999) (lf 11140792358) (lf 1957999) (lf 1957999)) (lf 3473755))) (node (node (node (lf 13355901063) (lf 107212853018652) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337380) (lf 927853678659469352) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348809) (lf 8117315064743311228936) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056315) (lf 127556637229126) (lf 2056315) (lf 2056315))) (node (node (lf 10182836931262867980292) (lf 1008908582051905594) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550665754) (lf 8265123228703135580212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 91269397528596) (lf 1827031) (lf 1827031)) (lf 17249050873)) (node (node (lf 103914386137229) (lf 119852807553040) (lf 103914386137229) (lf 103914386137229)) (node (lf 7896134315035445444742) (lf 9298140910026889052236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503777959) (lf 103365099356196) (lf 15503777959) (lf 15503777959)) (lf 3506479)) (node (node (lf 57727112224777) (lf 1008892084880736284) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998051014) (lf 1004406082942500914) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577896691) (lf 129753781469226) (lf 16577896691) (lf 16577896691)) (lf 3342691))) (node (node (node (lf 10403029131) (lf 98966985670696) (lf 10403029131) (lf 10403029131)) (node (lf 134702591025301) (lf 136347495825448) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825607806998102042) (lf 8560136001704948105224) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 68727329366109) (lf 129757136912476) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12147925125) (lf 1008918479804039244) (lf 12147925125) (lf 12147925125)) (node (lf 68723570860085) (lf 8265105215404137693238) (lf 68723570860085) (lf 68723570860085)) (node (lf 942183) (lf 101165002326036) (lf 942183) (lf 942183)) (lf 3178761)) (node (node (lf 778263) (lf 981883680853491728) (lf 778263) (lf 778263)) (node (lf 13490503816) (lf 9298167937122211463254) (lf 13490503816) (lf 13490503816)) (node (lf 136904835899593) (lf 1044925280483475492) (lf 136904835899593) (lf 136904835899593)) (lf 3506491)) (node (node (lf 1941675) (lf 819740901605031964) (lf 1941675) (lf 1941675)) (node (lf 7584096333) (lf 13288333382) (lf 7584096333) (lf 7584096333)) (node (lf 16712114419) (lf 115460666966066) (lf 16712114419) (lf 16712114419)) (lf 3178869))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 1941693) (lf 900805694897848348) (lf 1941693) (lf 1941693)) (node (lf 7583899665) (lf 14093639762) (lf 7583899665) (lf 7583899665)) (node (lf 16712114405) (lf 9002902918560800620594) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476885643) (lf 123156241842216) (lf 11476885643) (lf 11476885643)) (node (lf 9002857885867424759956) (lf 1008906378532012078) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510733373595) (lf 127552476479496) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658288700) (lf 9003074085033454960744) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838921751) (lf 1008919577168183374) (lf 5838921751) (lf 5838921751)) (node (lf 1548475) (lf 9150593966940080570422) (lf 1548475) (lf 1548475)) (node (lf 1990885) (lf 9002857866071852417044) (lf 1990885) (lf 1990885)) (lf 3293453)) (node (node (lf 1826971) (lf 900819985864507408) (lf 1826971) (lf 1826971)) (node (lf 50033081278475) (lf 1135026961187209306) (lf 50033081278475) (lf 50033081278475)) (node (lf 136355080093896) (lf 8707908128071660404772) (lf 136355080093896) (lf 136355080093896)) (lf 3162439))) (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 133603213598867) (lf 9298140883638609985564) (lf 133603213598867) (lf 133603213598867)) (node (lf 16443482323) (lf 1099008066416705644) (lf 16443482323) (lf 16443482323)) (node (lf 16712130743) (lf 127555697705016) (lf 16712130743) (lf 16712130743))) (node (node (lf 13758603405) (lf 878304193998700596) (lf 13758603405) (lf 13758603405)) (node (lf 100617327796375) (lf 1117015860944044078) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057741) (lf 747674509863337996) (lf 68725987057741) (lf 68725987057741)) (lf 9445872513900345000124)) (node (node (lf 12349243528) (lf 123158389456992) (lf 12349243528) (lf 12349243528)) (node (lf 516151) (lf 9298077857433082495048) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 91270471270436) (lf 7852597349) (lf 7852597349)) (lf 3522845)) (node (node (lf 1351717) (lf 109958679560208) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 1099000914021089292) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408036) (lf 8117396146029278461990) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342675))) (node (node (node (lf 1105927) (lf 112163272884240) (lf 1105927) (lf 1105927)) (node (lf 64324987412501) (lf 1008906378532012072) (lf 64324987412501) (lf 64324987412501)) (node (lf 47834326425623) (lf 738665111585325064) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445145505848) (lf 8117513251714218213436) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10134659219) (lf 1008906383028650038) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 9298059832039456702516) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 1044912086343942156) (lf 14832738461) (lf 14832738461)) (lf 2023663)) (node (node (lf 8043618171440365453450) (lf 927827290380009488) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98530627489893313900199942) (lf 1135017065582559304) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927751) (lf 801730899531415588) (lf 7449927751) (lf 7449927751)) (lf 3457321)) (node (node (lf 126455045701766) (lf 1008926169741606928) (lf 126455045701766) (lf 126455045701766)) (node (lf 129756131049612) (lf 1004423674189283364) (lf 129756131049612) (lf 129756131049612)) (node (lf 16040911055) (lf 8560280133385698639910) (lf 16040911055) (lf 16040911055)) (lf 3293533))) (node (node (node (lf 79791760605864921497911300) (lf 878301993364799516) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 134702591025331) (lf 1008919572671741992) (lf 134702591025331) (lf 134702591025331)) (node (lf 1549291054346977352) (lf 8560054936911655288840) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16980599019) (lf 120959835799626) (lf 16980599019) (lf 16980599019))) (node (node (lf 1243022086335799300) (lf 918844288233209928) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 102816351084699) (lf 1135006070466281524) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555800609) (lf 8560054943508725055508) (lf 53332555800609) (lf 53332555800609)) (lf 2105569)) (node (node (lf 990895282651873428) (lf 109955994992656) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5973286983) (lf 8265105228598277226574) (lf 5973286983) (lf 5973286983)) (node (lf 66527500754985) (lf 9002857874867945439268) (lf 66527500754985) (lf 66527500754985)) (lf 3326259)) (node (node (lf 1400875) (lf 1008892084880785436) (lf 1400875) (lf 1400875)) (node (lf 7583948877) (lf 1004406083345154104) (lf 7583948877) (lf 7583948877)) (node (lf 16577880243) (lf 7305739413381651562546) (lf 16577880243) (lf 16577880243)) (lf 3342697)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594852390) (lf 8043699236229295472668) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1728595) (lf 14764728412) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 9003056040948131495986) (lf 16980549813) (lf 16980549813))) (node (node (lf 1155085) (lf 7516741672) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 1008908577555300398) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 8560280116893024223240) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139105067245757)) (node (node (lf 1761431) (lf 981902379597906006) (lf 1761431) (lf 1761431)) (node (lf 12685107357) (lf 8265042167208377647162) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 9932832788) (lf 1990887) (lf 1990887)) (lf 3457297)) (node (node (lf 2214830097) (lf 981884780365135888) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 1826879) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 93469628776486) (lf 7181262891) (lf 7181262891)) (lf 3162443))) (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 8929061900174174208146) (lf 1116978477548830748) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16376365266) (lf 76974940848136) (lf 16376365266) (lf 16376365266)) (node (lf 16577781943) (lf 8560280143281303289912) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 981891933230809140) (lf 13892706443) (lf 13892706443)) (node (lf 1107986675685277846) (lf 1135043453861691438) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12839492374438441861196) (lf 101164465455116) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 1056887)) (node (node (lf 3959644179) (lf 1135030264486920288) (lf 3959644179) (lf 3959644179)) (node (lf 2105529) (lf 8265105225299742343240) (lf 2105529) (lf 2105529)) (node (lf 7852564517) (lf 8117315080136474017828) (lf 7852564517) (lf 7852564517)) (lf 3490079)) (node (node (lf 10773348927599102173218) (lf 963882476215304208) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 5167996941) (lf 1004406080929234964) (lf 5167996941) (lf 5167996941)) (node (lf 13429788193594314358860) (lf 103365233573926) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3227993))) (node (node (node (lf 9597689991) (lf 123158389325840) (lf 9597689991) (lf 9597689991)) (node (lf 31339638464533) (lf 102262098051112) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 9002749773083725561864) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238713) (lf 8560280145480326545468) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013723795) (lf 1116992774085738550) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 9150503893848021368884) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 6936714443421567451156) (lf 1826911) (lf 1826911)) (lf 2105473)) (node (node (lf 51129237020685) (lf 98959536488464) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007486189767) (lf 927853680941187148) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577798375) (lf 6936804524210208047140) (lf 16577798375) (lf 16577798375)) (lf 3260715)) (node (node (lf 22542605918217) (lf 1117015860944044048) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 1004406082137194534) (lf 5302214727) (lf 5302214727)) (node (lf 7584194665) (lf 7453313361573549899818) (lf 7584194665) (lf 7584194665)) (lf 3440993))) (node (node (node (lf 13490004101) (lf 1008895937198424092) (lf 13490004101) (lf 13490004101)) (node (lf 134702322573477) (lf 1117010363385823272) (lf 134702322573477) (lf 134702322573477)) (node (lf 51133398278219) (lf 9002812823478508863496) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 127557442535506) (lf 16846315707) (lf 16846315707))) (node (node (lf 12147925139) (lf 109958679560227) (lf 12147925139) (lf 12147925139)) (node (lf 846779546229620890) (lf 900819988549009462) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 140752589668572) (lf 7305712375291212873748) (lf 140752589668572) (lf 140752589668572)) (lf 3227907)) (node (node (lf 270359) (lf 7516569616) (lf 270359) (lf 270359)) (node (lf 57729259986953) (lf 1008919573745631310) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 11006574628) (lf 66527500509225) (lf 66527500509225)) (lf 3473719)) (node (node (lf 10994736881380117200906) (lf 7379508363183486566428) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302198289) (lf 1004423675531460664) (lf 5302198289) (lf 5302198289)) (node (lf 9224480056519836713138) (lf 103366038880306) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 32439284441139) (lf 8265069172313467502620) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470512453668770955282) (lf 15838576735) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147479) (lf 8560136028093227171896) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887797105876965343236) (lf 138551552344104) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93696104730989123407855654) (lf 1117002666804314158) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956382669815962) (lf 6125057699778824273932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224719037)) (node (node (lf 10134659209) (lf 1117010368419266646) (lf 10134659209) (lf 10134659209)) (node (lf 16980091061) (lf 8265069188806141919290) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 1044916484390453268) (lf 1925315) (lf 1925315)) (lf 3227925)) (node (node (lf 303139) (lf 900822184887795728) (lf 303139) (lf 303139)) (node (lf 129207314800843) (lf 14966390792) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 97867675353126) (lf 16040943819) (lf 16040943819)) (lf 3342667))) (node (node (node (lf 2483200005) (lf 10939121680) (lf 2483200005) (lf 2483200005)) (node (lf 31339638579237) (lf 7516569640) (lf 31339638579237) (lf 31339638579237)) (node (lf 16376365204) (lf 8707529810309797806088) (lf 16376365204) (lf 16376365204)) (node (lf 66528306077785) (lf 111063291478076) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1140957193) (lf 98966986162228) (lf 1140957193) (lf 1140957193)) (node (lf 31339772813353) (lf 819754095744565300) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853149) (lf 111060070252556) (lf 14832853149) (lf 14832853149)) (lf 115457138689183988937637950)) (node (node (lf 10537361547) (lf 1135043456478969976) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 8265123239698251857992) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 93469494558756) (lf 16443613413) (lf 16443613413)) (lf 3227941)) (node (node (lf 15369412773) (lf 963883575726948368) (lf 15369412773) (lf 15369412773)) (node (lf 7315628109) (lf 747687704472633380) (lf 7315628109) (lf 7315628109)) (node (lf 15906676941) (lf 8707709970787567370278) (lf 15906676941) (lf 15906676941)) (lf 3359067))) (node (node (node (lf 11208351879) (lf 138549404860432) (lf 11208351879) (lf 11208351879)) (node (lf 64325524299813) (lf 109958679560232) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108007568553951382) (lf 6936723444023752441864) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1121531563521933496) (lf 111063962566726) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161436819) (lf 918836589504331834) (lf 14161436819) (lf 14161436819)) (node (lf 33539064422427) (lf 927840486801653812) (lf 33539064422427) (lf 33539064422427)) (node (lf 778319) (lf 9002749779680795328532) (lf 778319) (lf 778319)) (lf 8658034801)) (node (node (lf 85837127663781805736280084) (lf 112155286634512) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127008023109831) (lf 8265123241897275113548) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 8560118002699601379364) (lf 16040911015) (lf 16040911015)) (lf 3408175)) (node (node (lf 57727112241161) (lf 810733698323644444) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813078204559) (lf 1099000915765919782) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 111062083518506) (lf 7852679219) (lf 7852679219)) (lf 3162467))) (node (node (node (lf 5033271307) (lf 107212853608476) (lf 5033271307) (lf 5033271307)) (node (lf 134702859493557) (lf 123152819290152) (lf 134702859493557) (lf 134702859493557)) (node (lf 104576584825608357357961290) (lf 9002839845076273135624) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9298289549712696230074) (lf 15570108504) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12147925125) (lf 963882483530252364) (lf 12147925125) (lf 12147925125)) (node (lf 1126002723126591642) (lf 7896134305132256542774) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 876645) (lf 8707664924895688933396) (lf 876645) (lf 876645)) (lf 3326211)) (node (node (lf 221199) (lf 918833285130780688) (lf 221199) (lf 221199)) (node (lf 57730333745161) (lf 1135020364117442638) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205487591464) (lf 8560199067492894195748) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359035)) (node (node (lf 1400997) (lf 9297969746852769595420) (lf 1400997) (lf 1400997)) (node (lf 6510190665) (lf 14966816828) (lf 6510190665) (lf 6510190665)) (node (lf 13724918087124272316468) (lf 9002857882564526833714) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3441009)))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (node (lf 102816619602099) (lf 963856089681149980) (lf 102816619602099) (lf 102816619602099)) (node (lf 14430134419) (lf 108858027212870) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 111063023042616) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537246859) (lf 123158389325870) (lf 10537246859) (lf 10537246859)) (node (lf 101717107957911) (lf 113257214492718) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 9002749775282748817420) (lf 53332555816989) (lf 53332555816989)) (lf 139104664395965)) (node (node (lf 101165137297544) (lf 119859854573658) (lf 101165137297544) (lf 101165137297544)) (node (lf 12685058205) (lf 7896125307828606435400) (lf 12685058205) (lf 12685058205)) (node (lf 1597603) (lf 6272640672762163413028) (lf 1597603) (lf 1597603)) (lf 3375389)) (node (node (lf 1351843) (lf 918844280247222288) (lf 1351843) (lf 1351843)) (node (lf 8634058124478226456770) (lf 9396019212) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15772246187) (lf 9002812839971183280166) (lf 15772246187) (lf 15772246187)) (lf 3162451))) (node (node (node (lf 10000375941) (lf 107214597963792) (lf 10000375941) (lf 10000375941)) (node (lf 33538661834773) (lf 1008905279020367912) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106587159) (lf 6789140484234552836104) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445950943320) (lf 127555966140476) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3422724115) (lf 837769597188259894) (lf 3422724115) (lf 3422724115)) (node (lf 11511308765289750364200) (lf 7600959377255090946100) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16980386013) (lf 127552744914956) (lf 16980386013) (lf 16980386013)) (lf 2105567)) (node (node (lf 14698111123) (lf 810733698323546128) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 1008916275210747976) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 6936777502612443775012) (lf 1892455) (lf 1892455)) (lf 3162407)) (node (node (lf 88859811120682653817520134) (lf 1135020364117164048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960629963) (lf 11006631972) (lf 130306960629963) (lf 130306960629963)) (node (lf 7584210991) (lf 127554489745446) (lf 7584210991) (lf 7584210991)) (lf 3490139))) (node (node (node (lf 13356032135) (lf 107212853067804) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 1008918473160097832) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769431) (lf 8560036922513145774088) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615707) (lf 129755660517446) (lf 8389615707) (lf 8389615707))) (node (node (lf 1243008891726479364) (lf 1008913531397734458) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 94905178124558541550600218) (lf 981883682330198068) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 747678907909849108) (lf 1827023) (lf 1827023)) (lf 17249050849)) (node (node (lf 121506572181645) (lf 123151745089552) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486430125394151096454) (lf 1008918474234003532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 846766895805202468) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522863)) (node (node (lf 57728185999369) (lf 85769423487004) (lf 57728185999369) (lf 57728185999369)) (node (lf 999912930287337614) (lf 11946156082) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846332147) (lf 134151828045866) (lf 16846332147) (lf 16846332147)) (lf 3178857))) (node (node (node (lf 11476770955) (lf 102265520603176) (lf 11476770955) (lf 11476770955)) (node (lf 134702859460773) (lf 138546787516456) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510733439179) (lf 8707709954294892953608) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 129757942218856) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237015) (lf 112161125695564) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 963870383332311094) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 9002839851673342902292) (lf 942187) (lf 942187)) (lf 3211529)) (node (node (lf 778255) (lf 1008905279020367888) (lf 778255) (lf 778255)) (node (lf 127556839325832) (lf 1117010363386036310) (lf 127556839325832) (lf 127556839325832)) (node (lf 1117020816129425608) (lf 1062939679261392932) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3522875)) (node (node (lf 1548453) (lf 7379535384781250838556) (lf 1548453) (lf 1548453)) (node (lf 6510190609) (lf 14966898758) (lf 6510190609) (lf 6510190609)) (node (lf 136905641320629) (lf 11946098738) (lf 136905641320629) (lf 136905641320629)) (lf 3195253))))))
set_option maxRecDepth 524288 in
private def p22817 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d9a379c7c90de51f1e3e487c68f671f243d947078f921c1a3d2c7c90f4901363fc804c8eb71fe43ad47478ff21d1a3d4c80d0f51200640e881a8f7320743dc4779903a1de23ebc8250fad1bde41286f68f6f20943db4777904a1dda3b5c8250ed51fce3f988008f8b1fcc3e247b18fe61ec23bac7f30ee91f0e40387c28f23201c3c84705900e1c123d6c8170f591cc640a87308dd32054374479f902a1e7a35bc82b0d6d1fee41786b68fbb209c35b47db905a1ada3ecc8290d6d1f5e41186b68bb71fec2ed45018fb21402398c7d70a011cbe3ee85008e5b1f6c28041818e5e0602394c72d03011bee39881808def1ca40c0404d8df60132007c6f7001d1bce379800e8ddf1bbc00746e98dd2003a75fc1970a563afa16ec32505b90b7e19282de88fb134c23e447989a611e2224c4d50891112e26a844a871b0cd41c64389866a0e2220bc337082d13ae26884ea9e77068479d4f1d89ba3c72797c2cb1e5d3bd62ae8ef49e2b163c78a4ef386763bca77bc5ed1ded3b7e19d8ede9eb314b47624edb864a3b6a769c3331da506e60cf81b8891f136c24743a786760e9a1d0c33b07410e7e19d839e9d33069474c43df89be0f7a1eec4df07b90f8e26f83e2838b06840e241cb8342072a114c1a5045108b60d2822c884b0cf421241c38342070a1b0c33906c1116e26e845a88b3137422c445789ba115a118c1a5046108ae0d2822a845f069411741f5834607d21b1c33906c50d7e19c835e86b70ce41ad435d86720d721d1c33b07450e9619d83a488a71374229445589ba115224bc4db092d124e26d84928923136c248449589b61252276c4d909d913c626c84f09eab0ce47ac451f85923d520e4c51f03913bf629d8efc9d6b137475a4ed7834a3b5a7b4c0f50241071e2ae81c68e571cac0c04f678a6616047b2c50f0c251d1640687448edb20343b64f63827205927b0c1c3038a004428181b89ebf1c6c4014f5d80ae3baa7adc05300be0dfa7acc05f0aba0d8a332c1a50cd619941184f578a2200847754f558c4e3d4e08682ae89df12fc27749ad87fa26b2749c1411d253d060878f409ea304ac0ab4f4f8a621612393c7850e4d3d3633582f099bf154c2c24ca799be36c40a68ca69e9704341554f498f9e202e406880a9e8f154c2c04f45867a10ca7a1c137013e05927a0c4dd0c5a0d4c22c41c98a2200840e44f3f89b21b7c2774f3d8306047a3a9c7830ea53cee02981c89e73156c2ab86cc8437067410d4f378b1a066c7634f358dc20cc2380c7c90e013cce08682b09e6306842a981c49e5f0c5c1984f2d815a084a795c66b05e93ca609c81689e4f1b442f986869e4b16342c78e6a9e47066c03a81ee9e431b0435c86589e3f1b4c3434f1d821e115a37ac3350b1e1bd478a4f1b876639f278cc18302413c5e2ef85e305e13c560cd807903dd3c4e2f084309e23060c0924f0f8a76184a786ceaf01c51c6e3e4871a8e3b1e0c38e4f0b8a1a143c33b4e9b8aba3a6a784c6e706613c1e37086a89e0b16fc19480ad04213bf60cf82811df93b2e2958eca9e071d843894f018672137c26e83629dff1b9c2794761902a1d8213cc19f04f23bf602181b89df73bec0ec81d31a4d3bee6d181cf1aa13be677c852f0a5a3a0a77ccd730a5635d277bc0d708490a661938298838f068402f81c69deb0a7474d4ef381020e824d6c40907e226b23aac8250ea93bc63e68721903a1c82777c10f024905ee30c817a9ddb199c33285209dd706840e34e9b83423a6a774c20706613b9e299864f0b013b9633484bb0d513b8e096847a9dc316fc0de82129dbf02041d247d18fa61f420bdc327037a16fc109817b05353b7608682c502493b6e331813305b93b6626c84c109dd3b5e2f680d704593b1e2808ec70b593b5629481b29da7152c025834a80cf06c403386ff8e6a196e40b86fe8caf196c35d86569da31fac39b4ecf83ba06c2766c02f077602dc04b4ecb8cfe16b2764c5011d8f1fa440a87d6835f065c0d74ec5832e00d40da4ec38b1616a2760c1971d7f095c0da4ebd8b1a16a22d5c67f0b551fae40387ea9d7719fc2fc46f18de220042fc4eb9822e063275bc52f04b606d275ac631022a115a759c191030213ac39488250f953ac60728eaf8e721c663f987189d5b06043dc881d0e553aae04b83f50b513a8e325864d0d993a5e3b58825101113ce26c84f28b5f0cec74b45ab8b5e13dc2d54ea1823206321d8c58b076216b274bc59f01160e8a3c7c2011d411ab627d8572818f0324063818c8d571aac35c86ac8e8306941388e9687c3137c1f046f98df21d023a5cea30e951e1e40a878e8dd71bac3c34d79841235e2754c8150e953a9e087818c8fc316342c58dd68f471bc43d146ed8dda1f823b2c6f10ec91bd61c586f50ea13a962d6878f1d4720543f44ea1840633023cac5350a7239fa37ac6f50f291cfe40a873e9d3f1d8c3a6c8070e991c3e3fc870e82270444089802a9d3b042c084802a9d37017c0e44e9984ca032c1164e978196178c1164e95830605a2748ce1f076a38a2747c18502d106c60cb81b09d1b3a3c7468e911ace08dc6fb4e938d7207c417a4e8f9d1e093411a82491a993a4611d82511a7d3a367468e8f9d1e090412b8d3c9d1f356c11e8dec9d1b353c6f182451c35267e5908409133d3a2e59f83ff134d3a2602b805b0319) (q (ReplayFast.packedGroup 6 0x16541cf435d80aa0d722aec675028a0bd202fc05f0ab93c0e781821ca0d718f40ea8574a087154c82d43b380ee0ecc8214eab876a01dc2c58eaaa0d315441af5067853a08a2764cec920b9419631b8464a0c719a4247506184aa053475881b4a0bf167c1d2505d8776173c2d450338b16173c81942e185c208ba82bc0770b16415a82dc29d0395416633586a49fb715147ed5057876a0e2a82ac29d04593c367868f58a0a7022404582f4a0a30d6c1b1805507013a9603b858b076a3a941c54c2f806a00c4617476583e20504177474f806e0b5405f81ef0e9e3aa43b28733043a413e27c81b4a05300dc7864417818a176420b400b801608723b3c3c120511cbe10e87670e5d41363748712a097143c2838584a093005401180a8a08f16342d682ff1e293aee2ea8ebaa08b18e42fb504388de0e32768ced10b5101e603c858f20830f3c1c54ecd8e0e3b3280fc2d5203d40fe06080e2a07b14342dd503b819608c281cc5150c2540de03a8096a06b167c04581f4a0670eb42d450258a4e091c81250318f461e2a7cdc5291f361e12817c0690cb7196c39a81b09d5f02fc1218eaea04b175c812502d803602a2755c7330e761cdc3c387070fd63aac1c5502b8a860d12814c47f1dbd409e02a8360a04b18dc2fb502381ae17b41185021840a0a2a80fc001000607bc74f821c8e531d6c394501d81c63d7c2fb501b8bc608aa80cc0750135405e16a90158b1a3c8a809c7050e6d3abe0718eaf0f09404601b900f81c63abc0d9500d8aa20d82805c5d9018a1052804c7f30e71401e00a81b8a00b038c38c8739036920162fb880520071cf40da5001807a3f5629d81b896570b3c07d8122958f014c0e14ab9830a3f524d0cab913422ca41fa89a4934310241f889a09573269c59583f3167d27be4f78ac705fe2ae27cec5eb1f393ffe30c821705720a5a7fec6610d1106b601b81ac9ff702540c781589ff3060c24b4ff7821e04827fac08500f60f1a7f9c03103b214bc12886ff80d21bfc0d94ff1828a19d42494fef8dba181432a4eb78daa3ada7f6c6e30ca913c637184f09fd704ac33082dc9fd31b8c279429b8c3e041c14d4fe7895605627c5c4ad05fe3e2a3eac7730fa93f9630b8642944f04d40b240d181aa03440c642df949e29fc16f89de8937129c254849b144d3f8e20d84529fc30b2c08f4b75827206324dec9bd1712274c1f98b74937b26f420483f516e126f64e783f113793dde0578f769f87041c7e14b6188122d0223dc66308f516262c489cf13a60ff44da45898b120ffc2048b648b132e242008b608b0f161c28185888ee3041c30f81810ee20a627efc0eb01f200aa7eec5370c253f6e02481be9fb3108c2184fd78cbe1a227dccfb902ad3f5605381649fa7085c76d4fd1842e0b727e7c0cb04513f3608a84589f97043c22c4eb789d63adc3434fc9842e37ca7e3c41b0d82124a7e2c33d067612427e1c61f05313efe1c88fbe9f83041c30f88269f7f1ae435e84951f7b06141f04fbb904205627dcc7250ef93e2e09586611f1605627dbc10f10393ed60c284949f67106c75a4ae580761cb40154ae38f0604b432f8181087e11e2567c35107bd260e56789828e431c840ac4acf95ca10242008ae3159e3ec63738f749f5f04340914fad869a0dea36fc4c51e0d130e36f84c29f57010c0dc4fa9827605a27d3c6bb0d821aa27d2c7090fe13e8e05385b902d63ca40b486a90d5604dc3338efd1f4307d41064f9f8c521b327cec5e70d993e6e2ba8f998dda1cd27cbc67305e93e5639981b489df1b7c27745c385fe170a16fc12b0cc20b7a753c4dd1d4d03b607880ec9f27106c78e4f918312047a7c7c675092d205620d84968b871984095832509561b540c884d10f961f343bb872110020b7c16e815702b21a24343881500ea16342eb80bf012a16a43f48ea90ec21cc40f6821b0c3a170c3eb4f8d807e02a27c5c68910431c9c4104f8989323db223dc13308f53e1e0c481209f0b014c7754f838aa63baa261c4c309e115762ae83609f0304b42528f7f8cbe11ea7bec4c109d93dee2968f799eb23b442d64f77872a02327bac4bd09e13dce1a683e31ee31b1c22c4f6f807a06e27b6c207040a0f2a7b5c03d105d3cb639680709e37154c79d4ee3860e08ba76ac0e50016026a760c18902493ade40087cc9d67010c417c535037120b63eb87ca8e5b013c028818c81db03b401546f38de61cb2415c551105314c42c0482783021f6a412c4291d69208e24c8436903b0d3422c481b8daa12ac275481781ae17b411748158d0e14ac344480d89a23aca0bdc2bb02f513be26c84ee900f0ed478d46f580f21bd23fcc3291e591f4e2698ee28f9300dc75b47bf8a5e3b023c2c1971da906b60cb81ac84230ca410841ef833607ba0f6c19b03d90e3e19a838e868b0ccc1a2434b86660d2a14dc327053506fe0cc81be84270ca4109438b866a0e2a14bc327052d0a56193829485b70c9416d420f8652083a0d9c197036506d60cb81b4843b067410e4415866e10521a3c333068d0d26199834888230cdc2084419866e1062209c337082511ee269847a88ef134c23b46fb8f0a1bea3bfc7850efd1dce3c287728ebf1e143af47498f0a1d220c0c7d303011c963e987248f071f4c3df47118fa61c42007c783001d1cf63c1873c8e131e0c38447678f06) (ReplayFast.packedGroup 6 0x3b3e0c881569d9306440ac4ec78db23f92762c4d909b62cdc50184ab16792ee612d824717713ac621d900a984f099c1164c25818202fc5f146b588f21ad437b4bcd858a048a5e2c4dd09b62e4e2f084249607062c61280db0242309406d818b09ba136c5818c090bc210945c98bc11666048a5c9c0bd0a5200dc5e29004960730945e98b9317822f145818529018200dc8308bf7201e076c1958bea96072f4c0298bcd160601c2612cc0d0432159419f85610a022ecc5e0842b181210ec2168c11184e30941bf4c2789b213742718b2e984b303435f84dd0d92158408e865917d618f40ed8a6e9843178c3094bef806e3ac40d94bed849e06ca5ebc53b04f606e25e3cbc702a22ef25e7cbcf177209545ee4bcf848608fc5de4b0384320cfc5814bcd80722e825e2c243049e2f4c5f58be1175b014c14e81c29727062c36480531666209c15781c28433137426f8218970f09fc8004b3384f64002596c03900e12c0e2b0837a943710942194939806e038a413c53b04de3dba3efc049205d1d4e0e881dd17251bfe26e84df06b9174e02486fe8b1f00141048ba08acf136c26f8081074d140610085008acb0db46064501800a2e82239cc27184a1a0c5fd402f819609b4117850703710016017847300090ef60ff8bae800b2ecc0178bc1182a3064292800520fa0ef4214850117b60e14604819b0b1a0cdc7644501885230242ea84e5885a30721ded07d17b630541de85d316a2159427243bd8a02305436286bf0d923bf435186510b1a066c2928385182230741de867d12723b1a2b2c58d03361494604838518220cdc1de867d0baa3b1a280cc1509ca18dc60644e59dfa307220bc1ff17f50e8611981b8805f00bc60c83a10aca1634002907d005e00d460a8529034e023c82e87f10e7a08340d881db082d0e862b280050a02136c26f839f0a1a0e8400d8c150b1a14a4272858f0e6d139601a8529036213940ed81d11dd62e4c08e8bcc8a030ea42b2858d006a3054294850120321c243f8905c8a030014017856520fa30540d3808f041a159c2c68035182a14a426c84db0b9e41743f8873d0362076c18d832b17de14045c3849f1715159e2c68529032e10a421685668b1f1fac82e4567981230741c283370baa3b222b2c3b30009140626c84db094a12ac5c043b3a0fa2f6a017c4db000a137c2ca83a700e641b48428035182a14a45d98c11005e1c1c39d81b109ca076c5cb811d17d500be1d480350136054c1038bf6800f095c3a94005805e2ecc1d98007180614045e086c90d7e194460c858b000a30542928429032e159c2728565172d159e19a8733181230741c285d50e61159660a8c190a4a00140d881d103b6065c1da858b066a023c2c783c70fbe175441385670aca2d92413c5251d911f7e214811d17d9163e2928a1b20660f3c3f4878720ad140601784e7885a2eca003c02f17660ecc60c8429182a1494601838518120cd41da8efd183a17540ff81f717ee2f6c33f8f36800b300c01a8c19076a2f042c58007000a30542928429070a302477e8c1d0baa3b1c33f81ff17ed13962948ece876700bc5d983b308e7080c5e043b3885210b460e8c150a52065c1d98c0318120e145f083350bb209143a987330e62163c238c1fd17b50ece60a86c5030e41dc065842d040607f410382f51782065c29483b30e66300c60e8c09070a2f6c19a85d50b1e1cc21d9c0350a5206c43a983b303b607441198bf120ce2f5a1d9c0350a5206c43a981db03a208cc12b822917ce0a745e7402f876600bc21b43d39412127c5a0438589ba137c2a2854304332f4c0cccf5517fd00be60883b3182a1afc26e86c909be19446018c1d181a18dc017821917a60e14237819918120d941b68b5117fe143c1ad438597a6062c26e86c909b624842178ef717c20acc08e8b03051e2faa0ccc545033218dc293833508de30245a883850ba6141c28087310dda1ff42ba85f703a208cc1e84219983a303431b8527066a137426d84df1eaa2ffc2a1821908de302419e8ef716a22f841c285d30a0e067439887fd0bee08cc12283d19ede2f0210cc18b09ba1b2426d8921085e3bdc5a8850f023a0abc79d402f982a3074606863700ee0cd45c786c90d7e194426c84dd099e136c26f8b97005e0ddc10c8bd31eaa2ffc1bf8b2d16822cec59983d307a2139c272847308e2110c2208826843330341bb8c1d0c6e149c26e84db033215140eb80490aea1f7c3f2873f0dd21fcc7ed842f067a3bdc5a88be10ba608642fb4a1b89ba137c5eb8f5518410e1626c84df070a2dc424f80f514352d4626e84db20e1201e065822e8f273bf45e243b387662eca3a9c5291d89105e1958bac87673044215880717b6300c2c78c0908de0ecc3cb87930ea61e8c20b8be116a22d6e2f180cb04e208ba5a8c2d31e45201e215808f0d7e136426e86c909b607f41e48c19181a30246018c1108de201c2c58b5116ae0ecc22f879316b61e8c32c82c9082e1d045f05087853a1d02842c3bf20d9420e31f880b0fb142061e08ef28693012c2a583488ddf1bbc3c89056a0ff143c116507d89b6137c2cfc08b0b3e0e9a83dc5e3045d41e61e983d1104d41de26e84db20dd3d7e7af85f8a0eb0c3c11746df8316048232dc5b90dbd01ae32d806aa0e711842318a6aa0e30334212506f867a3bda836c4db09be))) (q (ReplayFast.packedGroup 6 0x132e2658fa294a729bc5294da59c5a354c0e88da4a25b2cfc59c849f140d402680481db03aa34b2804cd7d039a3712735c5550a4132de73583bb075a32da743ce29077632ba717c6d909d5387e1d68e1e9aab369c71781d11aa939ae66083af1cd535966db8d6503a2394a2e4c11b031915362a685c88bf740242fd4dcf80a644b26e3cc75029a32426d4c141061935de72a8db903a2359a698cdaf1aba074471f4cc59d0207446e14c9199a233740e88d1098eb329464d81d1197d31266248c7503ba073c6e34c678aae0712628c58b0b1a373a618cc6703aa3142614cc3103aa30a2647c0fb024d32366468c9103aa3182646c1df03a6372262dc5352185311e6468c5b03a2311a62ac3bb075a3312626cc4d1b92361c0e78c90989b315462681d118c131560ee8c5498bb36840eb8e169893317462481d1191d34be0ec81cf1b5934a60e98d3498eb360c0eb8d2e98bf35dc0eb8d2898ab34cc0eb8d8698970d441be4c3f8a523a1a61ccd3118aa312c61c81d5187d315662a81db039a317a62acc5518e934c66d481df03a607646984da99b52348c0eb8d569b5307740e78da8a25f14a42968e7ea25b155c7754c5583a231527cdc1d11f3544ae8958c7d1882074462b512ba256358c0eb8d24a257073c0ee8db4a0e7153447dc5310b050fde47d83f7080623fa47dc8fb07f22492529ca5914aa117c5294a6fa0e629ba894ca5114ae0ff452a4b658ade15b45b24d1fa252075c0ee8d1ea25334e40e78d90a24f31e41ba8e3ea24b3a74092512381f63cf2890c3691c39447e096849f1d9d2bf630b8afca23b0ce41bf511b86720df288cc0d7086542c632f812d094a11e2344d0b10d1143d609f90f4a22f14dc610508b85ea422c17850bd8c9242f288ac1830312023474e5113864a186415c82170ff61dcc3bf911187de05d416e510f842e1f743bcc7791fd506fe02581bea21b16e4354510b896213b238ec71d0fcd44263ad876ea20f00e405450c9860243221f4c3e916dd0c3618682f49bc733ec6f182431a9d44162da85208cb70c6c32d50df843e437c179510386363c1a880c643168d263630b898c943712cc50d50c18d8e43047ed4017802e0094054406186a20182816c011205943fe17e89fea16b1b0c36390b4a1fb3e640d750fb842e3ee285cc035217143e60f8808ca1ef41ec40b84328b33021c2cc4647864a191a87ac423092d43ce2f1822c80cf00c40334aff8c2e186457f45998b3207d2878c23f1bd943be70d8cfb048e378a86cc5e321b143b67ef812091eb23d4474d0ed21de117c47448f591ea24aa877c46321d923d648b845d11e943b6489846111d92bf630c8afc895b12b42528b569e1f178c78750eb80fa01ec0c650e981a60b8c1144a6f94f2117453750e7a1ca2dfc22e8b44a1cb118c22f8b30a1c7117c08390d6a1c3118c32150df83060aba86ec431086e178430950db867a10ba86cd0bb0865191e2688647201d432632f84a5025a432286bc49f025a2032853c4ab214e3f9a86ac4b30925434e828837aa1a306f414d50cf8a9a160a866c1bd18bd432e28785150b9143260ab882190423c9a321c6d10322190a863c34d08a543162108391091d190e18084ab0be6190c27550c38a9a16027dccfeb05fe04ac7dc50c1869a42da7edc5c71fb542f685e8520a17f03ec4c150bd867a0ce422950bb834a0cf42f68520a17314b40d846af8bda10ca2f7c2150bdd192620e8f1c8c8b19243578644a16f107422946b181660632321c7cf0f9a202c40086430d623c9a85ac4970306116a859c65f025a1a1c858c82102ad42be26383ca85331db414c50ad8a763a0a224c107089142ae08e8380a1531af43638650a14f3bc427550a58db229f268ecd1d214a3624123825b1a950c5e1858317045d429668e8cd480d700c40354e919d2232ba08ac1150561425606990949faf04b47dd8fd6a14700dc0d84ad795ae26041f98ae0a14325844ac909f87e2257a84ec05b0395426e1688586a11f423c6b9509996ca117c5aa5097828a0bda4ddc9bb139a0f944d9509585c608ba849c6d10be6190a416c0cb0459191e331882c813b03ec14540998c32191a000c09d00020262834c37900aa41a2848cd6b076a326a847c3bb1935413682680e486bf01541af508d8bae02fc10e508b81a608b2786c0351e191d3e11f874e8ee313543b850458a4e411275dc2591d753abe01b8eae9fcf06447f34d47880a351a807c191201d3b2624f8ec8a11300d40d84bed806e2fb27b0c19f1ec13b861948ee09fd70bfc7f547c9832e1f22838c0db0a013cbe3708f2e83db01d42c681eca0cf11fc1d25061872a02bc1ef4fcd8c623f324d0c54d0a9e1b321f6c4b707d90fbe30c829887db106c1f643eb87d626821f6c13b09250dae642836b1cb50fae1f583ed07de101c5b743ed87d626e41f689cc87d7101420183eb1375417602c818ca0af415c202840307ee26ca82bd057139a0fe44d85057880e0fec5af4d4787fe10245914cd39a8e33cc11e8cd29a8f095411f8d46a06740cc82b8369190d415e8198c829a3b3474707825b19e9347612282431a3940ce1ba836b1cb940be7ce822ea01f127c2754ec788be3b1a802caa7015a273a12fc21704bd3f6e2e285209e6f1b0c1f04f238112121c1d24ef78dba1942764c12d1d9126de4db83f11389) (q (ReplayFast.packedGroup 6 0x942904799800e304a384ceff09a613443848789966e1d9e4e3840717011c2626884d31236135c5b684d516f20cf404583891f9a2c0455190c107c606240589147039629c40de8bd08ce3451c40e86c70c520f741c985208cdb0f741ef86c70312116a2cac9c3080e2dea2b8c3dd07be1b0c7da453d891e12443618fbc8a7305147c744fd8b460f1a27dc4b316a512be85a83dc88cb19b433885208823270c2008b7a881b0fe45bd43f78d8e0f5422d40c987ee23aa04bc36906e2307a003cc1b000e13542688c0b180e0dc431b840d08c9001e60d80070b9e135c2688c0b06e2025c00385cf18160dc460d86370a4e022c1db83bb181e2e7c25784290f621eb45d887e50ffe03242b89025177e13f45ef804105c206e41318be8881b455c208440b8b2a14821a2c7ad0ffd001e7558c1704122e7c60d8c0b0406081c5df8bf5000e0d1439d438989ae134c26a84d116f20d345b643458f6612ba064c527006e096c25787ab0f6a1eb4375873d0ffe40ac8a981b3204a2ff45f481d101910b861299044812f102c3cd87b1095d022e2828c1b012e0b841d4808b182e0eec1d68b9f180202043b38c0708221e9c3cf873d0ffa36a41a28c130a6a2efc3e48f8d17610d1660d809705c2022c60b83bb173e14141d68c010ece301c1d4808108221e7c3fe8da90ac214f402080a885c3306c170808ba2a2081c5fa8539177e14c4609808b000e1cec3d9878885c3025c60d808b09ae134460b82e1068a1e643f4840b0b9e304c29a8bbf07120f042064389868a1ff43f4871307121036600858b040a3b2c5fa43898a0a02043b38c071b521e8405443458a0a1e1c3cf838918021d9c27d42e1973e305c60d808b0a0e135c2688345081a1e74384873d0f5e14d45df80351eb21f2481b8ebf046609145d88bd917ea2f7c06582e08f5f306c04584d109ae0d14206879b0f62304c3c4c4af181513ee2088c06895f13542689064868b305c60d808b09ae135426883451826173c205879b0f62419460543458a6a2efc05b8b95068a3d643e4825122b62ec21a2cc0b01161354268873b0f66119a04bcc1b181e12bc6098531182e0edc3e38b9f07961ebc2988c1701160edc33e852309ae13442d684fb012e1f142064097876e135c26a84d1016e2e547bc837917fa0d1404b87c30f113de62c38fe916411f1e60d8c0f095e304c2988c17076e19f429181fb17b216342d687af8fde1f1c04b44af983612bc60783b7182e0ee48a844af981e022c26984d509a23de460b8c0b0c6e11943d787c3095e1a041038bf4a2a308245cf4f7989ae13442e7840b0f8b1e6c3e280968117022c77acc131d570dc4605408b8a0a14c460b808b07520eec1db83ad173e303c60080810ece301c208879f0ffa36a46058373220e2e526d4c15f02c62ec46d48bf48f4300b401f8bb104b640fa208c5d509a61354208408b81161e465fe83671815025e26984d122b1022e29a8bbf0116301c04b8bb122a21e9c39e87c8812f022c603809708332e541b98c0a81932f7c77a8bd0812f17542988c170a6a2efc285850909a6133c26a906900aa00ec04b8b9f1d5600ac05e80c908321e843c8838918020f5c75c4eaba0d2133c0578f7884c3020401540978baa134c26a915d0e661e7c208408b8a62305c29a8bbf0a16142429184cf18160dcc5ca906900aa09845d8803b019a00ac03980af1ef22e7c01a915d1d561cec39b8c010e0e1fac045809717b2101c75e515d9eb209448adc11d17d13de603e8eb884c314d45df87c90a62305c26984d10e7609843e39159181d098629a8bbf006e096c1b28531182e302c2818373172a409c83485070a0a148c399873b0e721cdc3c387070fe61fac1c48c0107ae1d9c5cf8f790cfe2fd48ad88050c763c345f480bf17be098484a8ea6a2b714c460b852309fe16a4203903703f22f627bcc5f909fe3de28acc67d095d455e3cf87aaa2ab01ec04083e08713135c269858b071140ae26b84d52055454e0ed8beca2a3134c26a80c10825453e066802aa29b189478e421b8bb2086a1c6c58b0719452e7b785031f0940d620483f515a9204e01e874980a601c20f0d03507c102660de809903c21d2440951498c4e1b3282fc08b20bd3a2674481caa28b451412d824519d9451e3168458a28b33441238d40a28714342828584a2833e7411548058a5e20122f2c5e90bca1b3289fc6290d9a17a422d513d8bbe177436650c58cda4312876c9131222018c876513b8c46188429051058b62441218ac6e5059a0c5289cc2c91e6544de1a6881d03120f8a18ac315066144d62bd857d1dd944ce36e86a2804b00941d251318c4a1162890c595074d42de2ac86cc8aff26842bf4d1d8ad63472856c56914812e4e21b8b9308613ffe086811e939703d40b349c98bc608c24ccc071009e01541f1498f80aa01c23ecc31505960cc20bfc66902fe272c3ec860512d71ae436086548fb319a40bf82d1139505fe33489c90dae19a44b585bf0cd62664192865d1e5e25f47d182c512ba263c0de86191ffe1dbc3b6875b0fb205fc7704fa386363cd2073c60f0d5503865818c148007039c00180e09e1f030405f8dfc9cd70ce47354ebba242389a6d4c52b1d7507c60f88da89c5b09bc7874ae38a7242b2537c629216d19263148648822b18c408a472f89a62b8a0cec19d0e5d) (ReplayFast.packedGroup 6 0x1ddc88842f78956064475b41738c0e17f429040c98aa20d6a045c5e11e39001e77f808b000e135c26a84d116ce03241af817306aa0d4c17b906909ae134c2688b6d1212241c23284d516ce106c4848907021e0e5c249839d885a04821cbc1431fbe3c6217bc0c90116135c26984d116da242448384d516ce0d7c0b9835308ca0d5420d838100de26e41c4849309660bdc5a6438982860e72130c03904c105ce26884d7011605ca1afc4d709a2022c1af817382e62ca21afc4d10116135c0648909120e13545b384d316da0df4037840c82e7022c20c8ef520d21e42064c0070a6e305c00385330192173c60940c98116135c2688b6e812f3eec343408b81161aec04b8f93019103f651484071291025e064808b01fa1354268809716a6025c26a84d1082103f62598fbe8193022c26984d509a2025c5bc80c901fa2cda064c09709a613443b340978dce022e00384f30842022c2f085dd012e03243d884568193001c2f084cf0f3644f204bc0070116178421084cf227a0f543d0408b86be025c21084f3000e13440458533081603240b98fad09662c82064c08b0a161414281835f012e108427984cf08fe121c24283910f4213ec384834d07ee11440c6408b88420d7c1c4809709e6133c268808b083612cc3d0834d01910e2619e833b067212ba045cfdb01161e9c2328521072e0f8422686cc86bf025c21084f3000e134c26784d1123a246c21387a1069a0d5c59b8ef508163f6c290835f0c4a450a1afc45703120f842cd86cc812f1084279800709a6133c268835f123a246c22d8097069a0d5c1ea8b37227a0e24205852107261232205c40b000d025e2108007012e17843d0409789e610841af84d309a2025c22d891b123a3f6c1f18189138e125459b83fb16ae0e4c2ca449589a613cc268835f123a246c21080971fb60f8c0c4845b000e451c3388389091b17bc5ab4097800e134c2688533012e0dec59b445b89e61344269835f123624742108007091a116c33683dd0bc23f6a246c00709a6134429b817307862d5a22dc4d106be13cc2698421069a1e221afc42106be106c29e440b8a663bd21afc42109e60e441af818507b23f1c22d435f87220e5c21084f3000e1344205835f0d821b0c2ef83e3069a03241fbc33b000e134429083890a661e64246435f872210842798007099e134420d849303060fdc89e86cd07c618941a6835f0a6e14cc2f7848d9dea2c821afc42107c60d342058397067613cc268852106be23ac2f78f4f1de9108624b84f309a21354488891309a62de40038b7b084212348628391078614dc7ed8fbd0929123627984d509a212322b8c5370b75108626984d109aa2de42b8839108422d4a2b8c4d309a213545bc85710aa20d3c77a8b2e8fcb0b1c198449588ca14841cb8494892f13cc26a84d109a6125c5bc47c9869a1e823e3c39107851f160a2867505e51f0e16883308f6b1544813448b8c4a2072226c6c1089a1c2222dc189099e1b3422d833906ae0f5c1a684d1019211940b990571641116e22d848b07b917be2f78c0e8f5f257c2008a768f33133c2f786cd090a303a2f7c3b7182d102e2e3835707c5025e04b8c1287130cec29b840a86bf0f8c1ab834d07c20e4419d84cf07120d7a0b9c0070a6e05cc60b44fb8d8e1ebc3d0438991fe2394203884486bf119436683e10c520e5c2904173875a300207ec6bd0d7644da045c50f0a260d5c3d34007800e442c1c4400781fa0d7c1c4808b09aa134400384fb06720d341a8834f1222119421784330e12126425a84b701b62df450e81730732134426a89111fbd05ce26a84d1122205cc29c83e116361b1c7ed85ef1f7113ee003838901fa134426a87a1085e125e259848d88222d4a210c4011385001e07e835f0712022c26784d509a20cf4003837d0836244421184211fb60f741cc848d08fe2b9421b4007867a03f41af8389000e022c26a84d1069a0d441a7891108423f6c290839707c206240578c1306f243b45ca43ed8d7a0f721d1c34d1f6e1b1c1ee439d827e00aa07ec4fb09aa134426b8b6706be0e240458c1b07020df42a8835501f90bde2008b6e82270b3c32a40fd89a2135c483890908ca13545b381731f66106c217843307da2be424c84b501b6285c5b981130a72125c87a8b17028600ac7dc80fd042e2b52089c4d709a212d45b989071212119426a8b6707da285c06d84b309323ecc57c841b02e616bc243839d07461454089801501fa2b5411682f721f62c5a089c4d709a2242448384d516ce044c015845701de189456a85f316e10e7626884d7120e242426a8b67073a192429044fb89ae1344484890709aa2d9c1af8389000e022c20d8433007610341bc8c12881b106c5378fe308aa1b043168183022614841ce849686bf135c268840d16521e441af85510f310d7e26884d7081a2ca41af8418881b0e24206841b09f51e9e7ed83dd07c60e5c0c48595a28e148227dc4d509a22cbc26a84d10b2910361c484d509a21e9c59784fb072210345a944fb871214f426a84d10f4e2cbc4e183fb09f51ec60c181891e6e125a3d7c6c307aa3fe422b47a7821e1e643d083570116115c31285848e1306141eb84968713135c26984d509a21c2477f8b7916da1e841c487888f43115422981890d8e0f8a3cec0fb08651e6e26984d109aa2de43638f1c804b)))) (q (q (ReplayFast.packedGroup 6 0xd4787903f0e261c643cf8739209e1052223c3391bf10c4619e8dfc855b061c366421d8c4e0ab20b1c33d1cda0cec73281630a1200640dc8233043a09fc1378e3b1bfe176406281f71bb108760b18e7b043a080c19d8e650672396c1888e79088e11d41e78ea4843b058c2848019062606e2062c0c505aa087474f8f1488eb39e433f8e3a888f14ac73c413982720bba188c163040232ea0b1c31102c6072619e887a82c70c440e4888102c620ec1ff84c111650f265ca889882c70f24188815f1ade058c12a8d0e82c70f2418881631c750f261e481c88623072418883c9867639941d78cba86230ea4013c027003202a20e4cd6f1102072428d8029067a111c1e488ab063221a423a88a711fa236421888bb023a2414188822f14d1236647e85f110d20be419d833d0d3e241426682f70a72198446c48a788ea146c284833d114e10c425f8fe90c25229e28d8509085a1a7679f84f10c2511d645581c9067a229c08e84328793111c1e4833b067a131c218815d07890f262238d6f11020cec19e8475098a10bc34e8205079129a671182371bfd11d623a8f6c917712ac73a447585f2072428d8509067a12cc25e84750c2610cc06d811d114e218c45e88af11661b5488f8ef1201d229e71182511cf511d625e84b305f2146c014833b067a399473688a70be210b468784750486093c6ff8a691c4511d643188bd115e22cc23a82f6914f0cf40e48e7b086604747118251116620ec20488ba888f111c71d487b81ea10c2223cd6f110221ec5be8a6f11561314431833906760cf445e82ff114e14e444c88af06522e5477f88b3173e396c2238e6c973f1b5486b4b95815a20ea223c339067a03fc223845511592df643d888106760cf45be88ab10c62e5445e82ff114e14e4276886d1ce92e5619d85b907852df66b78a6f849209540e48e23023a343a534c2c9045921ee19d8a6910f63992534c33d1cd921ee6b7888110f629a426388aa94d3095407a8d0e90f70cec5348e7508de21ec47c4881867207240108019062601c42e58a6e8b0b1b5485341c986720dac0e444d7843e0ab415586c109ad07265ca911b190a22040e48e2303be2df20e4c8810a12144416182cf039216146de81d71ced2e5688d8b79190a35bc44081dd16fb39dc28485110b052de6284801903712dc62df889a8a970c642e541bf8a9606fa491c6c10d4911e626283c2887b10f423c487b814e0f12222c7db087a111475684788dc71b8c7ba486d90da248c43d4b6f8cda17f25b6cb6d12561b6c4984b6d8dae1b644934b67989a3124341912a863b0c7479a4923924624ba485c3f30812242a491c49f12452cbe19d833d20c521b643684a509562472436c873093a21b2594c339067a2c6e087845496030bfc7fe4ab18c0a436a551c33914df0e5c1bd4a6982763f12533c2c91f5d292e8488d72943b35d4715824f1a29271e82b91288c6318c412b85fc8c6318c466b8241199518c611f82591a990c3e1878f628ab31564318902692b30b147a5491b828243e2488ca4b009a296a2c8c5910b261b32358d0eb0d61241e20083e712b123fe2db85b30a4123ae3138fee91cb35cc1d68d6a90e3141481c484594d20fcc53b47e58d8e1af432c471d815e1c723e1d12f1ae614946b847b195c20ffc4c047a79afa18e46c044958dca12523cdc6e120b11e661dd8ca488cb119465f479186c614341d3478989fe08723b7c3ad1cd11da631b8dc28ecf335411f8d4a8e97355c31b8d5a80170b5400581ee8e3b0e6c1f047158d3615c2384c10d21391b2e2a2906a84f314d413c46858036004c03844858b3612141d246718baa2012336c24504ae096c67545fd8bfa090c12a8df68bfb341c11e8cf88bdf062403780f90241178631391388bbf16b43a58f148bb712947eb45cb8dca1f0a2cacf130c250e8629a83a08ae713747cf45419d1a260a29ec5070b75124621b90670865108e2ea80c1203904fe09f8423092113ee01d914e89af060c17944d18db2438a253c66b1e0d083e2df81bd094e083a026c2fd009912ee37287e4895f04ec25d8ee502d308240b444a7a2120a5a24bc6c30d961af44d08ee6892b0b1c313865888cf119c661449387720edc660421b818a086a246c3af1ad5119e1dd8e8288cb0eec73f445b8d8e373c15844519c7e0da471a444d8346067c1064421878a44841e54419834e4514208ce0504863452206c5291c4d102e29883d50b750fde1dd8cba87df315473c43d58a1a14142c043978a2214242c0435f8a26142c2c0435b8a2e14242dd41159f9a071c08a435583a23aba1a9c235156109ce1398f6a85b700cc0a6809a84bf14b476890b884bb15142b9417d8b1a16b20bcc0e1086d05d60cd80750dd104c65a8842e825f1024533404d8572085c30c86610da217cc1a987691012206412f825d21261904343868501b600dc0cb8525093205f43bd8feb05ba0b6c0bb817502f204a409781310b1a0fbc889876f0ee6172c2a083550ade07740e880df0e261c5c38a87eb0f5a16a4253846706b61cc437485db087601321adc4ed10e20c640b34355806e06c439d871b01bd05f62f986610da2085c15c835310321a1434384990c32202432085250ed2097c849825d006e1db414b83ef03a215140be81012226172c1aa84ed14ed0d56255846301be1c742b943538ed6) (q (ReplayFast.packedGroup 6 0x58459483ec82c3052c0ff84bd097e111c22084b1120a0c0426b88aa82970584221838f0752052c350835a829709d41e4833d09fa10cc0b080fb116603d443984430296111c11e82410d12327a27ec16108860e3c34d83a909630d6c1c74475867a1e721e4c16108860e3c1d482750a12145c2dd86a1100a110c0b0838f0a12145c1d485bb0d42117c27e8095079111161b88e5c8887110c13a816102960ce422284b108ea0dec33c85fb09aa10e410a849911ea147c26284b3119224bc48e861f0da6197c3ee88010d3e3c7c2f882d10cad1a7e17c85ca8cf30ca444f444584ea05840a5821509320ce419d892708be24c426284c70966147c49a8877123e233436a8191025a197c193810710a2111448544b184ea12c444f84430296085419d83c70b4617ec2b083390676213c1fa890907be0f740c486c70cf21fd42e886d316da24bc35085ca8cf302b42fd8755042606ec15988c91dc222222fdc5bf113d12c6221847582c2052c10a84090db6117c24c83390676215428f84c5098e12cc41f88591066213419381070322197c09683f1109211161ef83dd015616f423a444384ea23f44808409108d09d60b0844304ea12fc1ad838f0bf612fc0b0844304ea0d6c1c78905108e24045b886d3096223e432f867909aa12642608869031e04b439784448cf302b444d438f86720cf433c838f076a1a7c65c444382c2110c3df8461097a3fa448147bf897a239a1c7c33906760cf41c7467986720cf4738843b1cbd17ee194889a82c32ca40b042758a220ce419d83c71fd220a41bd416182c219e43df891704ea17ec47a427592321b4417c849906760cf426084bd096221ac47b890f0cbe04b4425818f012a176c04b85a30be218ec2f984331d2209d445647bf8296058419e87bf0f3a22b23dfc2150a3e231410b883a8cf30cec35084c5196e23da0b0c67902c2246233cc5cb0f7e21ac0a582150d6a19e448b851b0a1222b430983010be6390a35ac0fb05960a0a0b0c4bf098a1ad4489414b9652052c0b0886b0f7f1304338c671122505860b0814b08821efc43d851b0a1222640b085ca914f213c2008926913303d40b28f450306184c440c2cb024521ee0b0814b0882201626487bf90e6117c2e58878888312f426084bf088221a23cec60b0f39135e1658f0882973bfc0a54443897e0ea4220c33b0885052e0a5844108be058426b868907911a7e21d8cb48d13025442744d788be23f4262892f088e117c31a82ff0602237c45983c901f6053444f8f570596222426b8927072e23242b581bd19c111060a58b29088219ee47485fb8c6a2a8a221c35b196d110625e83ed91ee212c20089148297052c0b084bd0b96240c498840110a9052e594849906760cf41f6814b1226243c0c88539096a236c48c86611fd61b5417f8fb90eee036c40c8f450be21a1a0a5c3ed02c21a240a583c9867a0f2421d8cb887930ce465a414b86720cec19e844702960e3e731843b1cad052e0a68339029610ec1c7842d1a110e3e21d83391ad2398412b83c882970ce419e869f085a39640a5819109aa110422185fb0daa0c0403b833d1ada301473980350cf61efc402873309fe1e1c83c838e8bf70cf46b68e7304ae00d429785fb0f7d1a7e0a6833d1a19111e19c833d088d1a2619c833b067a247429c84b511be24bc17f84479c7210ec71a43ed82c20fb422346719096102448a43ed82c22ca4096867103220ce419d86890b96228c486832909fa02b434f83ed06611a7e15a82c50ee22342344c5cb122d19c60b0844707e613f62e5885488eb134c0c0872b0fb61ee421e44478b9624aa0b0cb2902c10c46313865482c30c44119851b0a12058431a84471e8a1a7c3094447862210b40b084470656146c1198029045a11d431d8de488eb146c1198029045a37b444082b91189111e11980290a363b8c1628f571e950586195831104660be428d802906760cf40b08447045a08bc29c8475122e23ac3138a67121e246432f886b025a126419d80db085a19547f686cf122613340c884fd0d1111d6338842d08ea21ec19c8e1d049e342223ac33d087611d46b6833d049e3432338c33d0ce2226421d8e7291330ce47304671867219c443d82511c3921ee19c8d688ce30cf421d847504a235b223ac33d1c41111e1888339067a21ec2238475085a2204128867091030ce419e8e090876381a43dc3110676245c43d842d11021a8426288f71d22292c1288e0491030c440b08917123221ec06d886b09320c1c46d884b031e3ee243dc87b1fd2244a43dcf450d3e24642f8851f118a0be424c86d50d6a12cc487865f0d0e20643bb8fd310770c1c46d46b591ee0ff448a4161862208cc17c84990a3614240b084c1096e13247a286130be21ad422389191226243c36a8a670cbe231434388190eee3f4c18488da8d6b146c0149074888f0ce419e844708ea093c338cde7087637a223ac339067a351421d8d42888f0ce419e8cf1087633ba1e4c0350ce10c46188816109320f2407d8b2911590f2617c851b00520cec19e844704d2218c1178539115e1ad409684d501b60ce419e883b031e0f240ab871f08ea1bdc21f8e588d6b0ca444c44758f6e135421d84430d69111e19c833d1bfa10ec6fc43119e8a146c014842d088e3b8c188444784d60c4619e8311088e10ec6a08cad19da) (ReplayFast.packedGroup 6 0xcb427942d9888206f441e8509118d067605f85d703390b5e65181d1196104e62838138852f06442c2429585f218c2107c2c51ffd07ae2949152835312cc86241958b8a1c720b7ca1b086d04e628790d880c30c8c2654029864e1dc2012c0b100c1005e0b7801702720c740ca8025088206940d0888d059622dc28b8029119505be28b8017027207ac0b78139002e1b840f5820f0fb2123c0ca80250272005c22081a50342085c6ca81bd081206a2107c1950272005c18e8025088206940d088350596145c41c883d005306f401441eb8272110c00b41e9877632b2012c025032b06940d180171e9a210447081390dc2132c20088d6804b005c09c86e10fb2005c09c831d097e009444681950a2e232a0cac441034a067c0d08513042e06f4690825704aa367c66c8ee71b36077408e8c52804b005c09c831d097e11040d2819f0342144c01288350a2e20f410b81bd1a42095c6cf8ee71b3615ac2e58852804b04e400b86e1095e12fc26580250a2e05be46083fd0986231a012c019088202b428e85130a161464012801702720c7415a8217041e05bc0ca888307fa06a62618886832b085c2208329034a067c0ca81a1034606f47708bcb1b1634846cc87590eba07ac0f482d7035606a419a876d03020a5c08181010c3a186c379416f888202b400b8139063a0ad40b782d9037a3b84884829485b3172c448420f8c32083c00384fc841f110433182d9041e221227ec6190dae11042df83290ff61dcc3af817b0802220a25fc839116e005c09c86e10996123e20088a88273005c27781a50346005c7a68139097e2374247886e897f04e40d281a3002e3d3425f8409108220c417d8f2f107112fe09c81a50346005c7a688e110ea0bec27e41398a2e12fc09c883d0a13102446544fd9e5e22da09cc4fd02710a463ae875b03020a4435b44fd897e11040de850889af127c3e944c18a12221a247c2fb1e5e22c209dc13b139510f60d081a31b1d04e60d08dae8053085c6ca4017802e135c0148857081224ca014c511087a13f42858513098206940d18029091e22dc17e830111c204e443a44fd8a2210f400b84d70812146c014848f09f9146e28585130981144600b84d70a1320d4204888c887b005c26b851d034a067c28585cb091e145c1af86130a222254448887d0be61424746811d08791446285851d0c2606940cf851b1d1a144408e89371a3a24ca28dc51b1071144622081a5033e0684746811d0c6235dc2f9866d0a22233a28dc409116d145e0d281a112b114460de8d24802f1b9c00b4509834a068c17e830110fe04e442d40179db23dd400b44fd834a068c41c82fd0602210409c8830802f067c2858519034616ec00b820c89af24b425f84d7091e22c226bc1a503460bf418088dd027221ba25fc8870342249425f85cb12520d7c2b58db48983172c2c044bf910e11040d281a1037a256446344b1a0123692014c19f034200a461c448f834a067c35a40e7898a039a23ac1a503423d2a22ec10f226111366d58e3103a23562223ce511ac209146f944438b72029c2264441906e22842048eff113910f60d2819f0bfa359a1f6cdb91ace073c64043c98d760c1419843978032181436091351ded057e0eb81dd1a5902060af80811f190e1e5a18a05094a2cda1b5c5450a5207442ba433b86760daa19ec4cd17250cee1b9836719050ce600c8189015e02c409284fb02450c5e1b78e1c85bb0c3411842998d861a9a0e4c6d509d5058e16286e106160cc20b0c6c10d4d052e36c900e82730c2409c4029865644aa013c2ff1ea100861c386e88033058c594801902c2052c278892702c200640a584f1039224bc23a88b30cf20084439802709aa146c014833b067a17ec36982990a72123c46f822f0cba147c464861f221d0a660b08019029613c40e4892f0da617ec010887308ea22cc180833d085e17c433c802709aa21b448e812d0cbe3c7c40f88190f0610f43eb4161804e008400c851b0a12144419e84e108be058447a8879085e10c406d80fb1306184c597892105320be43708331023a3b9c88e4299a23e1c8c3b688a30a3600a44498f570532234408682c505560c5c79a4299856e43420b0c02102c211d442e886310be3d5c16885e110ce0adc0de8da282c31a7c0b08019067a10bc2f8843101b60a640e489350812216214cc49f03221b5485941c980322ac20b0c1c902c21b5436d86051269072600c90da82c311d4302802700320cec19e8431039214e47e2848f02c22d6c094865d0956147c45e88e311aa085c083861f112e0b7415b82990ef5072648f84091099058606d85f106760cf429c8fc5091e2d6c094865d0a3e3b3c38f87250eee207c34388bd11c63f4446a40278042006419d833d10d610bc21885f101b603ec4568027122606440a58605123212ac36a83012166243c29c88db16b63ee428f82171189052e0138aa311e9009e19e8019086203ec217851b0a121a72010c1c900332ca40a5816100321174479840910850066013814b004214242888019067223b42c180712065052e19c837b072e052c13ac2050b95009e260814b097a009a0b0ceff0ce103162ec80c4829705842708b290cf605840a5827510a90e3e0b2835b8306048a13ac4091261052e23a8b79029505860b0827511fa052c19d8203078d09d64538161897a))) (q (ReplayFast.packedGroup 6 0xd520aec27d02ba159426e84df181a2ffc1bb835d172d05760d9827d02ba18d458181d109b213745298c0c82bb15845d980051606136426d836b17420574344860507a62cea13ec59504f90e16002861a84fb09f431a84f717a60d9413d8bc106d730541c2852906d61f8c3f58bf7076230642c782550bb10ec60b483a90d060ec40be83b284fb165413e84f717a630540b481b304f61b1426d865b10e211c406d842b000a163c2ff8bf718122e8460c85670d06300c2378a748bff047430e4471982a126426c818709b62ecc0b3847103a22f1c2ff86a1093a28a42b58a2a8d4328cc2b58a308bff288c2b58a2488e3126426c84db08e22f1c4f189dd093a276a238cbf702a209544eb427d836609f413d847117810d565e0835517c116567c4816889f3126426e84db09be0e045c9805500461e4227bc27b178217fc238832b02d206cc32784990bfe14cc2ca86c50d7e4432238c4dd0932136c5c980bd086241dc0d9823304ee2ecc5fb8be1006e054407287130e323aa43b08739036a13dc27c852d001611c460c45ff8bfe082435046b588763b4a2ffc6a1036609f432784990d8a1afc2ff856710e2081435446a1884204741be442182d2126426d84df0aa23c0400d84208d13136426d83871d8a127c24e8a0a8c5341bc2174531848a095c5ee41b38c5206cc2988823023a1a2419f849902620df428785828d3b136426f8ad68d132ffc31481b302d2126426d84df0aa23c0400d820908410ece1d98c028cfb118c22f8b348c5317fc24c8169079604c428a85668c3708145cd45ff82d212641e14473a0061fc20d9c27b182a2f4c2ff868903a211cc06d80370c36126421a90770c5206cc60e8c1917c21ce433e85d70de1186e5e9827b0412186a239c27b182a17fc5e9861b0d120744239820517ed11ce2c782f9093211cc60e81690752095c60c81af0e721cdc3f987eb0bf213fc765468984f62f0230dcc150bfe12645e081d1183a2e84002814f01b6096c21a8bef20ee186a33dd06f086119b62b4856d13c111ce340847284f719b413c827b04f214d424c84dd09b606e400a8b928cdb41c4336827b84f6208a336d0710932137426d8437172614ec803461d83761d4c0eb8b908bb300dc7cd43ab974e09145ce416989b60eac33d81690c3a17620b4c6890d8a19b435f84990d52061c0b446898cda19ec1d58499030e136c4e586628cdb0c6418d866c8cf70eac26c89b109b20eac26f8679969a0fd45af467183a2294a336c3ab09b2136c3318b6316ae129450846638c62285424e8a0e8c63127c2558b5c8c5318a45da8ba9048a2eaa314cbb917ca090c5e4461d87e2284c24f8b588bb30eac26c84db09be2d2c5a6849f141917260a88bf8826304c421b43ab8b920eac2ec45c9a0da17222ecc5d9077208245d1461b817e2f82304ca7b0be629e22ffc5270a522f222fec5d50bae17ee60485e9a0ee2f822ecc3b70756308a2e4c4db09be3bcc1db83b9174916ee053816a8b0b1b1c35e85c70b8a151c32a44498c3e11221e4c2c10792437c35c83308af31b941984577810e17222a3c6090bfe0a422a2c5d70a5619fc2c685f90ffa3aa43b0800a8a7302bc058844086970d2c08884548a4314cc3278c208a3f096c67444c1897a10da05cc0b91dfe130228ec41b08a9146e16c81208a33017482e45178afa15ec14845119e7a0592285cd67048e34fa284c0b1005513f61618fae896f1314355413b896e04ea27dc3f5213d0d2e2298fcd0c5208b21a3c65f06960d1c2a383cf0fba1ee47bf44f58f4a1fba278c65f093a1f5c3e581c8899715e427a85768987155485b4019803223fa25fc019220912be00c84fa82e700640b94261803209821c4c0190711123e00c913a89030064892447580324452221c0191fb503b600c80ec888300647ef443d80322b921afc0191dd90b6600c8e9c8057006401542918032148210ec5e90902109205cc017065602e20d0c2431b2d02e605c819f05b2068410e8d230522005c1af831308ea22921afc0b9033e0b640d0821d1a460a4415e8475119d087605c82d9034208746d18291802e0adc15d83131305087623a80b905b2005c28e81a50a16068446783130636232c1af88a50c2615ac6cd8245057a38ca05cc017040a0b640d281a1043a02e41488441091e110c21e8ca0891f005c10381a50342367421ec2370879110641e8441015a067c0d081a505b234845db8329002e0c4c18383191196229445f88650b7e08e411d812b031e1fe46648d350eba10ac0c0914d1a5634b421f88c288870b6400b81a50342110c128824f046e367c66c83bb118210b47b64443887a005a148c0b90342069410e8017052210f618988a485230b640d081a5043a02e46c9819f1a46090c1228cdb1b5a03d4302842d10ca234c6d384f10956231a05cc017040a081c16c81a5033e06840d180b90522348c6c98d8d194636ac01a843d0e061c1c754873b088510f61dd9036852302e415b8017062620e205cc48f002e081416c81a1194a110405680b9056e005c10382d9034210f46e083bb000e0b64220819f0342349c2c68329006a14b47ac8f7b0e661cec39b8ea90e0e1fac80a90190b52198409585bf0da63b843ab82910ef1123e16c81a11b45110e80a82171eb10b6600b832b08ea0b6218ecd5103a2389a16cc2d9002e) (q (ReplayFast.packedGroup 6 0x304426e84cf09b60fc41f283f3079e300c83e908501922f6c60c8ba1033614ac2c685a90fd21fbc3f68ea90dd61cc438387f3202a15241a18341000217e409583471381012e60a8021183a18dc023c4d909be26f2010c169026230442138c0900620014599811d17822ecc060803712721c6439c804b0062303408e8bb316662f0400281311822109c60480c112721c4c3cf8037032e03845d080c918060cdc26e84df20d22ffc21d8eb108262f841338ad3008e0082070c1311822109c604842d176603040198179066e00c4002818b0246038c59987130e322f043cf8739032e1ba4023804b982a03840e88784808f011c60681311822109c604803109be41a45ff8eb1009605720bcc07700ea0eca064c1311822136c26f9080806330345cb8031026230440c584e5024100c61b980c9000a13740bc852f0062137c1058bd2843715441be421986fa15442c041b38a0e16020bcc1b3178103261b981311822062c35f86c9019208641ce8650819305e41b982190192001405b82cf12e903260bc83730432086c06483cf174204c460884db09be4204601421b800a137c1678abe843300140c584d909ba048407d8ac11586117c4c140318062073c2e9420b9eaa0df20d9c1b302f106fe7a382b2836706cc36f41bba0de10ca0c3c33317fd05765f0904317a50016002832b02b903260648bfe829f00c40e787de800b00140a78bc104aa2fda0a7c14f183a061c5fb4069806201240e78068830f001412b8bc0800b00145f086c5030e07dc17a81bf183a08cc29d81ba837f06fc12c8bf6837f05740d98bb282bb05745f541bba00e41ea002c15d000a090411f823d029e2ed45e481bb20e1053e09884e71821001610a815d000a091c0a78be7179e2fec06d8b330dbd053e0a7800483330db413d414f83fe090c5e04005842a053c5d9815d033200140ff8bba800b00140cc8279178106ee5f8827917910666122813109ca3042002c005026230442168215033208141d54199a0e20e120a7c15d17ce2ebc0a7827d177a09e4280414f829e2eba0aec15d03763bf40ff8199047208d45d74199846605740cc8535037200540dd81ff0d8a061c0fb82f520f63bf45ee824b175506ee0ae8233033206ec129824d1d660ef20ddc15d033208cc7598bb50496105a0ccc2b503160574838812282d3062c0a7812282bb057415a837682bb053c5e082511839053e098842d182104c61b7815d0d92062c098816901c206ec1588c15029e06645d983b10e82303431e80fb130608dc5f0419982ba1b240c5813102d203840dd82b1182a053c0e8852917da093c808873b017a1c6c5e28c250432178c10d4169826230540a7849906de076c0b480db1d5e17a421a416986de053c24c84dd09b62ecc0b48251046e18a45f24169826230541b786c902ba1afc3298c1d0c7242fa0a7c199172e04c45e0850120e205740b4849903161b2410580e103760ac4135808f029e00cc21087130e7e0b840df84f9078906fe09880e1182a05745f581d520e2126426e84db17fe06fc147867b17c10b86098820b01c230540ae8bc10a0209ac0a78beb03aa1b240c581bb056200cc21087130e7e1bfc2388bff07a62f82135c26b1781082e0988bc10a0241c460a815d09321afc364865317d610d460e90770c72094c5f089830bae0a1c17088030e36000c0a7820b174111c609890710932137426d867a8843037c00180bd017e03041198bc521e62f8a1e9c28f037d06660318198876304c40ae86bf0d921962135c2011741086e49c80bd184a09ac11642199272000c06085c8826305740c584dd0d92137c098836506de0f4c23884f71eaa41a41b582b1008e0ec4210842b1dfa2f0410d8219172e0734018806884371bf43b0821917c2302414782370435108627b84210a6208045e0453189ee0dac09884df008e41a41b78365183a3fcc5cb43b18932137426d83b089ef0f4c5ff447187a6126426e84db172600745ff836b89ba137c1b543d382ba062c091847107a62d4428786c902ba1afc215865502d2126441483c288e30f4c5a885150ace05a424c83cb07a62d4428786c902ba1afc215865510510f4e098836f07a62f4c19f837d08df154c7c243d386ca0f4c60686b518110f4e24c842f086230340ae86c9031606ec158874117c21e2c3d1878d0df20a3c75881bf039a1e4a1d8d06f0e8210ba1b5c55106c509ee21d86b52062402a098c36f181a04c41b383b102ba3e8c07a868882630ec40988c0d04f603245ea8bc3039a0dac26c84dd14a50dae0ae86c903160ac435f86550c1610ac1b543b182ba0dde0c58122826304c407d8faa86df05745f5436b8e822f040ae86c903160ac45ff84dd17a62f84604828f046e10ec559427b8aa6160c098c533026106660ae8179831604920aec15d02f2137426f819882f305740bc81bb01c214cc3278f4682f3057426e84df1eaa05e413d837c84fb14c45fd823d17c909ee24c811d086d05e60ae84990d8a062c35f817901b6047413e836b182a09ec7b486890b1e1a8a1b5c15d04fa154c2c181318932141c098427d837609f4070417982ba06ec24c8179086e09f6299864f19bd09ee1b6836f173106ce13c907082bb09ec5e0827d02ba30540d9864f0b0d0d561b38bfe8193137426f80c882bb057406d81b3160609ec24c843120ee) (ReplayFast.packedGroup 6 0x1e9606591188f472b344bb840915951e7e281903c86833dc41a045318b6a14c23cec6dd0d4d1e4e0e3837a8c5f18bc7c247918a1a14142c146af8d5e05ba3c6c035006e325233cc679136111c60a684708367143c0d9466d8cda28bc2b789de8f1710241fa8b1689f728644a583f3145104be8508845214213ec097478588860f8a3bdca6112ae102452f477994a22c942b58b228a7b145429e47738ad626d23b8c77104aa08f467a47719bea090c68247599a82334411f8d5c84e711bc139439d8c3e0e722a2c2410a8918c6296817c895312a431841398a2a04e2017c043005d17ee36b85fa8bd7064440d45218bc6309a1c2c6e10709099e133852081030f0404041438bd6050a3abc3790f69135626a8fc081330aec04c44d1864e13423a9cdbb075e329239fc25504ae33fa1fbc3f71cf1089e09e82268e633d0c26747198e323892397c55d20dd06860d08cdc86ab020c1aa472d8106021c0cb43a7874e0f1a391c4b307951c7612b82411a911c661db8e288e0719fc5214227802e089c17a46ff81d2048a37ecb25161a2c9c0268aea8df3088c17746cd8d9a2822379ccd31a06357c1218df08dbf2aa45438aa71502013454746d1947e29ec18089dc844f07cc11382f28d9b27fc505804d13f11b2654b81bd15e11b1621880d11725087610e84368d7f1174087906902491ade10a8fea8ae715cc07146b5838e30e2358c66901c51a8636186a882bf311c0af8dc5039e35f233bc6770d42358c0ec8c7c8d43076c0ef8c408cef385c6a781dd18e116562ca8c7d03a636d22cac1df03aa315a1e7c3cf1a9e34940ea8d62879f0f3c0ed81cd1b6903be07b80ee87930f2484a8f4a891b3bec639448982ba0712209c35d0ba50e1e1c384131416127c59e444594b6295425589d8879f36840e88e168283143c0a08489005604f4785414385d6034c11841418286050433b438987120f3a1dcc48d19350da662483b918e9087e10f859486c7006c1b1436786ce396c1b48e7686cf0d9c222461b963e1a8459243418682451c14841118222186a18ec31d1b451a8e0ea81db1a4d0b5e16b8c988d43117c590469d8c0a44ca02ec05d021e0d8a344c0c701a210ca243cc5f18890e9e1d38487079502260448389074d17f62fe84808d072024320467b85b200ac06381228cc732cc1da8e368ca336dc63f81d71ca5087610e84328c53153c31946218afe3d4a30ec189024509ce76e8f1104e5186e20f84548bff063477345fd807e049a2fdc6d90da22e2a139c55304e517e613d827d086517de36386bd0ca917a62a8914681df03bc01545e58cea425a1b7c6e506dd177e1ca83e08bb32bbc0268b448ba700041b0405b80b6070a2e4ced71ce116a66ad8d3d048e33322cdc441024116561618f52839705740e545938322063c4af434b9dae0d2a2c8c5930cde0a422b9c5730c5a0a422c7cb0f15da2d0c0268b408aff18bc31582908acf26b42b345778b36038a2b3c3ff137515960c58e988a3314642b28e550c76392a2b2c6390c7a39322a4cf5f01c914c624786528a33386c70b86371c25142e36e86a48a031b0435c865289f3310c1ba8d7089ef088c01544e79c36096c67d44e58c060a2a113c2270521137e08d82b289bb046c07044db84a6359a26cc0cb0055025e096865f012d133e16c8122835b40a40d644c38112038224dc1f30b4111c6019871b0e0e3b52002c005130511ae0b980c8887b022404281968877062c11644358b1a177a210c0fb050d0bb617681f4883719a40a34005800a118c2308ad8882f0a1c0ff8288882712ac24e8a0287cb05041e9c13d00550f4632a862104590f3e04483a48793043407043bd96de142c66743b3860a0f221d8c41b09663fc21d5c10f0245016e02d805701c10e7636b82bb0ad63f0c74b8640870b19ac18586a686ef021c07042f78cc20bfc17b436f8c4a19621b5c52d035d0006000851886bb00042614355800215da1a3c00122810d1600086b0868700042c84341800244fa199c001205d0b86000857e85670004875427d8002179213dc001227909ce0008e8884d70004796420b800245220cbc0011d71063600089a0831700047ce418780022dd2068c00101a105e6000843c82d30004396415d80023ce2098c0011d4504ae0008ea0818f000406340e380021b32070c0010319032624786548063126c3314001981a000426f84dd00620d941ae83548043143c2838582800b2b0c22f8ac08003008460e80050c762fac0188637182a000408e843309b6137431a904b084a012e00a801d00e10016010800503161afc364804b0caa42fc091404b800a0b2c023c2d1130500060108c1d0bfa00c4002800100da011c5ff836b182a149c31b85f7068a11aa023c04b006200040108c1d0bfa001435f86c9019211ac3d687ff0bee011c291852f0caa0b3c1e840c98042307401880050262304431d863717d6305408e84331766103c1e785fb180602fc83e908501922f6c60c8ba11e1a15145e0827317ed012e00080050316136426f80e315a9000601080310d7e1b2426f804b0caa1944834818717fe13a400284d909be0b3c000869d206a25e2025c031000a062c26f804b20d2061c5ff84e90002038422f898301c703ec44040e18042307400284dd09be2dac569863b05962faa000c021183a17f45c780050262))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc3ed442f8fe617cc4de441386020bec58a43af93a210045c5435d815e142214cc78507d5033610385cb019909f66d781cf18f105863d7877a819b13bc0af80cd0d261a2c10380170b62215c0ae869b0b72022c101820902c2081c00b85b1019a215c349868b011617fc1ae903282c317fc89483690255057e045882a8257415c44640cd89de0b2c045882b07d6022c41585870b6216e41038017040603340af9033058a164443b853902563c8c1ef415f8412022c0668691065e20ac2d885b9040e005c10181c706ba12fc32484131e46220c2c3883302be0ebc30d40cd865e081c0b08299085e10dc35386b1019a09f421283571f950a6635e82988e5f1cbc40b48938d7a157a0b0c6bb02c1224623a8120911b267c5914303860624ea444cd1f1875221e1f88946910b2bfc585861f16fd15fe895857f0b7915ce2b98456910716e482b437386e60dc464348339066294238ec71d164d220612a82571a2921fe2fc8259192121f66348d97039e350243dcc5903a2321a419c9550802295a415c38110560df23fbc1cf18c91da63b48dbe8d4f005c2da835f0d4d1fb66ae8def048a390a175c0e105d620ea3ecc52f0a523a0238ec9ab08022d1a2bfc23d04ae31bc0ee8e0e837f15fc0df4715821e115c338c6bb0ae517e66ba8c8b039e370a2e8ce99045a042409044478e3a111a0a1c1c500b6050c0ae45bd989e36240eb8d348b47313c1208c3c89270cbc279430392ca0bfc4a9408b9dfe022a0d0c977159a0fd4564414195a227c417f8aba818b335412c8d8881170b14165808b023a03141b28207002e0cbc2e5909b06ce05043fa8fdd0c92409a0a0c6010d160d7425f40c5840e080c43b808b06ca081c2e5909b13061f6473b846312fe101c570408b8596050429b80c5023a081c00b8203158e0cbc2e5871521ba10c42d8868b1dae215c045818d06ba0dec2c887590ee220cc33881a08283081c101811d10ee1e8c062c5b70b720ea408e820703fa080c104887b098e0efc0a0842705a2445c3fa8fdd1ece3cec78b80c51aba0c0c69887b8860720d468040c586061d644c187b9107215ac0628e688607124c4c187b9107215ac1818ddb05aa3802249c25510f10506103811d0b7216dc2d9887b096607f410182b5086621dc76b832f0b962b1c2c8806f00da124c0a087ed105116465628ac3081225d2249c20700c616e426383bf0b96260c2d985b703fa080c037806d02821ee4698837b0b7217ec1d48207002e080c10485a3107215ac3d6834f003217e42de85d10fee1d140f284930a5e33120a0c01705e20bbc0a0859090f70b4486e4879847a33b243bc4331dae0a5238ec71d1b0a08f4706487589f625241fa8a168ae71b04363857290e7033c11647a38f621e8a437cb07154e4014770483993ea2b9c17f8abc8f6320e43d8486d9e363a6c1bd486b82b60d1220dc1c502ba19ac20d45118a06143428788070c41106e0e281c300b6057400d801d0835047e08f8510908b0eb471b43b98772006c00e88448c7f1b6431f486990d2094c11d8cea90d3341c11c8df68ba717cc71543778afe3cca08fc0a3013e0b6408f408381060dda1b1c0cb06650d861b085d30036051a0cac19506c5219e64981d518c521962c6885490c7095c71543179c4e0c5c639485f9862077c0e98d9089ef13dc1e3485d84820964674485b814e42ba27bc7230b3d07c60f884f705e121667138c7303ba354242bc6010c1a0a4242ac52d1da206d2186cd41047635d20f9c1f30619214e6f28d51048a38aa428c28520760a2a020c041105d213e102820105150d0670f8e288117043c2b983410d8e022c735484d81f211d22e1c5c30bd5132e2e784ca909706341484849990a0dd473b4847908e30a40ef81d3195118ce071835d0c65211e6588c2d03ae328a422c1470001210e2628436908334bc6ad483f9d6a3a6c229883d88aa156c84e45838aa2160a069c0d305e9139e2738d4e9077033c11747c59fe23b5c3e2483988020ff44bf47819b8e34c2238c44307b90c0e6988c751922371c2388781060520de53c840912c511fe219847f086d20ce4198d0e906b090c6f748339ade090c6ff48319b7a35bc0e88e7687730ee41b045e58bca07e43e2482383a2338c1218d9c8ea735fc68c82431c15124e3a9901318ea324416d80771cd207446dd43e988020fa2190c4931cfa0eec65e40e78642039a3f9c7f3104627441fa8b7290470fc420489be903732b41228cc28d133a0c1228e0282df1a240b7480983a2393a1dec3bd100b095c11e8e04877b35d41208d40852b0a541de478d8ee2358a25ec4bd07951d4e3c681b487733c2c1ae43af87721d4c63a81d1075e39a2401c34f07260a423ffc18302c91f5e21b87d70865039e2dc80e68ff3182c21b47f58a063d923f9c9d517160fcc5bb40c59a9634e40628d7a889f113c1bd47f1948a244452c47ed9e1606323efcc951a260ed468547dda1e6033e06980cf01c11f664c187d9147615ac56247d98ade42b23bcc77916ca29842b48a628faf120c21247158e2a1a6c43846b18dc21ac22cbd0cb04f515de2cb85768fa70c647d447bf89663f623dcc94f1482102451f46798f7219e22b8c8710ae11ee64d689b307e62d3a3d7c7af07fe0ff44b047b594ba29841fa89568f5b2b5c81a897907e225fa0e5c20b0395) (q (ReplayFast.packedGroup 6 0x48a3a5c74b0c7a18ec6c442eb85d621ca3cac03d131d1e361c183c68a93175c05f85488dff1bfc36d90a48dff29dc36b8a788d4b1e646e046a182e6192c32685768d3716340f7462f8d7a1a82123c24721190e1626283848c37013c059435786ae116206cc18501b10a9615281c48283186c6ae40cd819a05022cec14d1981166661583bb18d913ee35e86c30d490bb608486fe85570aac3178f5283c306142cc81e083b3076c0ec8c86855b1a6c27d4087810e0ab42ce82ec871b01dc1c6466d8cda2764504856b140d179e2e78e4087930b147a58f330d76179c1e483308f171e2c740852b1cfd1e2e29285271d051d9e68982591d05168e2d1823d04ae31ba19dc361201a0cea3b2c605096d1cfe41a8d5c8ae715cc4c145b994aa16e45a0472d839a36fa38ec7710ece1e3238ac795197e0ed4734450b872e142a35ac47f0849198e3318e4087332d145039101167d0cf61cc833c8d330b6422081228b7315bc2b58b3e88c32cfc5bd8461171116d624f8a728b6718644c640d9831203641ae44a5894a12ac53845b19c8637bc1238d0089fb26544b881bd12c513c66ee80751981139671f8e811c02376c2a28e7e86973f341a543bd877a1fb2251ce2b048a37920fec1fd130503de10380f689431b9477443d380da146a1a9c9b108be26ba13bc2770c9e3d9a147c28f06a5089e011822703e90efe3c58b1c844b1aec4494031894600c45088a2d09422882104c2ef0eca0f4a0fec97f08be25ea0ccce491be6391c7228e4f033236ca0f8c72d088103de02280f6838336cc4048d6081ef080c0fe80b901ee03ec093828309ca01bc0368331024613f435c810903e103de101820903fa02e407b85b90b6616dc78485b106621af411280f901d6139c0e0827303663d9c1bb84db0f59070605c81fd041203dc2dc85b70b62089419886bd0b6607043fa84f1077d0896093822521b90efe3fa80b901f203ac27390d2838303dc10481fd017207040938437044b048c03783bf08e9070619886bd0d7203dc2db85b3040607f405c80f901d6139c2da8e8d0d323b5c85d881706ee070411246998e2a0dec86981c70a1e0ddc06945b5817203dc19886bd01d603e42738f090f5916c607b85b70b6602e43728571891e19642bd846a81ef03dc2e58fa30ae114f61a78784841702143c240f7817203dc372820b0b6216d4064420b81ee1b9478482030a7a17dc4b5820b09b61e8a338cd61048637ca112c2250e39174e29490fd0ae9165e11b8e108a63092443144fb8b621a6429844f18ce242f2254d02d0b2d128e25484a2816302c4567405780ae070a184c3091e5107ce33981f289b30c2c3cd41a5834a1362269c4d309e1025e2528096833b091c0ce44d5864e1352273c3510bb9136e205882d1d190d461a88678845713ec43a840909f6221c43a40d3845a034c115411f8d7a0cc207bc045023e03da205c40b0fb2139c26d8cce89cf09341258cd68817139c39f8d5b04b2333208fc0b9041203d408f8f43144e0ebe037815380da00aa07bceff03fa082410180f70b121e8c35a840b008a1e7c0b082bd06fe3e1416b81530ba60eba0a9c3cf019a15742668d550062054c50846b5808a3e8a07bc045040607f4797879f0a7a102c07b86b91dd103de05c838101ee1aec774437f8d6a0dfa07bc28b01ee045c0368f850fb507c60f882308fb707c41588850843308641c047d9849e09241288d068bbf260c256c86921dd033e0678228894712b425145c7869e171c1ee45918bbe16421efc18507120f7a3d7c35d0ef7110c1f0471d9d2600aa076d05701d91abe3d286ae8d4f4154287905a8d271f646ba85271ae11a4621787ac811306141f18088875f0ebc1fe83ff13a919e61ae83e28c37340412d8e428bbf177c4c0840515c1177e203840312fd167e0d1859f0bbb00ac1ae85de8b770d7413083de8b2f02e482482608aff322c1228c6889472d8c2518b8280b30164059457388be2b6a170c68b0d260b822b3d09916bd155620483f31631104e4f9893f081227d2095ca2b06022e32076c12b1d1610041fe89a4819b104c0664029842e00a204fc09f014603b428d450980be3ad474d43e78cf2159c1f342eb853e0a8417582ad01c1121e4f7848721fe282a243c30105f62c4a022ceff00890ee664981cf1b950c3e5a4830114110a660ee81d118c5011610385cb0089057e3a08ed70861033650a82fd1401022e0e18f311eb50116165815f0b0e0c3c2d985b7019a022c103801703fa080c10482c507d20a643fa8fdd0bba3c5c85e832f0b2e07140d483b9206614241df842d00890a66103830f02be161c16283e90b6616dc066808b03fa080c104832f06c20a621b9c405080625821b0c37310910a661b4859105320ea400b912b07d621fc1e6853901d6046428483bf096610a41ef83e10ae615541b082d30afe121c37a88888aff095c6624509878a0e442844299802e3a6c0e281c30a1e015c14c43e9898e0fa21b4c95514aa102452b430f859603343cf88290a7a057c04581fd0406081c1048fdd06d20b140e2857f1d3208ac2ae830f099915fe09590570e3a271c2c487b10be615fa1b4c0cd0f3e20a40af808b040608243cf82c5038a04ac1b489c6808b011444845098b0e16441c38c491c7a296c18089d887d303d42dd43e787d226e41f389ba897f) (ReplayFast.packedGroup 6 0x9341258d1482d318140b4457981721a62199cfe907d50b962968e2881c7038c172833284bf42e47cc825e8a8f094441a4521859620ba27fd0f309fd02de0ff8f0880cf14843fa4009816e14b484480670e76002476645018e4215e21b7ca13128a102477f8a1085bb043c168848b0d7e0dba143c35b05ba0a1a27fcd9303a237aa179c6b9065a0bca257c10d1799015605c810f1dde3c7409180550d0a12ba1ddc2cf0776151a27cc6530a02189c24440a9807e02a21bac73909fe1bc219ac24f066905ae1ba84f904aa449a003c00702d515d600385748b53001c84145a7800e444a2bcc0070e55060600381808ac7001c37b4527800e1bea291c0070ff5148634b868f01c505a6280879c82cf02e4220413182ce1a2c09840a981520464159415b82b605a443542678632099a1e9d08f039a1a92133c3d3056a14842c3806f01ea099a290c2b50af10f4e15a831d0632080415a82ef81ea0e3a13bc2770d2e0bba18fc62901c50596008801b07a504de05c8f430a3503ce0b2813702a5027e079812102163c6418f809f02c9147e01c85fc89e307fc2e544bf8da63e2a208c6670d1e3e821edcfa70abe0d7a122c5a90822091428f42d787b60b5a18ec31d0d461cb2211c423039a076c6e443db87b607340ed8ca88847361c0ea8d3287b732740ea8c9686e703dc106436980aa2cb21b1c2150be2036c1134337849e33b219ac2511a2907d604181f485cf0da41b9895f080e29da150c23f0482345214fc4df220d099613281f90b95099613280cb0542068c19a829f01060cbc2c381b307aa201c17482e701c605e4070854d07b60df219ac1b31d310bbe2ff868f04ed0bae10a85f1044d0b26401877a84cf02e439842478a46067434942358d761b0436382f506c5089e1658286833b0b2c7b7419b802e0a440fa866f044d05d612482350496332a0b5c329097d03963a587a71aa5037600b81fb014a082203bc33500ee1bba05fc34b0e5d0106370841a805b07fc020802d017e08047b140bf8596010405f8e03102e05d421940bf833607fc72081f71bba0b5401681490082344c05f878f00ea00cc06e87131d521d843c481ee805b010468981f71bba07fc72082cb01ca066c0168e0305aa27b40a6878e805b03940cd80411a2600b473f82cb02ea3a0c3c5816a82eb0b2c0ba419b8082344c0ff8e41059608fc3b38e0302eb2f5c00a907a81cb01040fb81ff059603947418ae320022f5c78b801502ea0b243098f191e5505d629082ee81cb07fc16980411a2639040168e7f0596149c12c80e51c0605ae0b581750c6e39e20bac98308460b242e4416b8082344c019878e81cb091c3b087fd0df101060ff802d05963eac57180411cfe39e431b80498b96260a020c2cb1f562b8c0ff8e410482380c1658fab0a0e0b1474c402d83fe0b2c020819d04f203940b5804903ee00b2024ce7d1c823a0c35587670d0227da016c2cb1bba010413c80e502d639046608f6b1912158c0ce882f005a00447c182671b82380c02480bf047e21840ba871301b9039624b81f7059609e472087671d0601046608563033a20bc0168015002214d47b58ddd09e203946ee819b1c821d9c64486a71b8201241758817066e3c647cb42eb85d639c219bc8171dae17b485d855d053e17a421242eb866e03048264267859620bc00a82eb20f6129c133456384f2344a24bc5350596067c3278f67092e0f5413d42eb84ce1a5434685fe833b0b2c020827905d607fc720400d8cfe14ac2eb82d50b1a091c00587630fd21ff43a685a70bea1a6c2b1800d03390bbe78c82ee8b17117c7174549806605342a441e9995a07a42c546f9a04a39e22c5c58b00ee3b2c7d282da8aab0b546f043bf8aaa0efa072ce03029a00cc05f85d705aa3c0c07246a993661dcc4ab445186ca263c22843759a220dd461a417d8cfe14ac2c6817d0fd2002e75487610bae002a2bac3290e523b82151c2a300b5142e302850a82f71d543b5817a8a872bbc1d98b10842716fc109436d8a860db42ba435f85220d7c1a186a88c8b19144c1462d846621ca131c263102d0d4675482d303dd0a9600b82a4803f007c1a842a18d8e0a82250c2d109410b0e02982c2894f0c2c25343578c5a0d5a09ec13d0df116ee1bc87948b3f08cc43b45138b3e417a288c0390b75134e36a84d286a300441a844b98a2614421d2c4b9014e1f4a1cfc7f11475082e1d2820b073d177e28c85de8fcb3bfc07646078c0e15f432b472d8e5a35c2356c3131e110dce1b9836887773c843f285a084bf14a42e783bb0d5a097a41ac2371c0914de2818eea85c313bc51441678a6e0b8204fc0b9013d054e05c8165144e0ebc78c41358172059c0b58f1900fa04d401c8152905702e4091812700de0b6418c8f42901302e40b084e7025d1fde1ed837a8f3302e40bc848087a31d041e846a38d460c722efc2870bbd16763fb8d8e85d71674689418b83160baa188c5cf1c4d0a961f28f2a82bb1b0435d815d05490a8635d82a108750b1e37282c70621072e79087e5039506260c487988fdb26a44d1845f134905460a880028fb70de44c7470580a62cb2161c1c30586452a04dc0750e9a1c143f5901501360bfc0be47d990ba43c467f479f8d76248a13dc6950d1a09ec4254141910205020bbc177016a05623cdcdb91a4a09146ca47998076))) (q (ReplayFast.packedGroup 6 0x36c3fc81ac805702c42e3802b01de0f9409e822303e6066c3088226872f197c09680971fce17c438f87b709ae42c41c1840f016203bc2194395811e0c0404b85f304ea06b21c7c4c501ce0c6c253894f12a60bec71e435189661f1a179c4c5072e1a720dfc6e505a20aa20ddc5c708860d4414841958a1a06520c3c3d5037d05960dd822682b7117c7f28f490b15054e05c8164827715ac6734137826e0dac07a83191e8608040a9413781ea0c641b58f4302a604dc1c7811b026a029c16282cb05e6152c7be8ac702b60e5409d84c91ece21c41bd8edf069a0c640c381610b1220c40f08d7111ca15ac2b3439581ea0c641b5838f026e046c16282cb1efa167c0c34391938627341ce899083c3324412a8d30830f0c643d187ad1572029c0c380e103c20dca067c187019d0e3e07a831906df3d0c302436b86323df41f480ec826f03d4090813701461ffa179c04501ee0c64002424185e60ac20bec24102f90d9e1ca83c686a319cc24d42a38a5a3af20c1c1830545092e12587d8802f005c285423b8a0608ea00fc01d003d0cee2a384a28623108c226427b8a6609ea0bbc18f02ed0aae08682aa861f439c23042a98c0e15c2104c017041108ee287853c83e308cc26d41a3834607c2118c43b0552038a117c23b04a6332a0d7ccfd035e076c0ea8cc8835f33540e68ce0835334547028239048904fe05c83eb072204fc2db83c2827f0e4409f81a90f5e02941e2405d80ba04920d6c963035a29e43738f7514c6100453e41ad89c220dc53e41978bd23c420a8c0f710b50306047878d1f0101fe4c48af308122bd203ec3c307cd01ee183800480f3169425f4073840a40b4883807300f601f40cb868501ee01e482484a9053e06bc714807f1bba3c940608d13006e39043a78e030bda06b40a884af046105467208ddd05a607bc21387511cfa1c6c0a841ad834e3be442781b5045e0d4439940c19a2639c406081ad039a076c6e08f831cfd06be07b8205035e093c68941af99fa095470c4079a20e01ec03e8197053e06bc67e807904aa0c3a03cc4a9053e441c34280f7035e01fc628807b00fa065c67e803700f20d04188885480f30a7c883807b00fa065c0d78cfd006e14b434280f700fe01cc25480390fb60d041b7833b04aa01e40da433b853e06bc187c2051c2106be883807b00fa065c03f8073053e12a40d7836f06760c3c01c87db0a5a01e41b581b5039a00dc66e85530e12048a03cc7e10e661cdc75487870fd616b41b3869b05fe081403c43679baa41046eb40799ba638dc03c8e34867706bc1b7852d220e1a1407b836500f601f40cb807f053e12a405c833b0fc20d9c01b81b510aa1ccc39b8ea90fd6173c6ed8e69040a411c71f43679a22343c0ed863d14c628f42e986570a7e0eea19dd10700f601f40cb830f849e09241028d00835f441c03d807d032e01fc039829f09520cec883868500f601f40cb84a90ede0c3c102863d035e093c1248d00835f076c2968365035e1cd437684ca867700e43ed82050fc214b442283b7075a09247338dd71a1600dc3a781b51bf61cec38d903f1cc602fc213884e861f0eb473242f39e9618ac40342ef8626001210fc43d01dd06661ae802b09860f820c6cff50985042e29a818d0b01009e3308821004d03c607d81b88107020c10640e9872611c200dc0e901961502008cd011bc6093c11c8d3e800b0cc435e8f09002e0014008801b01e22cb400240f19e120cc435e8005002e0044240915507d50046009851e800b3c242e580050216004400280f106621af47848017003601c2085c5cb008603c42c3821e81e30494777810b0675017e021812706b609aa021c03d0086049a008c01101e2066402f803b1dde0cea02fc61d06b6161c7538a5306ce017c18e40f181e20e3a002c2ef0009006e00d848113320faa0ccc199024a042c19886bb00aa0cec00241998b96161c00281990076087e4c783668333172c2c38e231e120d6c257826b00b600f480482e6800b3c242e5821f000a388c2c38e4b05ce076c0ea81df1abe36c44098c7a800b087c19886bb1e12172c2c3805514a60c3c0028199024e3b7433b8efd1ec214642ca86c91b41066610f83310d7606641e7803b05e617fc2fa43cf86b617f4205803d04d50c3e2e5858701f6049c1ad84af04d600f456383ce843f0c3c64783310d7601542e58587061e3c2479a821f14a603ec1ad84af04d6016c01e831c843f388c2e4842b08a210244aa89ab12860aec17f8987043e265a228cb4714ae281c17f82bb0a8510ae52a8a0516860aec17f8aed043e2c3a187c5cb1e6a0c3c19886bb1e123cd42c8805508550bce2e5858706621aec7848f350076263c7e582f3061e1644215c42b088b0c0450289430812281a215ca5b16860af433e8e22861f0c3c4c142f38a32172202ac10f00aa11620ccc2f301ea172c2c382f30076263c03880531e123cd42e4851908a210ac2168445033117262e489a885e70cc435d8f530b96161c79a812706b61a1413582f30c0a00f4243839f079e3cec3fa85de8c0b049c00b838f0072133a2fac74121e6012c09345398a721872228cefd0be9110621e8440888b01c40298587079e114422245ff9dba1d2479945fd895e18743ee45f5a002049a2f4c06d00de0f922e4cb611689155671183711c4d09362aa8e548497) (q (ReplayFast.packedGroup 6 0x1b406782b5023603dc07481b307aa0f7c26e80af01be32dc190906707b2121422a832f058a0c7a06fc0cf026e0a7a067c0ed00da0de41f380b901de037c076816100fe033c08981290b120af417687b0825303b40b0846f00fe03dc35281cd09e2423a089c07f01da033c0b0806f07ce0de423780b906ba19e411d86bd0b8a044c2be846a8227316c41483d281df03b40b0806d00de0f9c1bc846f00fe02e407a84cf0046144413380ce81d303b41f3837900fe0b4403680b90352033c06fd0490a21033e07b8e8680ff03b41bc846f00de058406780ed02c2037c03f83e706f203a40de80b900c615840f187430ed60a6c07781131636043c19c8f7282272d544d7840916a503be16880ed00de058406f807f07ce0de407481bd00da11bc05c83d50b120f7c26e835d1b7a05ec088856681d32a6c54e840912d1037e076806f07ce0de423785e107aa0b14237810d01720ddc7a5845b0a661e9433c40cf87ce0ad405c80cf00fe04347a584af08b6032c33c40cf856e0aec3d1858901830c4c2e540618dc20182013ceff14ee037c53f80cf035a03a4077845f14da03041d5802701f60c0452040c182263bfc53b80cf035a03bc2318a5708be29b47a0810f0c92037c53f80e9095602e416282cb149229040268301149e04a4539865f1e4e058440f8019018104a60a2851d0cea0ec42ae8815069a16ba089c0cf035a037c53f82f9004e0b141658a49148201341838a4e804f3bfc53b80cf035a03bc22f8a6d01be29fc07484ab12c2064c1d580db01f629041ff80272192298452783b114e503be06f8a7f1dfe29dc07484ab019e06b42f587cb0f9a1d5440080ef0226290418085f31e4e0ae417b86b30cbe29245278a73021a05140708307015615740f38211146d044e07782b51dfe29dc06f8a7f01d217ac3e787a909561b544b0888f111608cc07d85c30756293c53683b3060a29241988327020e112435c840f146e02b440683ff173e04a453090d514e503be77f8a7701be29fc07485eb0f9e202c3b680cf035a2584447888b0c8629042e180fb0596293c1d583b3060a29b45248ec705d63f0a074c13713bd033e06f8a7f1dfe29dc0cf80e913be131c1d280a7062a0c641848e951d1e29cc52084bb149e033c24e8a4905fa3f22074c6e5033e037c53f8eff01720b9c09780f706a2052417c83011482182c08982cd0b0a059430382a9003e03bc28a819501d1052677f812f033e0b9c07b835114e6037c53f865f14ee12ac0a486d501821df440f86870be20b4477f82e701ee04bc372819f01be02e430382a90bee25ac28a83930b4206ec0c640c18e4a1e0c0608ec8837f0c1c2e541a981ea20aa0cfceff02c1037e77f819f01f6037a0cfc19f026a277c77f8a77045a05840df831b149e29040d48f3501ee0b1478386ab1492406c33482170b6a37ca0d4c2fb0352293a116ceff098a058209ac0f509920c8c09a419f9dfe29dc4b0840514ad06360f382de81bf183c4218160810703dc036811701de0acc04140d380da059a05ec2ab158d026e05685748007067c001805305863e148a58537158e1434310826d095d00ce0c683c6800707fc0fb820101a60b14721811d1d06067401e85210a0e091c1658d151bbe330c01980030e2e119c04d40039a2a00cc0a6800301be0a8405e822d1c09034e0ff81f7007a0cc435d86b91e66092c41781b90a0e034c70282f1048a38cc6e58e55049a0a3a122c1ff06621aec799824b0d7207dc01e81b90a0e034c00285cb050e0a4c0ab824513050a4e036819f08810a1e0fb8201007a067c23a812301d608040fb803d033e11d40ff800500da02dc19886bd078e06641f3424b807a06dc07881ff03ee0bb419886bb1e661ae41438139082d091673d863d1c5508be0ed81ac842714b461f41f385921e120dfc4c5035303dc25341138c4a182c372811283373f0c3ea858a82ef09140d48251045d055e12584ac827b0ee42de40e7891e1962058cac704620aaa03cc18f012a01e2015c125024601b4220400781ee3ec40978351000e29c4204895c800f3ec407b885b017204f44ee8007098a039c179865b06361b842538a3f035a1bfc32e8a4d05f628d419885bf0b4e0b14523400781ee216c7d8813d13ba04b42c9895f025e02e453d86d30cbe066c01582ff149a0ecc51a8a47065216fc05684d514d60d343d0840f21621ef43e087830eb6001a015cfb114f61b4c0cd83130cbe216c4ee8351094a04b401583831f021ef43e087b70f061d6c393877f1032055c0bb8f1f01b617c411382151db629341d98a35148e0ca4003c00704260a4c293402b90b627741a884a5025a0f1c058808f0142029401580ef02b2025c526871f0be21ddc35b82268337216c7d889dd06a229ec2528a3f0da2066c1e3808f012e09d4304419b8cbe0e0c1c98f810f6e20640df413d9f6204bc07b885b0172102449d849f071e259432f813d078e0e0c1c98f810f821edc3c187270efe20640cd894f060206fe79381bf0359066e4b2865f1276127c36d831303360c0c4a9911f1e3e0d8c7f5419b81720ecc4a68951000e185430f861912b606b4863848b083a145c227413d81ee216c49d849f071e259432f812d1f62164c36d80b9011e02840528395129e0c4c1cb8303076625344a8802b07060f047c087c10f061c9c00381550c32) (ReplayFast.packedGroup 6 0x17c63b818d189d017e697813280a3009c51e8a43129e275c03c8a38809f00f4038804f00be137404481b90a0e07dc800805100961a143ca81ff010e0b1409b8433086e1f5c2418459028e1b04845405f810e017a044c0870596017a043c1ff023a001203bcd5d1a0201dc71f85291c2218f40ed824f03d61ce439a87750dda0afc1b6828d1c6a3a6c6d783710d9501de0228e4080af0574160832f00ae319c04340558c4a015200cc5e3058a43cc02585d0801f01dc0078ac505960012007c08f003201dc0448eff06d644b4503800f02922d1c18085cb004e2d142c382bd0be63854728832f026238b40e0408f803201dc77f8b3f06d6281c0c88089225a003c59c8149168e0c042e58027168a0af486485f31c2a0e6406d86711ca20c3c5998ff6803301dc0448eff06d644b4503800f16220bec0138019042e2bbc25d8b45057a0b1470a401980ee003c0448eff06d644b45038b1105f6269c54a80ad064a08cc59c812d167e064476d8df30efa205c3e8872503023fec76780ff1646036c2e58019168a2d1c0a590e50dc2196c75a86c3068d01de0078f6d0fc9006609182d1058a1762007ceff01da3bfc0c18b47134e0ea42638a0701122ce40968b3f03261b5424c8a95001e0ca405680191f0242c403b80970a020a5c2ed852b0baa030c21f8ec309ea105203bc183140e2d1c17f8b1106022b141d98aef1dfe2cfc0448b390d3e0b2c07d8b4507561344598401983261ef43e0870f0e4e149c05d815902aa03fc031830101b63f84562400f83062d1c4d384c7140e02d40498091011e3bfc59f83f307d6022459c812d032602e454a8329001e17ac03b85270f823e041c18019061e12841e34019821e19241ab8019078d01de07f8eff167e131c5038183168e269c0c983f30122024c05a8a95001e17ac04780b900ee2cc41878107165606fc16884a115de0f1c09184b9058e1a8424a40779dfe2cfc2638a0703062d1c4d3819307e6024404980b5152a003c2f5810301fe023c1f588ef11e202e421c864906ae006403b8aef02021ba43d58469020a2c6c22b818906b21b1c0de80eb01f217720dec1210756426c3ca8027028a07e43c0410580ee10a4213812107562b1c84d8027037a1da2081c10502062cc45778077904a12ba007c32901122ce42638a07025a0ea477f8b3f03062d1c36a849911de23c43e587cd0eaa1edc2b188011f0242c4061840f001e04140818b3115de2c6c78e85591db9003e03b800f16021e5c37a838b0b8208420c1c9a7098a3bfc6a38b3e8113442c4d38b3f0112351a070c32f05960b1421d40878306021c07041e5819608c20bac98512fe12744be4011802205d467e8255047e34f20f1c0b90046007434c41bb9fd203b20d4c52f042506360e68c628317061c2dc41898a12114c75a883c830f15a42b681ac82870a74197814282ff0cac2e5400b8bae407c0058f9482e738ac0218e2682db04747d1413f809609ac3428146826b16c41508e0504b233b2099cd29108104be07b84bc817f02841b34089896604fa021c08903fe172c29990c3011200a40218efd03fe14cc0dc826f024e16ec031861d034e17c42b083e30b0e01b47c18f4b016e16041988f410d9e02fc4de812f026607944428134826704bc09981e50c3204d63a3880f0c8102fe05f812f02660aec4de413382662be41fa8990826710241f8898a817f009c4de82bb160a2bec1f98992811314cc05f80890b0502fe04480be824b26640c483e2817f00a429980bf219e04cc30e83e3024904ce0258533219e02e401d8679024b0ccc2c340bf805214cc0938ec1017e0fac86783e2817f10b42764089811202fc0148fa301f63d9a05fc64b0c9a15ec04480b9005202fc03f818b04ea02e42e5812503f2213205fc0f70c9619342bd8089017205cc2168577078502260148127011201fc325864d0af601bc03680b902e60d0c2bb83c7015702842bc40898052048c084812700da187403780b90cf614cc861807f01ee02847d18723078e3d9c289831306e500a6165864f0a66430c3278f670052193c05c83d504f500a632785870c9e00a41658f66805314cc32781b307aa430c2c0854f0aa200a427780b9031900a632785330b023d042a890c307aa09dc0d480b9008a0ad42f8856109da0b2c7b3813504320f2c1e1806300da047408d806f011e07ec1c18261011210c479580bf0f7e0344207818701563c1c01480070cba04cc204817f0e2205b405d818f144105fe3ae881110de2bf436b864082db1c443c180bb02da11f2099c65d02fe04cc4bf899b139e264410b839082671b6c09987bb0e8a202c0f184fd0b661902099c4d708fa04cc4a040298cba00a44e6817f1326274c4a584d1138900a64428029032602ec386870b10161edc0dd86f30c8906ee27184e908ee19045c2402995c22e045bd82e1160a2c74096818f005106a613c82cb20023e1c3278ff7041e125c62d81b31ece18a435886c4833f186430b8af6831b0f9c1ee86b10415062e2bb817281e703d40794169821e122a0a4c4a70616011479a414586560832098c29d028504a60c5871c82271b7408988fb20e6188c0988654822702e410382ad02d103be0e88c5281cf1b9407340c98dca0322074c0f506dd01fe77f807e81bf096c71540cf9fd2161a03fc3e701da0de403f80b900de)))) (q (q (ReplayFast.packedGroup 6 0xf4098833c805f4004001402d904e000a00fc003104e000c01e8fd50c06000c77e8b3306b600f430e82011faa07dc03680db011a03047538b87066202f402186ad0a76007c0c189bc803f024c1cd90d2800707dc001400d80da068a001c1ff040203dc00f80f3005a00bc028811d0006047416585cb026a260a001c4b7007a14841d4820100fa000c00680850c6e33cc672817d1a31021668d8ce70a8a33d2006c2cb04b2003441c84e50c6e15ac3818e0a80fb00f42908e3f000618dc71d405183c6080407b801f00da00b401780b906ce01440bc83c680a3108426081570f5900be01784330d5e098c08a9022805b01b401e855d02ba08247cb82f50f4a1ae4361866f01c225ac01681b701f605947a08092805b00f43d280e1003e04c47ba80f7096e0804079882f005a08ac3f983010f5900b628c89bc803f08040ff80f300da07dc01e807d023a10dc0288185005a157415282f5003e1332016c07d023a0674282820103fe07dc028808508660b2c03f80f7102e02bc01686631c7e39042e78acc805b01fc00180b7059600343ef85cb15762b3451e898305aa04ea006c78b09ca00b4006867f043e32aa05bce0519da380c0f48dfa810b021424840af80fa0b2c08e8433102e07fc09a4051833a141c282806d023a10cc165811b01ee01fc079803d09ba03440ae80df0fae20ec057879f0c4a000c0668135130602dc02840cd8462033471f40b78c6e15ac1f78acc815f03dc40e8cb7026a068203ec20103fe01b40fb803d01e210847b7850700fa18741ad843301b60eac0f186b5011901f60ff807d0d760cc203ec06d02f2059c0ff81f701e210847b7850300fe02bc0ff837b00fa414408f83e080fb3c741d1842909da01f2057c0af016e0f9a078c2010f4a02e409c843d04da03c401785030a0e063448d882d046a3d7479941398f4a02e4219835b0c3a04e4046847f07561092019c0a10065001e0038026825f04bc77f8b42825f26ac06ac409001d030e0618405080e2e2a061c9d508062742052c4070806273a051c187004d025e2e7800e802f136437082c5068d0006000803f014a005c2778039014606f4093401789de0004052803f0072005410081270596081c26c90f70185000679a8001098a02a400084c9098a07ec04b80170c1e089a00bc0010992131427781fb012e005c06a80430331035600084c509de0804061c2950f45025e81682a520920b2c87b40018002081c7d3862f002e1ac47fb8b930046030a000cf35040e1aac02186010c1a3e9c317801701ea02a407580a102ce1b8425386b11dba052420d81470002157a00bcf35040e04bc26284b7008618043068017014201b404b80b9023a10c406a8fa70dc2022c1a28149069e0562097c137053e3e8a00bc4ef040e005c38283690b0e03b425b84c50c1a1804370815880f301e41c0411381f6089a067cc4d0cfe16f414c813c8123018c00540818ab63e1203cc063010101d62d18c7880b331e40ee8e3e806b021402c400b98e601d404080cf040e38a46a880431c56002c6578e87006a01fc1e380791eb2024410987330e7619fc37587071c2207e46e69037080e0fd42378da306260d242c883791c3901e66a8823310a601e42988cfd1c2200ec08b80eb087a00ac3cc80212129002e6a8820705ca002c7144091806a3d6443287371b9a1fac0fc85ab1c21002e03f80a100720ea402181fb040a38ac6e68e110b1a14c433f800b0122379401b8cfd034a01b400240cf810231cc06782051e11033e03f812f019d020603a80811c4e081c71485cf0aaa003a040c7931c4e03dc71485cf06ca35442068da3063a097412f87e70fc632bc39e87eb03f6373415190a306821c640408cfc80eb31cc0fb8dcd040638a42c6820103fe32bc7438e1100ea05cc08985cf1c4e3dac0218e2b02fa3b2c6f287ef04da1c1c16d8cfc82e714ac2928172822707fc0fb8e111b9a163403a8ebd0fd21fbc754870703de405c16d82d31bca00bc67e4101876a0e3204ac0950b4a26aa02ac2dd00a9031e0ee8dbe81170b14045401f8d7213ca009c4f30d7a007c0808121002602bc0634017802e044c3b281ba82270114089415b8db2056a03ec20700f908ee103875283c700540f142318a6a1c5202ac2d100a902a607a80a8805b0114016401781ee005a116c2072205089634584108447032c1e8421f84b2152210bc80905cd03c601d80f081bb081406e400d84b20032109c52d1eb20dd47bd419b8326066a07ec0fd0806084a071c32d01c5081e07b8045040e0012109c4051295084657388b5117227d42e18abc84170cd450e825319a107ce07d820e83d70cac63c41c386961aba0e0d053044602e20c1c34f0449031e0638182837b0a7c014819883730b040e141598c5e05620ccc38101d9065e1fd83f9130102e605c83ae810702e404140e78172039a064c0b90191063605c8196805702e401541898172087a0c1c0b90331060605c853882f302e4220415d817217a20acc0b907b5055605c81f2829302e41af40d981720362099c0b9055104c605c84e6820b02e433c410381721772080c0b90b35037e05c838881b702e433d40c38172146a05dc0b9090102d605c8178812f02e416c409381720a42048c4730c61023e2f38e3e811338fc0ef8c78810f14d42c0407981be354202fcc390086) (q (ReplayFast.packedGroup 6 0x13402181271d6601e43728223015d022654980d512cd01e67598f310192011c071848c809b0284044804d158e3c4402d404d8192011c06780e3006e3e8c060807900f62a1454c804d151903067d18137019227ac55783010122030461c81ff18b9038e15e82b71515033e06486e50b963c840ff84890639022605080890023000c189833105da001405c80831d260042044c0e30626081c0648c39040207dc4238089024d02de4f4893d0812279a044cc391dfa09b406780b710be02242c681ed1d521fa4765886703be074c6e540e381422b1c891805a8143081c066810d001a0c4c1d983310d760abc158822103e602060018f850a1a07d410680a101721c12006c10d0246043476e82ab08b6003479982410d760c1c198400d819600ec00187490102026400680e305660dca072caab081225c2066c969153a3bfc2048a9a8193032477f8a34819303344a6405d80ba010c001837900fe032407281c301450396023800301ee00ec036811702f20f1c10282b3034a3a32064c04300fe000c07b80c9078e081404190208193032403681888193000c02180a300fe0de422e86ae80bb0df42bd812700ba010c2be816901b6065406440bb81ca3c440938333037609d40fc8f7701f202ea072c5870432141c29a8533008e049c1838807015d026e05181ff0135033e6398c5d019e075c7198e311bd605f46e840cf9b56364c6c6817d1b59030e067912a814b0b8c1208fce806f3bfc01b4065991e011a01bc0e7014a00dc1b2858700ca030c00280c59c7e000c165811d008e1c7400c88810189030e03280e506560242032c0e506ca161c032832b03fe30e40e3831680cb03a402380e5026e029401b83650b0e38fc03280fd21c20bec201840501da030c027899c80cb04dc07e80e506ca029401b813701d2011c2c38e3f01e2019463982c5065e0c040798b051716106c8668aa481e70d940528037026e039407480470b0e38fc20380f1840e27344a486d706020bec4b689d1133613640b185f1132218640bd868281d30d9416582ee81cf0d9417340e5814a0d9417382b5000a0af4070c313008d0046008805081bf076442c40db81d6059c05c8c4a81a7000c1c040d18596011a008c9c9002103362048026818307ac00540b78846000c64640378c6a00da057c85306760c3204dc157013502b61428e8d008d02960528b89080a274a033c5030a1a154c2ab855b01ce019a008c2830022011a051c28902ee011a04dc227008d01c6029803b087a01c204cc053007601c605c807081272aac5568a91009a2a2201ac3d70069023601389070f6902162e5858680a3102c1458046809f19ac32d4049860238fa023ceff008e013c55b832700a2012436c86350f5a16443d1820706a2054456f89f5017e01f456d8573020e021203ec34d00f902164c090d7015a2a0a027c7ad0b221e8c10380bf009d012602487ad0b221e8c4c08051060e0c6c18c8211010a260c37282d1011902163d6859100a218d42b9810f0f920e8c1a68f73083e0f642f7810480c319a425a822c80a32b84023c0511dfe01844c186e50f5a1e8c04280611306011c046c607030204cc28a8154808f0184023408580c2260c4ba8591032e1b8c4bb40619dfe1e8c2c887ad010a014410387a30b221eb41a8897d12fe018424f81510825018610387a3011a11e41c184c500a225ec30b863503fa1eb41a8897d12fe024c2e780610f9e1f2c40587b70c7e11ec2f8838512e501863d1814b00c2104a049c2071d09023602882070f4616443d6835112fa261432f817512f6185c31a81fd12fe1b5c04680930b9a19fc0a884130322191c2698973060e2fca049c20700a218d40fe8e78811b39e436b85cf0b9a18fc2d4881102e21f440e440519dfe081c3d187ad06a23bfc3d685910f460144042c34d20c201f608880b906f9014677f85910f46054477f85910f46102456c8add0f5a081c209818f025a1ee405f804f156a041c04d8a80809f12bc0698edc807b1d0485485648007000c02740378ade028a017c2b3220d00b60488003041600b400180e50cae260c14481ad063a21b41538122805b0244016802f0c7618f4740402f9cee18e473d402d8122195c016822f1ced00b601680910cae08bc688402d812203dc0018365006e0cd432b898305120a2c0d481b50e661cec3c3871b0f6640fc2348439045e39fc737906f08da11fc1028e69020232fa00fc0f7078e01fa001c003003e018c599800a803f000c0178281095e000c02181f7005e00f4599828104fe00b400f820100da03a410486ad1f4602f417683310d7a014403e808513f60aec4ee4085994e085c15d81d515d22c2417f8e3e80fb18f471f821705762ba458482ff13f50146001802f04fe2ccc19886bd05020d6c01e861d040201b475382ed005a02f47d186ad01d2010c00f81a700a217ec07b807d010a040c046845f136d0236046800704560754653408d9c7e331c68b814d0455021631a835312d2255c4c486a9013101f61fb863d08c90146001802f05022ccc1ad803d0c3a08040fb806d01b6023413f83310d7a048c07f8ea705da00b47d186ad041203a4021801f0be203dc028837b067e0f9c0c985fb0796126403e84eb07e61f3c0cf87a91016112c31f8a650ad62da203ec63d1c7e1fcc11582ff077d0146001802f0502) (ReplayFast.packedGroup 6 0x69c00e8205009202b40218055040a01a4033c097008d012616582d1003a081403380a7006e0cbc2c38047003e029400581a7058a02043fa812f038a0122040c41b011101a635682e6803b01a400e800b191d01ce02180ae80b3002c788805880d300740238081034e00ac057842d0795007616582d1013a069c195820d0b0e1f0c0058c2f065e011c2c380a503ce00ac0058137058a007401e823d0083010403480ef18d501a6015814f03ba366a020c0410fea071200ec00f003a16fc194802b001625540d681b1148a3c1436b873b0c321d7c38085230cba1224039806918f208f4634401f8056007a052c02b034e0ef204ec037059e069c195802b008e027401483bc814300ac20c409d80160d8204bc097047a165a04bc02b1bde09246f24081810200ac19b8de4812700ac34440858056206a040c237048633f2039c02b1b2e08f46d740718056002c63c8255047a30ca036c02b1009016676e805a807b002c02c402b810201cc005802b007a0b440d98edd105900f604080730056050c1978047008a01b40d387c3007a00dc0388085058a1d02044c089039e031a044c00b10f5021612b800b1916053c6e1403d892a00f2015c081008e01b404280430055021603981430102011c022806d034e1f0c042807104aa002c66e814f186901c6005807118f102160368081008e002c0d3816a81030b2c039407f801632240e78dc080ef002c13e407380c601cc03680770b9606cc006882c80ef069c005800506fe001a039c06304e201b40d3809c80e3053c6d7402183660174010406d865601b41348307001a3f3a037c00b18e6053c6d1406d8656018e005812680ab002c0d380de80a7032c01d81670f32014c052401f834e0152005c01f001500e67d1807b001a00dc1cf402b834e0502005c00b00cd006e08e801a803f002c003401b840e012c342803b003e02d2005c1a7040e01cc119800b00360474162832b05a2426c01b800f0056006438e8ac70b9e208a015c01b06560b1408e8073034e167a00dc00b009601cc1198207034e006c2b081d103b600ac67e825b0486003401c84ff1b5900e60398233001a002c02580bd20fe3cea015c56100961a1401d8099131e3aec04b83108037002c025868500e608cc00d80b5013200140c283c921d202440e68070803f1a1403f80430b0e1e441d385f71331006e048800b009601cc11981cd0492093c19a8d0100860cb46708dcf0161002e039823300c601b400581db046e093c00d8335008617f467a401b834e00e4039823300da018c00581db039a0924128824f057a006c11b811700de00ac00f831c80e308dc2a380431b3501be19682331b9e11bc0f28e008037081c2e58f351c7e34047b3807f003636e403883c680db01cc0d3811d058a0cac037806d1c7e010c2cf406d80e60b141958ac7023a2204021806c80df01cc2b0832b023a01ba039c047062601cc0238ac705960cc435d8f5304421ae486f810d040e020400887e480e7011c1658039034e038419886bb1e660c7416583310d72172c103807f008602140d983c7015a0704428405580aa095439f405590f2340201cc03900c6002c068803900c6002c08e805500860814037c2c5158e01b60d381e080ab00e4031800b040a069c08e814100aa00e4031800b09be02e408e8205008e446411340558072018c10280850b9600dc007806d059601bc0e885cf00a901be04280c480db081400240398072081415a8004807300e409b8072807301b415a803901550156100804700160114102807718c2015408e806e80ef08140228089023a2eb411d807704aa08f467b4089808a31e412a823d04ae30dc63690871d0501e6094804680df095467140679dfe0b9a026c04d00060c7437280530395013618986e503fe30e427c849500ce0712008c0030626004404184ae806b011c00682bd056e2c1c2048b0a8067131407640079dfe001c0b0401d806a0074019804c80ab19440018d64809b0ff44b7403580663bfc4b640338066100400e403380663bfc5524033803a0ffc4b7401d809a007406480cd026e0b4419580370596011c01990ab006901265b3842d018500d64f280551c7e0bec1808a8d009e04ba00ec033009a0b2c02382d1006e0b141958137040e0334064801d096e008c4f2805500922a62011c0d30b3d00760668fb100660134165804705a20b1419582b5026e03242f8806f006a050c80d8ed721e61f740278023003a02cc03c87c902be12646988089016e0c040c88aaf02b62a82044caa90602279a03cc2cb003101be0668fb100660134168803701a6022201ac0cd1f6200cc02682cb008e0b4401b832b01921c7402a8035137a15ac4b78aa507e62a7a01ac1531f620b2c02382c505a2081c1a880bf07020dec03e806f00f200d436284c501261b7c2b580e4806b036401a8427078501e60ae80dd09ba00d41e34055952e15ac0074033808601341658047058a0cac0198003023a167a019c04d05a206cc02180cd00663e1c7fb816e8067013416882c50596033484d8eff1e62010c023832b026e081c06481191d6600cc25b80db0d2208ac3f9830107d9009608c854d004a02fc0b3404d809a015418983310d7609cc7998011191d01560068047009a010c064807900aa038c048405580aa01742fb8757024a0cca03cc00d008e))) (q (q (ReplayFast.packedGroup 5 0x8cc0064039846600e2019c083008d00be11985fc805708cc2e8402784663aca011c233100d00260048d4a803b00246904019846608a200bc0091acd004e00982d1006d004e09b801d00160474342800301a208cc19582d10046005c00c871d0002004c3bc865b009e089200ec361026e007419580230016009c77e86ab09de00ca013c02309de002c7fb8f8700660184362402381a2002c1958493025e003c222808e803b04dc00e4017846613ec00b8294803b124c005801d00660cac00587e500020f2a00ec02305a20b14249800b065603440978027003a10a4216883f01860b9a00ec009001e08cc00e848706021f1433683871b05008e168849300160cac0688ff71f0e0484084802700660344005832b05a2009c162800f065e08cc783862f0cca01e401186f2804f0024007812f088a38fc6af80238316007e20487ec803b002471f8d61031612ac33640138012423a005c1370702047419583810006034411982b502360b14168801d003e137c0fd8001005e0ea477f8023000e009c1e6837b00fa00ac10a87dd2036057c1eb82d3093234c4020803d0602002c00985cf145e252c4fe819b143d00f63e1803c808300246bc86f51a7500f60048d731ad610d469b402b8012000c3ac4027800634c411583010fe5007e16882c5065e0cac1c0800301a208cc2cf814506aa02e400f85e30fba406c06b82e90c361f243fb863306f5007e0048381000603441958758803b0e041628ac68027004c2b5812a80272e2c1808a28801735c4004c207003a004c01581a700e600740098009040a025a004c0270016069c3e183610012007c00e80130056002c63982370b310026004800714a1009e0098054803f009c200806a803b011c07d80630027007c0fd832b0026007404480290056002c0d3807710fa01fc2fc85450b390076005801d007a027c023403d803e00740238009205a06e200fc32b003a004c02381a7041a015c00f8088803b004c015800b034e0cac034801d007a01b411e8233035600ac00580f506c2172c16280408027002402481190fca002c0b0801301190126024802901420342024c00900160d841c08832803b00ac5b78071005207743b840098012081400e800b00b100760248009040a007400fc0290056044a00ec01f00e900260058009003a01666478066803b0c4c0048075008e00741b280590356002c0d3805f04a201ba03ac007003900261658009003f011c015800b034e0cac00f8069805201b403a81cf0f36154c76e81c4803f0cac023801d2156007a024c01d00160e02004c047003a002c1c083650056002c014857f010a0024049401d8056) (ReplayFast.packedGroup 4 0x1a1401b800f0b0e0024001803b022e03d40b68099007a263c7a5807b0072163c09f84b1081214743f6400b801600042c3400b8006002478880011dba00e402d8c388013000c070800780020012001c0450026426c000c0090002017400180111dfe02440068007057a0adc01a899480070024021800b0006000400480270042005400681f0802b002c00180010012009c0108307004602ba005c00100120084005820f1f2218b404d400b8002002402e80e100a2086c043400380ca0006000811d06560024000800300520344162859e800305fc004800101a20e8400a832f021609e40148ff704390006015801d001600fc0688009065600a404581371dfe0f5407b800101d60094098822b0fe610bc1808016803b002407b802b0656002c04583d5041a009407c80eb003900ae00580d100120f5400480f7005202a4195820d04ca04dc08c81f509b2179477f84cd0062111a00ec13109ed002e068832b001200a414a81b3058a00aa004c0f70012002c2e5804d000d00261c08047012200240068007057a0adc4ca8b0b1dfe1024583400980120e0400180e1006500260238381005a02440248007000600340178ac7035e08e400e81d5001101260238011024d011e07b800a802300440234041846602ea01ec23300a500d61198034801b)) (q (ReplayFast.packedGroup 2 0x240018205037e0b9c006804d0032010c00d80a28017172c002c001001600147be84ef006e003c2c38009040e000c784820500f600e40068ac70d9a0b5c18880951f621bf2002c001000600140008037001e002c2c38009000600441ad861d1f4612bc03d8039158e163c2588ea7003d0046000800b0096) (ReplayFast.packedGroup 1 0x207fc001800680033bfc0058001000a002400185cb05ce0104026400b80163bfc000804b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22817 : (runProg 6 (evenMask 217) (s22817,get4 s22817 0) p22817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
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
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h40 h76 h84 h86 h88 h96 h98 h104 h106 h108
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u86 Z1210 86) 88) 96)
  have u72 := (R u96 (R u88 (R u86 Z1222 86) 88) 96)
  have u120 := (R u96 (R u88 (R u86 Z1223 86) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s22817 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3847,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z5129,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u40 Z2046 40),(R (R Z6539 u34 34) u98 98),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u106 Z2997 106),(R (R Z7594 u34 34) u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4216 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1334,(R Z5427 u87 87),Z1334,Z1334⟩,⟨Z2327,Z6838,Z2327,Z2327⟩,⟨Z3196,(R (R Z7767 u34 34) u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z524 15),(R Z4612 u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1519,Z5643,Z1519,Z1519⟩,⟨(R u49 Z2524 49),(R (R Z7118 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3357⟩,⟨⟨(R u15 Z741 15),(R (R Z4823 u72 72) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5863 u120 120),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z7286 u108 108),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1264,Z5183,Z1264,Z1264⟩,⟨(R u106 Z2115 106),Z6600,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3045 127),(R (R Z7646 u34 34) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z4358 u87 87) u120 120),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1371,(R Z5498 u87 87),Z1371,Z1371⟩,⟨Z2356,Z6919,Z2356,Z2356⟩,Z3223⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4704,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨(R u86 Z1544 86),Z5757,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u113 Z2540 113),Z7175,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4860 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1919,(R (R Z6064 u34 34) u98 98),Z1919,Z1919⟩,⟨Z2750,Z7332,Z2750,Z2750⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4002 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1295,(R (R Z5232 u84 84) u120 120),Z1295,Z1295⟩,⟨Z2197,Z6753,Z2197,Z2197⟩,⟨Z3093,(R (R Z7695 u34 34) u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z415 1),Z4434,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1421 96),Z5545,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u106 Z2387 106),(R (R Z6999 u34 34) u98 98),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z658 79),(R Z4756 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1782,Z5784,Z1782,Z1782⟩,⟨(R u49 Z2595 49),(R (R Z7217 u34 34) u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3506⟩,⟨⟨Z963,(R Z4889 u72 72),Z963,Z963⟩,⟨Z1959,(R (R Z6196 u34 34) u98 98),Z1959,Z1959⟩,⟨(R u63 Z2821 63),(R (R Z7360 u34 34) u98 98),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3741⟩⟩,⟨⟨⟨Z139,Z4135,Z139,Z139⟩,⟨Z1315,(R (R Z5282 u84 84) u120 120),Z1315,Z1315⟩,⟨Z2250,Z6777,Z2250,Z2250⟩,⟨(R u63 Z3128 63),(R (R Z7740 u34 34) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z4502 u120 120),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1478,(R Z5581 u120 120),Z1478,Z1478⟩,⟨Z2454,Z7065,Z2454,Z2454⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z716,(R (R (R Z4781 u72 72) u84 84) u120 120),Z716,Z716⟩,⟨Z1815,Z5812,Z1815,Z1815⟩,⟨Z2647,Z7244,Z2647,Z2647⟩,Z3553⟩,⟨⟨(R Z992 u24 24),(R Z5071 u84 84),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2027 u104 104),(R (R Z6412 u34 34) u98 98),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2946 113),Z7487,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5155,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u40 Z2050 40),(R (R Z6548 u34 34) u98 98),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3006,Z7622,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z238 65),(R Z4240 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1338,(R (R Z5440 u87 87) u120 120),Z1338,Z1338⟩,⟨Z2331,(R (R Z6846 u34 34) u98 98),Z2331,Z2331⟩,Z3201⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4636,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u96 Z1529 96),Z5649,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2528 113),(R (R Z7128 u34 34) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3380⟩,⟨⟨(R u79 Z751 79),(R Z4829 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1892,(R Z5869 u120 120),Z1892,Z1892⟩,⟨(R (R Z2699 u84 84) u120 120),Z7291,(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1282,(R Z5187 u120 120),Z1282,Z1282⟩,⟨(R u106 Z2169 106),Z6715,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3056 127),(R (R Z7650 u34 34) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z295 u72 72),Z4386,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1382,(R Z5505 u87 87),Z1382,Z1382⟩,⟨Z2363,Z6929,Z2363,Z2363⟩,Z3227⟩,⟨⟨Z618,Z4714,Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5764,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),Z7180,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3460⟩,⟨⟨Z878,(R Z4866 u72 72),Z878,Z878⟩,⟨Z1924,Z6104,Z1924,Z1924⟩,⟨(R Z2776 u22 22),Z7340,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4020 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1299,(R (R Z5244 u84 84) u120 120),Z1299,Z1299⟩,⟨Z2212,Z6760,Z2212,Z2212⟩,⟨Z3097,(R Z7723 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z437 65),Z4456,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u76 Z1430 76),Z5551,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u106 Z2393 106),Z7037,(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u127 Z3258 127)⟩,⟨⟨Z671,(R Z4764 u72 72),Z671,Z671⟩,⟨Z1788,Z5788,Z1788,Z1788⟩,⟨(R u49 Z2608 49),Z7223,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3515⟩,⟨⟨(R Z967 u84 84),(R (R Z4895 u72 72) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1975 u98 98),Z6232,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R Z2855 u87 87) u120 120),Z7395,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3756⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4156,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1320,(R (R Z5289 u84 84) u120 120),Z1320,Z1320⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z6808 u34 34) u98 98),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 Z3153 127),(R (R Z7745 u34 34) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z488 76),Z4568,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1491,Z5594,Z1491,Z1491⟩,⟨(R u40 Z2471 40),Z7095,(R u40 Z2471 40),(R u40 Z2471 40)⟩,Z3317⟩,⟨⟨(R Z721 u80 80),(R (R Z4804 u72 72) u87 87),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u40 Z1824 40),(R Z5825 u120 120),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2664,(R (R Z7248 u34 34) u98 98),Z2664,Z2664⟩,Z3563⟩,⟨⟨Z1037,(R (R Z5099 u87 87) u120 120),Z1037,Z1037⟩,⟨(R u40 Z2034 40),(R (R Z6455 u34 34) u98 98),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u113 Z2955 113),Z7572,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1153 u24 24),Z5161,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2104 u42 42),(R (R Z6556 u34 34) u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3011 106),(R (R Z7633 u34 34) u98 98),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z249,(R Z4246 u84 84),Z249,Z249⟩,⟨Z1357,(R (R Z5451 u87 87) u120 120),Z1357,Z1357⟩,⟨Z2343,Z6881,Z2343,Z2343⟩,Z3211⟩,⟨⟨(R u79 Z551 79),Z4678,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1535 86),(R Z5669 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2532 113),(R (R Z7134 u34 34) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3397⟩,⟨⟨(R u15 Z762 15),(R Z4834 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1899,Z5964,Z1899,Z1899⟩,⟨(R u113 Z2727 113),Z7304,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3978 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1287,(R Z5191 u120 120),Z1287,Z1287⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6728,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u127 Z3063 127),Z7685,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4406,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1392 u95 95),Z5509,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u106 Z2375 106),Z6979,(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z632 15),(R Z4724 u120 120),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R Z5776 u120 120),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u113 Z2568 113),Z7185,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3467⟩,⟨⟨(R Z887 u22 22),(R Z4872 u72 72),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1932,(R (R Z6131 u34 34) u98 98),Z1932,Z1932⟩,⟨(R u86 Z2788 86),(R Z7348 u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4040 u72 72) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1303,(R Z5268 u84 84),Z1303,Z1303⟩,⟨Z2235,Z6764,Z2235,Z2235⟩,⟨(R Z3118 u108 108),Z7729,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z447 65),Z4464,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5558,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7043 u34 34) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3265 63)⟩,⟨⟨Z690,(R (R Z4771 u72 72) u84 84),Z690,Z690⟩,⟨Z1798,Z5802,Z1798,Z1798⟩,⟨(R u113 Z2623 113),(R (R Z7228 u34 34) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3524⟩,⟨⟨Z974,(R Z4900 u72 72),Z974,Z974⟩,⟨Z1989,(R (R Z6255 u34 34) u98 98),Z1989,Z1989⟩,⟨(R Z2881 u24 24),Z7431,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4175,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1324,(R Z5303 u84 84),Z1324,Z1324⟩,⟨Z2303,Z6818,Z2303,Z2303⟩,⟨(R u127 Z3164 127),(R (R Z7757 u34 34) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4579 u120 120),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1495 u95 95),Z5615,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2504 u80 80) u104 104),Z7101,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3324⟩,⟨⟨(R u15 Z729 15),(R (R Z4811 u72 72) u87 87),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u40 Z1835 40),Z5833,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2668,(R (R Z7254 u34 34) u98 98),Z2668,Z2668⟩,Z3578⟩,⟨⟨(R u86 Z1057 86),Z5106,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 Z2038 40),Z6492,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2965,(R Z7583 u108 108),Z2965,Z2965⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1238,(R Z5169 u120 120),Z1238,Z1238⟩,⟨Z2109,(R (R Z6564 u34 34) u98 98),Z2109,Z2109⟩,⟨(R u63 Z3025 63),Z7641,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4316 u87 87),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1364,(R Z5472 u87 87),Z1364,Z1364⟩,⟨Z2348,Z6905,Z2348,Z2348⟩,Z3217⟩,⟨⟨(R u76 Z594 76),Z4692,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u96 (R u86 Z1540 86) 96),(R Z5684 u120 120),(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩,⟨(R u113 Z2536 113),(R Z7165 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3417⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4844 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1912,(R Z6012 u108 108),Z1912,Z1912⟩,⟨(R u113 Z2739 113),Z7324,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3994 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1291,(R Z5223 u84 84),Z1291,Z1291⟩,⟨Z2189,Z6748,Z2189,Z2189⟩,⟨Z3086,(R (R Z7691 u34 34) u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u40 Z368 40),(R Z4411 u120 120),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1398,Z5522,Z1398,Z1398⟩,⟨Z2383,(R (R Z6995 u34 34) u98 98),Z2383,Z2383⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z647 79),Z4731,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5780 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2574 113),Z7199,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3493⟩,⟨⟨(R Z914 u84 84),(R Z4879 u72 72),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u40 Z1939 40),Z6184,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u86 Z2799 86),Z7352,(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4048 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,(R Z5275 u84 84),Z1307,Z1307⟩,⟨(R Z2240 u108 108),(R (R Z6769 u34 34) u98 98),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3122 u108 108),(R (R Z7735 u34 34) u98 98),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z455,Z4480,Z455,Z455⟩,⟨Z1456,Z5573,Z1456,Z1456⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7055,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3270 63)⟩,⟨⟨Z695,(R (R Z4776 u72 72) u84 84),Z695,Z695⟩,⟨Z1809,(R Z5808 u120 120),Z1809,Z1809⟩,⟨(R u113 Z2634 113),Z7236,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3539⟩,⟨⟨Z984,(R Z5063 u84 84),Z984,Z984⟩,⟨Z2019,(R (R Z6311 u34 34) u98 98),Z2019,Z2019⟩,⟨(R u49 Z2932 49),(R (R (R Z7448 u34 34) u98 98) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4184,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1328,(R Z5308 u84 84),Z1328,Z1328⟩,⟨Z2318,(R (R Z6829 u34 34) u98 98),Z2318,Z2318⟩,⟨Z3177,(R (R (R Z7761 u34 34) u98 98) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4604,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1500,Z5628,Z1500,Z1500⟩,⟨(R u49 Z2511 49),Z7106,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3328⟩,⟨⟨(R u15 Z734 15),(R Z4818 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1854,Z5853,Z1854,Z1854⟩,⟨Z2673,Z7270,Z2673,Z2673⟩,Z3591⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),Z5117,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u40 Z2042 40),Z6512,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z2990 u42 42),(R (R Z7588 u34 34) u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3848,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z5152,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u40 Z2047 40),(R (R Z6540 u34 34) u98 98),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u106 Z3001 106),(R (R Z7595 u34 34) u98 98),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4218 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1335,(R (R Z5428 u87 87) u120 120),Z1335,Z1335⟩,⟨Z2328,(R (R Z6839 u34 34) u98 98),Z2328,Z2328⟩,⟨Z3197,(R (R Z7768 u34 34) u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z529 15),Z4616,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1521 u22 22) u32 32),Z5645,(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u113 Z2525 113),(R Z7123 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3372⟩,⟨⟨(R u79 Z747 79),(R Z4824 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,Z5865,Z1871,Z1871⟩,⟨(R (R Z2696 u84 84) u120 120),Z7287,(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1267,(R Z5184 u120 120),Z1267,Z1267⟩,⟨(R u106 Z2116 106),Z6624,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3049 127),(R (R (R Z7647 u34 34) u98 98) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4364 u87 87),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1375,(R Z5499 u87 87),Z1375,Z1375⟩,⟨Z2357,Z6920,Z2357,Z2357⟩,Z3224⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4708,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u86 Z1546 86),(R Z5758 u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2541,Z7176,Z2541,Z2541⟩,Z3454⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4862 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1920,Z6072,Z1920,Z1920⟩,⟨Z2753,(R (R Z7333 u34 34) u98 98),Z2753,Z2753⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4012 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1296,(R Z5234 u84 84),Z1296,Z1296⟩,⟨Z2198,(R (R Z6754 u34 34) u98 98),Z2198,Z2198⟩,⟨Z3094,(R (R Z7696 u34 34) u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z421 1),Z4446,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u76 Z1423 76),Z5547,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2390,(R (R Z7000 u34 34) u98 98),Z2390,Z2390⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z659 79),(R Z4758 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1784,Z5785,Z1784,Z1784⟩,⟨(R u49 Z2597 49),Z7218,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3508⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z4890 u72 72),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z1971 u98 98) u104 104),Z6200,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u63 Z2824 63),(R (R Z7361 u34 34) u98 98),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3745⟩⟩,⟨⟨⟨Z141,Z4136,Z141,Z141⟩,⟨Z1316,(R Z5283 u84 84),Z1316,Z1316⟩,⟨Z2259,Z6778,Z2259,Z2259⟩,⟨(R u63 Z3140 63),(R (R Z7742 u34 34) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4512,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1479,Z5582,Z1479,Z1479⟩,⟨(R u40 Z2465 40),Z7066,(R u40 Z2465 40),(R u40 Z2465 40)⟩,(R u127 Z3296 127)⟩,⟨⟨Z717,(R (R Z4782 u72 72) u84 84),Z717,Z717⟩,⟨Z1817,Z5813,Z1817,Z1817⟩,⟨Z2652,Z7245,Z2652,Z2652⟩,Z3557⟩,⟨⟨(R Z995 u24 24),(R Z5072 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2028 u104 104),Z6428,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2947 113),Z7567,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1119 86),Z5156,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u40 Z2051 40),(R (R (R Z6551 u34 34) u98 98) u108 108),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R u106 Z3007 106),(R Z7625 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4241 u84 84) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1340,(R Z5441 u87 87),Z1340,Z1340⟩,⟨Z2338,(R (R Z6847 u34 34) u98 98),Z2338,Z2338⟩,Z3208⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4640 u120 120),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u96 Z1530 96),(R Z5650 u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2529 113),(R (R Z7129 u34 34) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3392⟩,⟨⟨(R u79 Z753 79),(R Z4830 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1894,(R Z5870 u120 120),Z1894,Z1894⟩,⟨(R u49 Z2706 49),Z7294,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1283,Z5188,Z1283,Z1283⟩,⟨(R u106 Z2172 106),Z6718,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3057 127),(R (R Z7651 u34 34) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z300,Z4388,Z300,Z300⟩,⟨(R Z1388 u95 95),(R (R Z5506 u87 87) u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2364,(R (R Z6936 u34 34) u98 98),Z2364,Z2364⟩,Z3228⟩,⟨⟨(R u15 Z621 15),Z4716,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5765 u120 120),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2546 49),Z7182,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3462⟩,⟨⟨Z879,(R Z4867 u72 72),Z879,Z879⟩,⟨(R u40 Z1926 40),Z6120,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R Z2777 u22 22),Z7341,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4028 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1300,(R Z5248 u84 84),Z1300,Z1300⟩,⟨Z2214,Z6761,Z2214,Z2214⟩,⟨Z3099,(R Z7724 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z440 65),(R Z4458 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z5555,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2394,Z7040,Z2394,Z2394⟩,(R u127 Z3260 127)⟩,⟨⟨Z679,(R (R Z4765 u72 72) u120 120),Z679,Z679⟩,⟨Z1789,Z5791,Z1789,Z1789⟩,⟨(R u49 Z2610 49),Z7224,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3517⟩,⟨⟨(R Z969 u87 87),(R Z4896 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z1976 u98 98) u104 104),Z6243,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2860,Z7396,Z2860,Z2860⟩,Z3758⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4168,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1321,(R Z5299 u84 84),Z1321,Z1321⟩,⟨(R (R Z2268 u12 12) u42 42),Z6815,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u127 Z3154 127),(R (R Z7746 u34 34) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4574,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1492,Z5608,Z1492,Z1492⟩,⟨Z2477,Z7096,Z2477,Z2477⟩,Z3318⟩,⟨⟨(R Z723 u80 80),(R (R Z4808 u72 72) u87 87),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u40 Z1825 40),Z5826,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2665,(R (R Z7249 u34 34) u98 98),Z2665,Z2665⟩,Z3572⟩,⟨⟨Z1038,(R Z5100 u87 87),Z1038,Z1038⟩,⟨(R u40 Z2035 40),(R (R Z6456 u34 34) u98 98),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u113 Z2956 113),Z7575,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1154 u24 24),(R Z5162 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2105 u42 42),(R (R Z6559 u34 34) u98 98),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3013,(R Z7638 u108 108),Z3013,Z3013⟩⟩,⟨⟨Z258,(R Z4248 u84 84),Z258,Z258⟩,⟨Z1361,(R Z5469 u87 87),Z1361,Z1361⟩,⟨Z2344,Z6882,Z2344,Z2344⟩,Z3214⟩,⟨⟨(R u79 Z556 79),Z4680,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5671,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R u113 Z2533 113),(R (R Z7135 u34 34) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3412⟩,⟨⟨(R u15 Z767 15),(R (R Z4835 u72 72) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1900,Z5968,Z1900,Z1900⟩,⟨(R u113 Z2731 113),Z7320,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3980 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1288,Z5192,Z1288,Z1288⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6735,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3068,Z7686,Z3068,Z3068⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4408,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1393 u95 95),Z5515,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u106 Z2379 106),(R (R Z6982 u34 34) u98 98),(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z634 15),(R Z4726 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5777,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2569 113),Z7186,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3488⟩,⟨⟨Z888,(R (R Z4873 u72 72) u120 120),Z888,Z888⟩,⟨Z1933,(R (R Z6132 u34 34) u98 98),Z1933,Z1933⟩,⟨(R u86 Z2789 86),Z7349,(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4042 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1304,(R Z5271 u84 84),Z1304,Z1304⟩,⟨(R Z2236 u108 108),Z6766,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3119,Z7730,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z449 65),Z4466,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,Z5560,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7048 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3266 63)⟩,⟨⟨Z691,(R (R Z4772 u72 72) u84 84),Z691,Z691⟩,⟨Z1799,Z5803,Z1799,Z1799⟩,⟨(R u113 Z2624 113),(R Z7233 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3525⟩,⟨⟨Z978,(R (R Z4901 u72 72) u120 120),Z978,Z978⟩,⟨Z1990,(R (R Z6256 u34 34) u98 98),Z1990,Z1990⟩,⟨Z2912,(R (R Z7434 u34 34) u98 98),Z2912,Z2912⟩,Z3763⟩⟩,⟨⟨⟨Z194,Z4176,Z194,Z194⟩,⟨Z1325,(R (R Z5304 u84 84) u120 120),Z1325,Z1325⟩,⟨Z2304,(R (R Z6819 u34 34) u98 98),Z2304,Z2304⟩,⟨(R u127 Z3165 127),(R (R Z7758 u34 34) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4580 u120 120),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R Z1496 u95 95),Z5621,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),(R Z7102 u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,Z3325⟩,⟨⟨(R u15 Z730 15),(R Z4814 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 Z1836 40),Z5834,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2670,(R (R Z7255 u34 34) u98 98),Z2670,Z2670⟩,Z3579⟩,⟨⟨(R u86 Z1058 86),Z5111,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u40 Z2039 40),(R (R Z6493 u34 34) u98 98),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2978,Z7584,Z2978,Z2978⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1259,Z5170,Z1259,Z1259⟩,⟨(R u106 Z2110 106),(R (R Z6567 u34 34) u98 98),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3031 63),Z7642,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4336 u87 87),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1366,(R Z5477 u87 87),Z1366,Z1366⟩,⟨Z2350,(R (R Z6907 u34 34) u98 98),Z2350,Z2350⟩,Z3220⟩,⟨⟨(R u76 Z599 76),Z4694,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5694,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u113 Z2537 113),Z7170,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3418⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4845 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1913,Z6036,Z1913,Z1913⟩,⟨(R u113 Z2743 113),Z7329,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3996 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1292,(R Z5225 u84 84),Z1292,Z1292⟩,⟨Z2191,Z6749,Z2191,Z2191⟩,⟨Z3087,(R (R (R Z7692 u34 34) u98 98) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R Z374 u24 24),(R Z4412 u120 120),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1403,Z5523,Z1403,Z1403⟩,⟨Z2384,(R (R (R Z6996 u34 34) u98 98) u108 108),Z2384,Z2384⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z4751 u72 72) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5781,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2576 113),Z7200,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3495⟩,⟨⟨Z917,(R (R Z4880 u72 72) u120 120),Z917,Z917⟩,⟨(R u40 Z1940 40),Z6188,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2800 u120 120),(R (R Z7354 u34 34) u98 98),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4122 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1308,(R Z5276 u84 84),Z1308,Z1308⟩,⟨Z2241,(R Z6774 u108 108),Z2241,Z2241⟩,⟨(R Z3123 u108 108),(R (R (R Z7736 u34 34) u98 98) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z459,Z4492,Z459,Z459⟩,⟨Z1469,(R Z5574 u120 120),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7056,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3272 63)⟩,⟨⟨Z706,(R (R Z4778 u72 72) u84 84),Z706,Z706⟩,⟨Z1812,Z5809,Z1812,Z1812⟩,⟨(R u113 Z2635 113),Z7237,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3540⟩,⟨⟨Z985,(R Z5068 u84 84),Z985,Z985⟩,⟨Z2022,(R (R Z6312 u34 34) u98 98),Z2022,Z2022⟩,⟨Z2935,(R (R Z7450 u34 34) u98 98),Z2935,Z2935⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4188,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1329,(R Z5309 u84 84),Z1329,Z1329⟩,⟨Z2319,(R Z6834 u108 108),Z2319,Z2319⟩,⟨Z3184,(R (R (R Z7762 u34 34) u98 98) u108 108),Z3184,Z3184⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4606,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨Z1506,(R Z5629 u120 120),Z1506,Z1506⟩,⟨(R u49 Z2514 49),Z7107,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3345⟩,⟨⟨(R u15 Z735 15),(R Z4820 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5857 u120 120),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2681,Z7280,Z2681,Z2681⟩,Z3593⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z5123,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 Z2043 40),Z6532,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z2991 u42 42),(R (R Z7589 u34 34) u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3849,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z5153,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u40 Z2048 40),(R (R Z6545 u34 34) u98 98),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u106 Z3003 106),(R (R Z7596 u34 34) u98 98),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4234 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1336,(R Z5433 u87 87),Z1336,Z1336⟩,⟨Z2329,(R (R (R Z6843 u34 34) u98 98) u108 108),Z2329,Z2329⟩,⟨Z3199,(R Z7844 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z530 15),Z4620,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u96 Z1527 96),(R Z5647 u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2526 113),Z7125,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3375⟩,⟨⟨(R u79 Z748 79),(R Z4825 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1885,(R Z5866 u120 120),Z1885,Z1885⟩,⟨(R Z2697 u84 84),Z7289,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1273,Z5185,Z1273,Z1273⟩,⟨Z2135,Z6700,Z2135,Z2135⟩,⟨(R u127 Z3050 127),(R (R Z7648 u34 34) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u86 Z292 86),Z4370,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1376,(R (R Z5503 u87 87) u120 120),Z1376,Z1376⟩,⟨Z2358,(R (R Z6922 u34 34) u98 98),Z2358,Z2358⟩,Z3225⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R Z4710 u120 120),(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5759,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z7177,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4864 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1922,Z6096,Z1922,Z1922⟩,⟨Z2767,(R Z7338 u108 108),Z2767,Z2767⟩,Z3704⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4014 u72 72),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1297,(R Z5237 u84 84),Z1297,Z1297⟩,⟨Z2199,Z6756,Z2199,Z2199⟩,⟨Z3095,Z7701,Z3095,Z3095⟩⟩,⟨⟨(R u1 Z426 1),Z4448,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5548 u120 120),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u106 Z2391 106),(R Z7011 u108 108),(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z660 79),(R Z4759 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1786,(R Z5786 u120 120),Z1786,Z1786⟩,⟨(R u49 Z2598 49),Z7221,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3510⟩,⟨⟨(R (R Z965 u84 84) u87 87),(R (R Z4891 u72 72) u120 120),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨(R (R Z1972 u98 98) u104 104),Z6212,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u127 Z2846 127),(R Z7389 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3746⟩⟩,⟨⟨⟨Z160,Z4138,Z160,Z160⟩,⟨Z1317,(R Z5286 u84 84),Z1317,Z1317⟩,⟨(R Z2263 u42 42),(R (R Z6783 u34 34) u98 98),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3151 127),(R (R (R Z7743 u34 34) u98 98) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4554,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1480,(R Z5584 u120 120),Z1480,Z1480⟩,⟨Z2466,(R Z7077 u108 108),Z2466,Z2466⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R Z718 u80 80),(R (R Z4783 u72 72) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1818,(R Z5814 u120 120),Z1818,Z1818⟩,⟨Z2654,Z7246,Z2654,Z2654⟩,Z3559⟩,⟨⟨(R Z996 u24 24),(R Z5092 u87 87),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u40 Z2032 40),Z6448,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u113 Z2952 113),(R (R Z7568 u34 34) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1127 86),Z5157,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u40 Z2052 40),(R (R (R Z6552 u34 34) u98 98) u108 108),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u106 Z3008 106),Z7629,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z244,(R (R Z4242 u84 84) u120 120),Z244,Z244⟩,⟨Z1341,(R Z5444 u87 87),Z1341,Z1341⟩,⟨Z2339,(R Z6875 u108 108),Z2339,Z2339⟩,Z3209⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4644,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u86 Z1531 86),Z5663,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2530 113),(R (R Z7131 u34 34) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3394⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4832 u72 72),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1896,Z5871,Z1896,Z1896⟩,⟨(R u49 Z2707 49),Z7295,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3651⟩⟩,⟨⟨⟨Z35,Z3885,Z35,Z35⟩,⟨Z1285,Z5189,Z1285,Z1285⟩,⟨(R u106 Z2181 106),Z6719,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3061 127),(R Z7679 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4400,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1389 u95 95),(R (R Z5507 u87 87) u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2368,(R (R Z6961 u34 34) u98 98),Z2368,Z2368⟩,Z3229⟩,⟨⟨(R u15 Z622 15),Z4718,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5766,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2548 49),(R Z7183 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3464⟩,⟨⟨(R Z885 u22 22),(R Z4868 u72 72),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u40 Z1927 40),Z6124,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R Z2778 u22 22),Z7342,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3726⟩⟩,⟨⟨⟨Z113,(R Z4032 u72 72),Z113,Z113⟩,⟨Z1301,(R Z5254 u84 84),Z1301,Z1301⟩,⟨Z2229,Z6762,Z2229,Z2229⟩,⟨Z3108,(R Z7726 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z441 65),(R Z4460 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1433 96),(R Z5556 u120 120),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2398,Z7041,Z2398,Z2398⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z688,(R (R (R Z4769 u72 72) u84 84) u87 87),Z688,Z688⟩,⟨Z1796,Z5792,Z1796,Z1796⟩,⟨(R u113 Z2621 113),Z7226,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3521⟩,⟨⟨Z972,(R (R Z4898 u72 72) u120 120),Z972,Z972⟩,⟨Z1977,Z6248,Z1977,Z1977⟩,⟨(R u40 Z2862 40),(R (R Z7424 u34 34) u98 98),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3759⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4172,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1322,(R (R Z5300 u84 84) u120 120),Z1322,Z1322⟩,⟨Z2295,Z6816,Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R (R (R Z7754 u34 34) u98 98) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4576,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1493,Z5613,Z1493,Z1493⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R Z7097 u34 34) u98 98),(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,Z3320⟩,⟨⟨(R u15 Z726 15),(R (R Z4809 u72 72) u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1826,Z5828,Z1826,Z1826⟩,⟨Z2666,(R (R Z7251 u34 34) u98 98),Z2666,Z2666⟩,Z3575⟩,⟨⟨(R Z1046 u22 22),Z5103,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 Z2036 40),Z6472,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u113 Z2958 113),Z7577,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1235,Z5164,Z1235,Z1235⟩,⟨(R Z2107 u42 42),(R (R Z6560 u34 34) u98 98),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3018,Z7639,Z3018,Z3018⟩⟩,⟨⟨Z262,(R Z4250 u84 84),Z262,Z262⟩,⟨Z1362,(R (R Z5470 u87 87) u120 120),Z1362,Z1362⟩,⟨Z2345,(R (R Z6891 u34 34) u98 98),Z2345,Z2345⟩,Z3215⟩,⟨⟨(R u79 Z557 79),(R Z4684 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1538 96),Z5679,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u113 Z2534 113),(R (R Z7136 u34 34) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3413⟩,⟨⟨Z811,(R Z4836 u72 72),Z811,Z811⟩,⟨Z1901,(R (R Z5991 u34 34) u98 98),Z1901,Z1901⟩,⟨(R u113 Z2732 113),Z7321,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3982 u72 72) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1289,(R (R Z5218 u84 84) u87 87),Z1289,Z1289⟩,⟨(R u106 (R Z2187 u98 98) 106),(R (R Z6738 u34 34) u98 98),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3071,(R (R Z7688 u34 34) u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u40 Z357 40),(R Z4409 u120 120),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1394,Z5517,Z1394,Z1394⟩,⟨(R u106 Z2380 106),(R (R Z6992 u34 34) u98 98),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u63 Z3240 63)⟩,⟨⟨(R u79 Z645 79),(R Z4728 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5778,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2571 113),Z7187,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3489⟩,⟨⟨(R Z889 u22 22),(R Z4874 u72 72),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1934,Z6168,Z1934,Z1934⟩,⟨(R u86 Z2797 86),Z7350,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4044 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1305,(R Z5273 u84 84),Z1305,Z1305⟩,⟨(R Z2237 u108 108),Z6767,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3120 u108 108),Z7731,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4468,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,Z5562,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7050,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3267 63)⟩,⟨⟨Z693,(R (R Z4774 u72 72) u84 84),Z693,Z693⟩,⟨Z1800,(R Z5804 u120 120),Z1800,Z1800⟩,⟨(R u113 Z2632 113),Z7234,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3536⟩,⟨⟨Z979,(R (R Z4902 u72 72) u120 120),Z979,Z979⟩,⟨Z2015,Z6260,Z2015,Z2015⟩,⟨(R u49 Z2920 49),(R (R Z7444 u34 34) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4178 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1326,(R Z5306 u84 84),Z1326,Z1326⟩,⟨Z2312,Z6826,Z2312,Z2312⟩,⟨(R u127 Z3166 127),(R (R (R Z7759 u34 34) u98 98) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4584,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R Z1497 u95 95),(R Z5622 u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2509 49),Z7104,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3326⟩,⟨⟨(R u15 Z731 15),(R Z4816 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1837 40),(R Z5835 u120 120),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2671,(R (R Z7256 u34 34) u98 98),Z2671,Z2671⟩,Z3585⟩,⟨⟨(R Z1075 u87 87),(R Z5112 u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u40 Z2040 40),(R (R Z6495 u34 34) u98 98),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2987,Z7585,Z2987,Z2987⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1260,Z5179,Z1260,Z1260⟩,⟨(R u106 Z2112 106),(R (R Z6568 u34 34) u98 98),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3036 63),(R (R Z7643 u34 34) u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4354 u87 87),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1369,(R (R Z5478 u87 87) u120 120),Z1369,Z1369⟩,⟨Z2351,Z6914,Z2351,Z2351⟩,Z3221⟩,⟨⟨(R u76 Z605 76),Z4696,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u96 Z1542 96),(R Z5702 u120 120),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2538 113),Z7171,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3420⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4846 u72 72) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1917,Z6052,Z1917,Z1917⟩,⟨(R u113 Z2744 113),Z7330,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3998 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1293,(R Z5226 u84 84),Z1293,Z1293⟩,⟨Z2192,Z6751,Z2192,Z2192⟩,⟨Z3091,(R (R Z7693 u34 34) u98 98),Z3091,Z3091⟩⟩,⟨⟨Z406,Z4420,Z406,Z406⟩,⟨Z1409,(R Z5529 u120 120),Z1409,Z1409⟩,⟨(R u106 Z2385 106),(R (R Z6997 u34 34) u98 98),(R u106 Z2385 106),(R u106 Z2385 106)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z4753 u72 72) u87 87),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5782,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2593 u98 98),Z7215,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3496⟩,⟨⟨Z922,(R Z4881 u72 72),Z922,Z922⟩,⟨Z1944,Z6192,Z1944,Z1944⟩,⟨Z2806,(R (R (R Z7357 u34 34) u98 98) u108 108),Z2806,Z2806⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4124 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1310,(R Z5277 u84 84),Z1310,Z1310⟩,⟨Z2247,Z6775,Z2247,Z2247⟩,⟨Z3124,(R (R Z7738 u34 34) u98 98),Z3124,Z3124⟩⟩,⟨⟨(R Z480 u12 12),Z4498,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1470,Z5577,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7058 u34 34) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨Z714,(R (R Z4779 u72 72) u84 84),Z714,Z714⟩,⟨Z1813,Z5810,Z1813,Z1813⟩,⟨(R u113 Z2636 113),(R (R Z7238 u34 34) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3542⟩,⟨⟨Z986,(R Z5069 u84 84),Z986,Z986⟩,⟨(R Z2024 u104 104),Z6408,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2940 113),(R (R Z7451 u34 34) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4198 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1330,(R (R Z5310 u84 84) u120 120),Z1330,Z1330⟩,⟨Z2321,Z6836,Z2321,Z2321⟩,⟨Z3194,(R (R Z7764 u34 34) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u106 Z505 106),Z4608,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1507,Z5639,Z1507,Z1507⟩,⟨(R u49 Z2515 49),(R (R Z7108 u34 34) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3351⟩,⟨⟨(R u15 Z737 15),(R Z4821 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5859,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2687,(R Z7284 u108 108),Z2687,Z2687⟩,Z3595⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z5124 u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u40 Z2044 40),(R (R Z6535 u34 34) u98 98),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u106 Z2994 106),(R (R Z7591 u34 34) u98 98),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5154 u120 120),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u40 Z2049 40),(R (R Z6547 u34 34) u98 98),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u106 Z3005 106),Z7604,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4238 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1337,(R Z5439 u87 87),Z1337,Z1337⟩,⟨Z2330,(R (R Z6845 u34 34) u98 98),Z2330,Z2330⟩,⟨Z3200,Z7852,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z531 15),Z4634,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5648,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u113 Z2527 113),Z7127,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3378⟩,⟨⟨(R u79 Z750 79),(R Z4828 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1886,(R Z5867 u120 120),Z1886,Z1886⟩,⟨(R (R Z2698 u84 84) u120 120),Z7290,(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1280,Z5186,Z1280,Z1280⟩,⟨(R u106 Z2168 106),Z6712,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3051 127),(R (R Z7649 u34 34) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u86 Z293 86),Z4376,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1381,(R Z5504 u87 87),Z1381,Z1381⟩,⟨Z2362,(R Z6927 u108 108),Z2362,Z2362⟩,Z3226⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R Z4712 u120 120),(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5760,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z7178 u34 34) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3458⟩,⟨⟨Z864,(R (R Z4865 u72 72) u120 120),Z864,Z864⟩,⟨Z1923,Z6100,Z1923,Z1923⟩,⟨(R Z2775 u22 22),Z7339,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3706⟩⟩,⟨⟨⟨Z88,(R Z4016 u72 72),Z88,Z88⟩,⟨Z1298,(R Z5243 u84 84),Z1298,Z1298⟩,⟨Z2204,(R Z6759 u108 108),Z2204,Z2204⟩,⟨Z3096,Z7719,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z434 65),Z4454,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1427 96),Z5550,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u106 Z2392 106),(R Z7028 u108 108),(R u106 Z2392 106),(R u106 Z2392 106)⟩,(R u127 Z3257 127)⟩,⟨⟨Z669,(R Z4760 u72 72),Z669,Z669⟩,⟨Z1787,(R Z5787 u120 120),Z1787,Z1787⟩,⟨(R u49 Z2606 49),(R Z7222 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3512⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z4894 u72 72),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z1973 u98 98) u104 104),Z6220,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u127 Z2849 127),Z7392,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3747⟩⟩,⟨⟨⟨Z164,Z4140,Z164,Z164⟩,⟨Z1318,(R Z5288 u84 84),Z1318,Z1318⟩,⟨(R (R Z2264 u12 12) u42 42),Z6790,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 Z3152 127),(R (R Z7744 u34 34) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4556,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1490,(R Z5585 u120 120),Z1490,Z1490⟩,⟨Z2467,Z7079,Z2467,Z2467⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R Z720 u80 80),(R (R Z4803 u72 72) u87 87),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u40 Z1823 40),Z5824,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2656,Z7247,Z2656,Z2656⟩,Z3561⟩,⟨⟨Z1023,(R Z5098 u87 87),Z1023,Z1023⟩,⟨(R u40 Z2033 40),Z6452,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u113 Z2953 113),Z7569,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1151 u24 24),Z5160,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2083,(R (R Z6555 u34 34) u98 98),Z2083,Z2083⟩,⟨(R u106 Z3010 106),Z7631,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z247,(R (R Z4243 u84 84) u120 120),Z247,Z247⟩,⟨Z1343,(R Z5450 u87 87),Z1343,Z1343⟩,⟨Z2342,Z6878,Z2342,Z2342⟩,Z3210⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4676,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u86 Z1534 86),Z5668,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2531 113),(R (R (R Z7132 u34 34) u98 98) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3395⟩,⟨⟨(R u15 Z760 15),(R Z4833 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1897,(R (R Z5914 u34 34) u98 98),Z1897,Z1897⟩,⟨(R u49 Z2719 49),(R (R Z7297 u34 34) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1286,(R Z5190 u120 120),Z1286,Z1286⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R Z6721 u34 34) u98 98),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 Z3062 127),Z7682,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4404,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1390 u95 95),(R Z5508 u87 87),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2369 u42 42),(R (R Z6972 u34 34) u98 98),(R Z2369 u42 42),(R Z2369 u42 42)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z630 15),Z4720,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5775,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2550 49),Z7184,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3465⟩,⟨⟨(R Z886 u22 22),(R Z4870 u72 72),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u40 Z1928 40),Z6128,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2779 u22 22),(R (R Z7343 u34 34) u98 98),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4036 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1302,(R (R Z5255 u84 84) u120 120),Z1302,Z1302⟩,⟨Z2230,Z6763,Z2230,Z2230⟩,⟨Z3112,Z7727,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z446 65),Z4462,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1436 76),Z5557,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2401,Z7042,Z2401,Z2401⟩,Z3264⟩,⟨⟨Z689,(R (R Z4770 u72 72) u84 84),Z689,Z689⟩,⟨Z1797,(R Z5793 u120 120),Z1797,Z1797⟩,⟨(R u113 Z2622 113),Z7227,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3522⟩,⟨⟨Z973,(R Z4899 u72 72),Z973,Z973⟩,⟨(R u40 Z1978 40),Z6252,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u40 Z2871 40),Z7426,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3760⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4174,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1323,(R Z5301 u84 84),Z1323,Z1323⟩,⟨Z2300,Z6817,Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R (R Z7756 u34 34) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4577 u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1494 u95 95),(R Z5614 u120 120),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R Z2503 u80 80) u108 108),Z7098,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3321⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1828,(R Z5832 u120 120),Z1828,Z1828⟩,⟨Z2667,(R (R (R Z7252 u34 34) u98 98) u108 108),Z2667,Z2667⟩,Z3577⟩,⟨⟨(R Z1048 u22 22),Z5105,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 Z2037 40),Z6480,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2961,(R (R Z7578 u34 34) u98 98),Z2961,Z2961⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1236,Z5168,Z1236,Z1236⟩,⟨(R Z2108 u42 42),(R (R Z6563 u34 34) u98 98),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3024 63),Z7640,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4252 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1363,(R Z5471 u87 87),Z1363,Z1363⟩,⟨Z2347,Z6901,Z2347,Z2347⟩,Z3216⟩,⟨⟨(R u76 Z593 76),Z4688,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u96 Z1539 96),Z5683,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u113 Z2535 113),(R Z7164 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3415⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4839 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1911,(R (R Z5992 u34 34) u98 98),Z1911,Z1911⟩,⟨(R u113 Z2738 113),(R (R Z7322 u34 34) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3990 u72 72) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1290,(R (R (R Z5219 u84 84) u87 87) u120 120),Z1290,Z1290⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6746,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3085,(R (R Z7689 u34 34) u98 98),Z3085,Z3085⟩⟩,⟨⟨(R u40 Z366 40),(R Z4410 u120 120),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1396,(R Z5518 u120 120),Z1396,Z1396⟩,⟨(R u106 Z2381 106),(R (R Z6993 u34 34) u98 98),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z646 79),Z4730,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5779,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),(R (R Z7192 u34 34) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3491⟩,⟨⟨(R u86 Z908 86),(R Z4877 u72 72),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u40 Z1938 40),Z6171,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u86 Z2798 86),Z7351,(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4046 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1306,(R (R Z5274 u84 84) u120 120),Z1306,Z1306⟩,⟨(R Z2238 u108 108),Z6768,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3121 u108 108),(R (R Z7733 u34 34) u98 98),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4478,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1455,(R Z5563 u120 120),Z1455,Z1455⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7052,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨Z694,(R (R Z4775 u72 72) u84 84),Z694,Z694⟩,⟨Z1808,Z5807,Z1808,Z1808⟩,⟨(R u113 Z2633 113),Z7235,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3538⟩,⟨⟨Z980,(R Z5059 u84 84),Z980,Z980⟩,⟨Z2016,Z6292,Z2016,Z2016⟩,⟨(R u49 Z2921 49),(R (R Z7445 u34 34) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4180 u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1327,(R (R Z5307 u84 84) u120 120),Z1327,Z1327⟩,⟨Z2316,Z6828,Z2316,Z2316⟩,⟨Z3175,(R (R (R Z7760 u34 34) u98 98) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z499 76),Z4600,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1499 u95 95),Z5626,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2510 49),Z7105,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3327⟩,⟨⟨(R u15 Z732 15),(R Z4817 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1838,(R Z5836 u120 120),Z1838,Z1838⟩,⟨Z2672,Z7269,Z2672,Z2672⟩,Z3589⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),Z5114,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u40 Z2041 40),(R (R Z6496 u34 34) u98 98),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R Z2989 u42 42),Z7587,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1262,(R Z5180 u120 120),Z1262,Z1262⟩,⟨(R u106 Z2113 106),(R Z6583 u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3037 63),(R (R Z7644 u34 34) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4356 u87 87),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1370,(R (R Z5485 u87 87) u120 120),Z1370,Z1370⟩,⟨Z2352,Z6916,Z2352,Z2352⟩,Z3222⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4700 u120 120),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u86 Z1543 86),Z5755,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u113 Z2539 113),Z7173,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4859 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1918,(R (R Z6063 u34 34) u98 98),Z1918,Z1918⟩,⟨(R u113 Z2745 113),Z7331,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4000 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1294,(R Z5231 u84 84),Z1294,Z1294⟩,⟨Z2193,Z6752,Z2193,Z2193⟩,⟨Z3092,(R (R Z7694 u34 34) u98 98),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z414 1),Z4422,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1418 u12 12),Z5543,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u106 Z2386 106),(R (R Z6998 u34 34) u98 98),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z657 79),(R Z4754 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R Z5783 u120 120),Z1765,Z1765⟩,⟨Z2594,Z7216,Z2594,Z2594⟩,Z3498⟩,⟨⟨Z941,(R Z4882 u72 72),Z941,Z941⟩,⟨Z1958,(R (R Z6195 u34 34) u98 98),Z1958,Z1958⟩,⟨(R u63 Z2815 63),(R (R Z7359 u34 34) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4132 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1311,(R Z5281 u84 84),Z1311,Z1311⟩,⟨Z2248,Z6776,Z2248,Z2248⟩,⟨(R u63 Z3127 63),(R (R Z7739 u34 34) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4500,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1471,(R Z5578 u120 120),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7063 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3293 127)⟩,⟨⟨Z715,(R (R Z4780 u72 72) u84 84),Z715,Z715⟩,⟨Z1814,(R Z5811 u120 120),Z1814,Z1814⟩,⟨Z2645,(R Z7243 u108 108),Z2645,Z2645⟩,Z3543⟩,⟨⟨Z990,(R (R Z5070 u84 84) u120 120),Z990,Z990⟩,⟨(R Z2025 u104 104),(R (R Z6411 u34 34) u98 98),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2943 113),(R (R Z7452 u34 34) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4206 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1332,(R (R Z5311 u84 84) u120 120),Z1332,Z1332⟩,⟨Z2326,Z6837,Z2326,Z2326⟩,⟨Z3195,(R (R Z7766 u34 34) u98 98),Z3195,Z3195⟩⟩,⟨⟨Z512,(R Z4610 u120 120),Z512,Z512⟩,⟨Z1510,(R Z5640 u120 120),Z1510,Z1510⟩,⟨(R u49 Z2518 49),Z7117,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3352⟩,⟨⟨(R u15 Z739 15),(R Z4822 u72 72),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5860 u120 120),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2694 u120 120),(R Z7285 u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3596⟩,⟨⟨(R u88 (R u86 Z1113 86) 88),Z5128,(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u40 Z2045 40),(R (R Z6536 u34 34) u98 98),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2995,(R (R (R Z7592 u34 34) u98 98) u108 108),Z2995,Z2995⟩,Z3843⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22817 ok22817)
