import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s24578 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116988376039227438) (lf 155653) (lf 155653)) (node (lf 59926403964941) (lf 9150422824656682041388) (lf 59926403964941) (lf 59926403964941)) (node (lf 114363102478478) (lf 134148203937800) (lf 114363102478478) (lf 114363102478478)) (node (lf 1135043461982863572) (lf 7305793456577180106802) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 11611119757) (lf 123158389325900) (lf 11611119757) (lf 11611119757)) (node (lf 64324987412501) (lf 954868679756480564) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211594469526) (lf 7748542315054057996300) (lf 118211594469526) (lf 118211594469526)) (node (lf 3293449) (lf 1098981670956761148) (lf 3293449) (lf 3293449))) (node (node (lf 3959644179) (lf 1080949679992504348) (lf 3959644179) (lf 3959644179)) (node (lf 102816283967642) (lf 9150548936441364922432) (lf 102816283967642) (lf 102816283967642)) (node (lf 778319) (lf 7674611236765148987428) (lf 778319) (lf 778319)) (node (lf 3490127) (lf 1044949469739286608) (lf 3490127) (lf 3490127))) (node (node (lf 1026913085091496068) (lf 1080956277062271016) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 56630151012359) (lf 1062939679260966920) (lf 56630151012359) (lf 56630151012359)) (node (lf 1117020816129425576) (lf 9002812839971183280166) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 981891931620196380))) (node (node (node (lf 1597587) (lf 131952334995508) (lf 1597587) (lf 1597587)) (node (lf 130304812884133) (lf 8265096202707324796972) (lf 130304812884133) (lf 130304812884133)) (node (lf 16175079633) (lf 738667310608580620) (lf 16175079633) (lf 16175079633)) (node (lf 16712016057) (lf 9003001997752602951730) (lf 16712016057) (lf 16712016057))) (node (node (lf 13959807116) (lf 1008923977362178134) (lf 13959807116) (lf 13959807116)) (node (lf 93696104730989123407855638) (lf 1117005965339246644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104575551798932480008470554) (lf 6936714443421567451156) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3227941) (lf 8560199085085080240196) (lf 3227941) (lf 3227941))) (node (node (lf 85837127663781805736280076) (lf 9298023790048298139676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311917) (lf 1008923970718318668) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990887) (lf 828752497295687716) (lf 1990887) (lf 1990887)) (lf 3473761)) (node (node (lf 8486322024707295297670) (lf 8855301938875533361192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047012361) (lf 1044928579017981960) (lf 7047012361) (lf 7047012361)) (node (lf 110016824881924623630630956) (lf 1062940778773020710) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 107213658619944))) (node (node (node (lf 1105927) (lf 1116999922186387510) (lf 1105927) (lf 1105927)) (node (lf 11745444006) (lf 1135002771930906670) (lf 11745444006) (lf 11745444006)) (node (lf 1744981) (lf 6936804511016068513804) (lf 1744981) (lf 1744981)) (node (lf 14020088509751603462204) (lf 8707773031077955321912) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1220629) (lf 6346436651858344083484) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 1135043453861691444) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 7305757411287486660628) (lf 68725718605909) (lf 68725718605909)) (node (lf 3391797) (lf 8707854102468317904964) (lf 3391797) (lf 3391797))) (node (node (lf 270359) (lf 9150593952646429409308) (lf 270359) (lf 270359)) (node (lf 864795044787617948) (lf 9150593986731289870426) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7315693605) (lf 7748515306650433257508) (lf 7315693605) (lf 7315693605)) (lf 3408249)) (node (node (lf 128104447402149) (lf 9150548923247225389096) (lf 128104447402149) (lf 128104447402149)) (node (lf 99740291233317385788735498) (lf 909830483788398600) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399366828) (lf 9002857878166480322602) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 819749701120606252))) (node (node (node (lf 10403029131) (lf 927847087293972544) (lf 10403029131) (lf 10403029131)) (node (lf 32439284441139) (lf 9298167915131978907694) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510330785941) (lf 7305793435686459179020) (lf 121510330785941) (lf 121510330785941)) (node (lf 2072801) (lf 9002893916859104002108) (lf 2072801) (lf 2072801))) (node (node (lf 12282159251) (lf 8264916049926136627228) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120780456) (lf 1080966172667117626) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 123709890977949) (lf 8117513229723985657876) (lf 123709890977949) (lf 123709890977949)) (node (lf 3506497) (lf 8707854103567829532742) (lf 3506497) (lf 3506497))) (node (node (lf 417827) (lf 783718697629237288) (lf 417827) (lf 417827)) (node (lf 614467) (lf 81369766199304) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 8707773020082839044132) (lf 7047274535) (lf 7047274535)) (lf 3506559)) (node (node (lf 129204361732267) (lf 94563100688428) (lf 129204361732267) (lf 129204361732267)) (node (lf 59928820162573) (lf 936857579513495560) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662547) (lf 1062942977796276266) (lf 16443662547) (lf 16443662547)) (lf 1135001675037114412)))) (node (node (node (node (lf 1138821) (lf 102265520603188) (lf 1138821) (lf 1138821)) (node (lf 4094009357) (lf 7822284272944942678060) (lf 4094009357) (lf 4094009357)) (node (lf 5436465229) (lf 1062977062656868360) (lf 5436465229) (lf 5436465229)) (node (lf 8121147479) (lf 8117450195821876772914) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723143) (lf 954876383787122766) (lf 5301723143) (lf 5301723143)) (node (lf 64325255864357) (lf 1080969471201902644) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348821) (lf 8707773006888699510796) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277077) (lf 8707908141265799938108) (lf 3277077) (lf 3277077))) (node (node (lf 12550643867) (lf 7084387479601361141788) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 8855446067257749012544) (lf 35738222026781) (lf 35738222026781)) (node (lf 12986944728738600517664) (lf 8707628904894762926116) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424597) (lf 1098993765584666706) (lf 3424597) (lf 3424597))) (node (node (lf 88859811084653856798556166) (lf 819747496258879528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 846767993437601800) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742763) (lf 7305793449980110340134) (lf 7315742763) (lf 7315742763)) (lf 1116982328255512604))) (node (node (node (lf 4630585349) (lf 136347495456820) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763674276) (lf 9150548925446248644652) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102158438002440724053245970) (lf 9002749775282748817420) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615707) (lf 8707709980683172020280) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570207763) (lf 1135024766928781398) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 981902372551442484) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 8560027921910960783380) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 8560226106682844512324) (lf 3162407) (lf 3162407))) (node (node (lf 103914386186389) (lf 1008892084881031196) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570810909) (lf 1080987063388209228) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925315) (lf 7231970443788607258660) (lf 1925315) (lf 1925315)) (lf 3162467)) (node (node (lf 3825541159) (lf 981877083783921704) (lf 3825541159) (lf 3825541159)) (node (lf 7047159877) (lf 891810587452260360) (lf 7047159877) (lf 7047159877)) (node (lf 110016824881924623227781164) (lf 6936777505910978658346) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 963877533915988008))) (node (node (node (lf 11208351879) (lf 102265520750650) (lf 11208351879) (lf 11208351879)) (node (lf 4362461229) (lf 7600923345159537033262) (lf 4362461229) (lf 4362461229)) (node (lf 64327135158341) (lf 828739303156154380) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980484285) (lf 990893079266000952) (lf 16980484285) (lf 16980484285))) (node (node (lf 10537312403) (lf 6862945485923151052828) (lf 10537312403) (lf 10537312403)) (node (lf 66524279119913) (lf 9150449851752004452406) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605853) (lf 7305793440084505690132) (lf 68725718605853) (lf 68725718605853)) (node (lf 3424567) (lf 9003074065242245660740) (lf 3424567) (lf 3424567))) (node (node (lf 188431) (lf 6420241649148895789096) (lf 188431) (lf 188431)) (node (lf 1135012671898615964) (lf 738667307118723080) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 15906709733) (lf 8707745998485074772004) (lf 15906709733) (lf 15906709733)) (lf 3539321)) (node (node (lf 1044936279962468516) (lf 9150666016837537234984) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1053962173196812426) (lf 1062952873400696840) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974385) (lf 882798991359115306) (lf 1974385) (lf 1974385)) (lf 878307491996762156))) (node (node (node (lf 13624270987) (lf 981890282822516800) (lf 13624270987) (lf 13624270987)) (node (lf 837769598262853778) (lf 1008906378532012084) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134705007206549) (lf 882782498684698636) (lf 134705007206549) (lf 134705007206549)) (node (lf 2040001) (lf 8560181066288524214332) (lf 2040001) (lf 2040001))) (node (node (lf 14429905047) (lf 783712102170083356) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949035) (lf 963875879145537600) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218709) (lf 9003056024455457079316) (lf 139103322218709) (lf 139103322218709)) (node (lf 3195205) (lf 8117504252211544850506) (lf 3195205) (lf 3195205))) (node (node (lf 1466531) (lf 7600842277067709333544) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 765702099425329160) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 9002956954059747770404) (lf 15503777959) (lf 15503777959)) (lf 878294296783290396)) (node (node (lf 8633913991695816810658) (lf 981879282806980652) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 59929625468941) (lf 1098987168514752520) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727597867093) (lf 6936804531906789441586) (lf 68727597867093) (lf 68727597867093)) (lf 837765199141748782)))) (node (node (node (node (lf 1138823) (lf 10939367476) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 9298023798844391161900) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965263) (lf 7748299120674179547148) (lf 7583965263) (lf 7583965263)) (node (lf 66528306077753) (lf 8117459203021131530290) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1433743) (lf 981901280086278228) (lf 1433743) (lf 1433743)) (node (lf 64324987297813) (lf 117653516156980) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769431) (lf 9002956940865608237068) (lf 66526963769431) (lf 66526963769431)) (node (lf 3440925) (lf 8117459212916736180292) (lf 3440925) (lf 3440925))) (node (node (lf 14698111115) (lf 9150422815860589019164) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860085) (lf 9298239982621621616704) (lf 68723570860085) (lf 68723570860085)) (node (lf 876645) (lf 7305712384087305895972) (lf 876645) (lf 876645)) (node (lf 3359067) (lf 1098999263142838360) (lf 3359067) (lf 3359067))) (node (node (lf 127005338443943) (lf 837761894768394280) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973270597) (lf 990883183660941320) (lf 5973270597) (lf 5973270597)) (node (lf 15772246187) (lf 8560172046994641551398) (lf 15772246187) (lf 15772246187)) (lf 774711505823563816))) (node (node (node (lf 4630683653) (lf 864791194952532022) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 9298167914032467279916) (lf 1433647) (lf 1433647)) (node (lf 133605361361107) (lf 6936741460621285212172) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727329366109) (lf 7748515317645549535288) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013707411) (lf 1135026965952036954) (lf 12013707411) (lf 12013707411)) (node (lf 101167352135830) (lf 1135024762163740724) (lf 101167352135830) (lf 101167352135830)) (node (lf 120960977551514) (lf 6936777493816350752788) (lf 120960977551514) (lf 120960977551514)) (node (lf 3162411) (lf 8560235113882099269700) (lf 3162411) (lf 3162411))) (node (node (lf 121506572181645) (lf 8265069172313467502620) (lf 121506572181645) (lf 121506572181645)) (node (lf 139101174472891) (lf 1135043453861691468) (lf 139101174472891) (lf 139101174472891)) (node (lf 8929278100447367282850) (lf 846766895805202468) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3285391)) (node (node (lf 3825541157) (lf 1134999473396219944) (lf 3825541157) (lf 3825541157)) (node (lf 5973352457) (lf 1044932977064558600) (lf 5973352457) (lf 5973352457)) (node (lf 139104396091621) (lf 828755795830571050) (lf 139104396091621) (lf 139104396091621)) (lf 1080956280485314600))) (node (node (node (lf 13356032135) (lf 963877535123947578) (lf 13356032135) (lf 13356032135)) (node (lf 7583834159) (lf 9150449847353957941294) (lf 7583834159) (lf 7583834159)) (node (lf 51133264076821) (lf 7305757406889440149516) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104664395965) (lf 8707908139066776682552) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14295408773) (lf 8855193845887406506012) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 1116992771199696950) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057741) (lf 8560172037099036901396) (lf 68725987057741) (lf 68725987057741)) (node (lf 3359035) (lf 9002920943954426413126) (lf 3359035) (lf 3359035))) (node (node (lf 1237135) (lf 7084324435803647606824) (lf 1237135) (lf 1237135)) (node (lf 516143) (lf 882782497342062600) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 8117459195324550135844) (lf 16443613413) (lf 16443613413)) (lf 3391869)) (node (node (lf 127555698237604) (lf 7084333445201925619756) (lf 127555698237604) (lf 127555698237604)) (node (lf 51132458688581) (lf 936856480001851400) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507057856721) (lf 891806190613872682) (lf 132507057856721) (lf 132507057856721)) (lf 954870334929666092))) (node (node (node (lf 1155085) (lf 1080969474624847936) (lf 1155085) (lf 1155085)) (node (lf 33538930286643) (lf 102259682132020) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098995421161226388) (lf 9002893890470824935436) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1135043461647171776) (lf 8707773033276978577468) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 12349259924) (lf 837755296490618908) (lf 12349259924) (lf 12349259924)) (node (lf 103916399648939) (lf 1116998268757835840) (lf 103916399648939) (lf 103916399648939)) (node (lf 1008927827197329564) (lf 7453232293481722200100) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3375433) (lf 990902974870650954) (lf 3375433) (lf 3375433))) (node (node (lf 88255274378863047984037892) (lf 9150368779262130241576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5167947781) (lf 882795691481792520) (lf 5167947781) (lf 5167947781)) (node (lf 7584161833) (lf 1098968476817227812) (lf 7584161833) (lf 7584161833)) (lf 107212853116956)) (node (node (lf 1417261) (lf 1135001672419278892) (lf 1417261) (lf 1417261)) (node (lf 44535523139655) (lf 1044946171204288520) (lf 44535523139655) (lf 44535523139655)) (node (lf 112434676557187077582389332) (lf 828760193877082162) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 927837191689322542)))) (node (node (node (node (lf 1204363) (lf 116561319460916) (lf 1204363) (lf 1204363)) (node (lf 103915460059277) (lf 8265069181109560524844) (lf 103915460059277) (lf 103915460059277)) (node (lf 7584096337) (lf 6936714439023520940044) (lf 7584096337) (lf 7584096337)) (node (lf 13872496543862660726840) (lf 990889780731117618) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 13892706439) (lf 1117009268907638868) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 136347495530548) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 8707854071681992327180) (lf 8120901717) (lf 8120901717)) (node (lf 3490079) (lf 7674755369545411149892) (lf 3490079) (lf 3490079))) (node (node (lf 33537050976269) (lf 8043645193033766928412) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977645) (lf 981901273039798348) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990885) (lf 8560090981101837107236) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 8707908158857985982556) (lf 3318163) (lf 3318163))) (node (node (lf 6715398561535624495238) (lf 7600923341861002149928) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047094343) (lf 891806189405683720) (lf 7047094343) (lf 7047094343)) (node (lf 68727060930605) (lf 909818390100131878) (lf 68727060930605) (lf 68727060930605)) (lf 878301994170105896))) (node (node (node (lf 13221601413) (lf 963877534855512118) (lf 13221601413) (lf 13221601413)) (node (lf 25841409253391) (lf 95662612316206) (lf 25841409253391) (lf 25841409253391)) (node (lf 8043744303020015894674) (lf 8117333081340843999244) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 14020088513050675347548) (lf 7453376419664914595896) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12013756563) (lf 1117015865977405536) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558581) (lf 1117015860944044084) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555817037) (lf 801722103438393364) (lf 53332555817037) (lf 53332555817037)) (node (lf 3326251) (lf 1044942872669519940) (lf 3326251) (lf 3326251))) (node (node (lf 990878240020267148) (lf 9298113862040845713436) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115557073053) (lf 9150593983432754987092) (lf 106115557073053) (lf 106115557073053)) (node (lf 7047258181) (lf 9002857874867945439268) (lf 7047258181) (lf 7047258181)) (lf 3178869)) (node (node (lf 3825541129) (lf 8855392010868080934952) (lf 3825541129) (lf 3825541129)) (node (lf 12101532535098593296392) (lf 101160975794184) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 9298240007368016167084) (lf 846770194340085802) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 1135014319756378152))) (node (node (node (lf 2885787659) (lf 1116999922454822970) (lf 2885787659) (lf 2885787659)) (node (lf 7583834153) (lf 1116988373153185838) (lf 7583834153) (lf 7583834153)) (node (lf 64327672045637) (lf 8117414146134136815628) (lf 64327672045637) (lf 64327672045637)) (node (lf 1007727) (lf 882808886963765308) (lf 1007727) (lf 1007727))) (node (node (lf 1237139) (lf 774704901304713244) (lf 1237139) (lf 1237139)) (node (lf 12953526441) (lf 8265006138411358617658) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556701) (lf 8560181044298291658772) (lf 68725718556701) (lf 68725718556701)) (node (lf 3350935) (lf 990900775847395398) (lf 3350935) (lf 3350935))) (node (node (lf 6510092321) (lf 8264916056523206393896) (lf 6510092321) (lf 6510092321)) (node (lf 12953559225) (lf 738671705165299720) (lf 12953559225) (lf 12953559225)) (node (lf 16443547813) (lf 7748542328248197529636) (lf 16443547813) (lf 16443547813)) (lf 3506557)) (node (node (lf 90068884478223274941366282) (lf 9297942734051098345516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132458688525) (lf 1044942872669356040) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 8560226092389193351210) (lf 1990771) (lf 1990771)) (lf 1008900885470511148))) (node (node (node (lf 10537246859) (lf 1135014321366990912) (lf 10537246859) (lf 10537246859)) (node (lf 33538661834773) (lf 1116994970222805044) (lf 33538661834773) (lf 33538661834773)) (node (lf 65426915254355) (lf 8560181039900245147660) (lf 65426915254355) (lf 65426915254355)) (node (lf 3285391) (lf 8707800054874742849596) (lf 3285391) (lf 3285391))) (node (node (lf 1946378259) (lf 954848888547082268) (lf 1946378259) (lf 1946378259)) (node (lf 846779546229620890) (lf 9298086860234290741312) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1135030266232471708) (lf 6789167521225479897124) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3359055) (lf 8707854105766852788298) (lf 3359055) (lf 3359055))) (node (node (lf 125905692598437) (lf 864783491727261736) (lf 125905692598437) (lf 125905692598437)) (node (lf 125357547602052) (lf 945846087204503560) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905372803241) (lf 8707908128071660404772) (lf 136905372803241) (lf 136905372803241)) (lf 878307490923020316)) (node (node (lf 7315234859) (lf 9297978762848117375020) (lf 7315234859) (lf 7315234859)) (node (lf 114912858300615) (lf 115454627168264) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104933028053) (lf 846774592386596914) (lf 139104933028053) (lf 139104933028053)) (lf 981880387217866798))))) (node (node (node (node (node (lf 155659) (lf 1116999921649516590) (lf 155659) (lf 155659)) (node (lf 4094009381) (lf 9297996777246626889772) (lf 4094009381) (lf 4094009381)) (node (lf 114363102445710) (lf 1044956066809085960) (lf 114363102445710) (lf 114363102445710)) (node (lf 1117027414004498644) (lf 7674728338052042227762) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 774704907278172292) (lf 131952334995532) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538930286629) (lf 963875879145439284) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430126230) (lf 909804096448970764) (lf 14430126230) (lf 14430126230)) (node (lf 3178765) (lf 8560280145480326545468) (lf 3178765) (lf 3178765))) (node (node (lf 6107389979) (lf 1116978477548339228) (lf 6107389979) (lf 6107389979)) (node (lf 1548349) (lf 9298122889031309770816) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 7748398213060121411620) (lf 1843297) (lf 1843297)) (node (lf 3539279) (lf 8707854109065387671632) (lf 3539279) (lf 3539279))) (node (node (lf 1026915284114751620) (lf 1116985074618105896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118211393151111) (lf 1098968476816801800) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621465768) (lf 7231952430489609371686) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 1008913529384468508))) (node (node (node (lf 7158066364012550996100) (lf 131954482479156) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 9150539918246993887276) (lf 130303739076749) (lf 130303739076749)) (node (lf 131956429430990) (lf 8117306059743079727116) (lf 131956429430990) (lf 131956429430990)) (node (lf 136905574121656) (lf 9003056040948131495986) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 13959807116) (lf 1080981571400237142) (lf 13959807116) (lf 13959807116)) (node (lf 93696104730989123407757334) (lf 1080980466318344244) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 7231862348601457147924) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260709) (lf 8707773037675025088580) (lf 3260709) (lf 3260709))) (node (node (lf 85837127663780156267462668) (lf 954848888547278876) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311901) (lf 1008926169741606988) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 8560118002699601379364) (lf 1892547) (lf 1892547)) (lf 3490145)) (node (node (lf 1384489) (lf 9150449844055423057960) (lf 1384489) (lf 1384489)) (node (lf 5973352517) (lf 1062942977795899400) (lf 5973352517) (lf 5973352517)) (node (lf 110016382146554406048989228) (lf 8560280133385698639910) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 927848736896958504))) (node (node (node (lf 2617319431) (lf 1135014320695902262) (lf 2617319431) (lf 2617319431)) (node (lf 11745443982) (lf 819750794793762862) (lf 11745443982) (lf 11745443982)) (node (lf 48933972369477) (lf 7231952416195958210572) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549869) (lf 7748569360841078079544) (lf 16980549869) (lf 16980549869))) (node (node (lf 46732801187861) (lf 6420223628153316507676) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136297) (lf 864791189114060854) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398294557) (lf 7748479269057321205780) (lf 51133398294557) (lf 51133398294557)) (node (lf 3424565) (lf 9003002007648207601732) (lf 3424565) (lf 3424565))) (node (node (lf 270351) (lf 9298167905236374257692) (lf 270351) (lf 270351)) (node (lf 1135012671898730668) (lf 9298167939321234718810) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7852564549) (lf 882795692824231972) (lf 7852564549) (lf 7852564549)) (lf 3424633)) (node (node (lf 128105521160359) (lf 8855446054063609479208) (lf 128105521160359) (lf 128105521160359)) (node (lf 129207314800843) (lf 103359999082504) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 7305793452179133595690) (lf 7584211023) (lf 7584211023)) (lf 837764099630121004))) (node (node (node (lf 11476770955) (lf 927848738507571264) (lf 11476770955) (lf 11476770955)) (node (lf 92487031319405306755432466) (lf 9150666020136072118318) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 117112149942421) (lf 7453367388276404027404) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072769) (lf 7453376421863937851452) (lf 2072769) (lf 2072769))) (node (node (lf 14429642899) (lf 9150359765465805717532) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1135009369000869946) (lf 1531963) (lf 1531963)) (node (lf 139103053766869) (lf 9002956945263654748180) (lf 139103053766869) (lf 139103053766869)) (node (lf 3522881) (lf 9003002008747719229510) (lf 3522881) (lf 3522881))) (node (node (lf 1351843) (lf 6862972514117985091624) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 1044916484389896200) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 8560226089090658467876) (lf 6912794663) (lf 6912794663)) (lf 3539327)) (node (node (lf 129205167038635) (lf 927836086473228332) (lf 129205167038635) (lf 129205167038635)) (node (lf 59929625468997) (lf 108857557303304) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443662515) (lf 8707854088174666743850) (lf 16443662515) (lf 16443662515)) (lf 95668450787374)))) (node (node (node (node (lf 1204357) (lf 107214866432052) (lf 1204357) (lf 1204357)) (node (lf 7315365933) (lf 8265006130714777223212) (lf 7315365933) (lf 7315365933)) (node (lf 53331750412365) (lf 1099005860212703240) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147447) (lf 8560172053591711318066) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 963883583041880142) (lf 5301985295) (lf 5301985295)) (node (lf 33538661720085) (lf 1116998268757737524) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401685) (lf 9002920912068589207564) (lf 5973401685) (lf 5973401685)) (node (lf 3293461) (lf 7453376426261984362564) (lf 3293461) (lf 3293461))) (node (node (lf 14698127515) (lf 837755297698627612) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 9150593972437638709312) (lf 68723839311931) (lf 68723839311931)) (node (lf 12986944728738600452128) (lf 6789203550022498926628) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359063) (lf 9003002015344788996178) (lf 3359063) (lf 3359063))) (node (node (lf 88859811120682653817520134) (lf 8264961092519480180776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 882796790993436680) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181262891) (lf 7453367402570055188518) (lf 7181262891) (lf 7181262891)) (lf 1116999920441557020))) (node (node (node (lf 2483134469) (lf 136352529055796) (lf 2483134469) (lf 2483134469)) (node (lf 1062944631225090188) (lf 9298122878036193493036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102158438020455122562727954) (lf 6567788564747913576460) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615675) (lf 9002857885863061717048) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 1008926176385433690) (lf 5570453523) (lf 5570453523)) (node (lf 100617327796375) (lf 1008923970718318644) (lf 100617327796375) (lf 100617327796375)) (node (lf 120960977617098) (lf 9002749779680795328532) (lf 120960977617098) (lf 120960977617098)) (node (lf 3227943) (lf 8707800059272789360708) (lf 3227943) (lf 3227943))) (node (node (lf 121506572230805) (lf 1080949679992700956) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570745373) (lf 1135030259721961548) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925283) (lf 7305757420083579682852) (lf 1925283) (lf 1925283)) (lf 3342691)) (node (node (lf 2751782921) (lf 1008898681950797864) (lf 2751782921) (lf 2751782921)) (node (lf 5973254153) (lf 909824986230177800) (lf 5973254153) (lf 5973254153)) (node (lf 139104396091627) (lf 6936804527508742930474) (lf 139104396091627) (lf 139104396091627)) (lf 981877088682983464))) (node (node (node (lf 13355835527) (lf 107214866579514) (lf 13355835527) (lf 13355835527)) (node (lf 7583686701) (lf 7822284274044454305838) (lf 7583686701) (lf 7583686701)) (node (lf 46734814781461) (lf 8560117989505461846028) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980353213) (lf 1044936275599753272) (lf 16980353213) (lf 16980353213))) (node (node (lf 14295408787) (lf 7084306414808068325404) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023593) (lf 9298023804341949300790) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555767885) (lf 7748515297854340235284) (lf 53332555767885) (lf 53332555767885)) (node (lf 3506487) (lf 909835982286176326) (lf 3506487) (lf 3506487))) (node (node (lf 86441664369572614215221262) (lf 774711498374479912) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 532543) (lf 765688905285599240) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 9002893903664964468772) (lf 16443580645) (lf 16443580645)) (lf 3187075)) (node (node (lf 127554691580068) (lf 9298239969427482083368) (lf 127554691580068) (lf 127554691580068)) (node (lf 44535388921925) (lf 1098981670956531720) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194665) (lf 8560172049193664806954) (lf 7584194665) (lf 7584194665)) (lf 94568939356204))) (node (node (node (lf 11476885643) (lf 981891934036115520) (lf 11476885643) (lf 11476885643)) (node (lf 1089971177395601554) (lf 1080963973643681844) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 8117450174931155845132) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974497) (lf 8707755018878469062716) (lf 1974497) (lf 1974497))) (node (node (lf 12416376981) (lf 8264925057125391384604) (lf 12416376981) (lf 12416376981)) (node (lf 94905178124558541550665770) (lf 981890277923455040) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890928797) (lf 6789149506826970382372) (lf 123709890928797) (lf 123709890928797)) (node (lf 3227973) (lf 8707800062571324244042) (lf 3227973) (lf 3227973))) (node (node (lf 1351717) (lf 7822203205952626606120) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 801730896981164040) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 990882084149723172) (lf 1908841) (lf 1908841)) (lf 774708756574732316)) (node (node (lf 8633859947400709554314) (lf 1008900880973856812) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947084) (lf 945866977925742600) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727597867061) (lf 7231952437086679138354) (lf 68727597867061) (lf 68727597867061)) (lf 864786796906020910)))) (node (node (node (node (lf 1204359) (lf 13086851124) (lf 1204359) (lf 1204359)) (node (lf 103915460059301) (lf 1008900880974053420) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510223437) (lf 6125057699778824273932) (lf 6510223437) (lf 6510223437)) (node (lf 66528305946681) (lf 8560181060790966075442) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1695887) (lf 1008922877850550356) (lf 1695887) (lf 1695887)) (node (lf 93089501971846011145191444) (lf 119852807847988) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8120901719) (lf 1044912086343942156) (lf 8120901719) (lf 8120901719)) (node (lf 3490077) (lf 8560181070686570725444) (lf 3490077) (lf 3490077))) (node (node (lf 14698373275) (lf 9297996768450533867548) (lf 14698373275) (lf 14698373275)) (node (lf 33539064438813) (lf 9298276011418640646208) (lf 33539064438813) (lf 33539064438813)) (node (lf 106994141370981130044981282) (lf 7748434241857140441124) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391835) (lf 1062977062656868440) (lf 3391835) (lf 3391835))) (node (node (lf 127004935774343) (lf 8264979106917989695528) (lf 127004935774343) (lf 127004935774343)) (node (lf 7047012421) (lf 1044926379994693640) (lf 7047012421) (lf 7047012421)) (node (lf 1941613) (lf 9002893904764476096550) (lf 1941613) (lf 1941613)) (lf 783718705078321192))) (node (node (node (lf 4630814725) (lf 878307492667850806) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 9150666019036560490540) (lf 3154468903) (lf 3154468903)) (node (lf 120410819158163) (lf 7231889365801174908940) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727329366077) (lf 882806687940509752) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161191059) (lf 1080987066810892384) (lf 14161191059) (lf 14161191059)) (node (lf 101167352037526) (lf 1008926169741606964) (lf 101167352037526) (lf 101167352037526)) (node (lf 120410617757850) (lf 7231925398996240449556) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244331) (lf 8707809066472044118084) (lf 3244331) (lf 3244331))) (node (node (lf 121508719730837) (lf 8043735265026314502172) (lf 121508719730837) (lf 121508719730837)) (node (lf 103916399599773) (lf 8855446074954330406990) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 8117414159328276348964) (lf 1876069) (lf 1876069)) (lf 3457393)) (node (node (lf 2751766537) (lf 7822347321140702724136) (lf 2751766537) (lf 2751766537)) (node (lf 7047094281) (lf 1062947375842476040) (lf 7047094281) (lf 7047094281)) (node (lf 139104396091565) (lf 8707691958588081111082) (lf 139104396091565) (lf 139104396091565)) (lf 1116985077504344104))) (node (node (node (lf 891803995751956615) (lf 1008908582051905594) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 4362444841) (lf 9298023799943902789678) (lf 4362444841) (lf 4362444841)) (node (lf 64327403610181) (lf 7674692288364302270476) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127525053) (lf 7305793462074738245692) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 954848892909928580) (lf 9150341751067296202780) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416639145) (lf 8265105215404137693238) (lf 12416639145) (lf 12416639145)) (node (lf 53332555702301) (lf 9002893894868871446548) (lf 53332555702301) (lf 53332555702301)) (node (lf 3440955) (lf 936857580050448454) (lf 3440955) (lf 3440955))) (node (node (lf 10335993998) (lf 774711499985092648) (lf 10335993998) (lf 10335993998)) (node (lf 1581121) (lf 76971719622664) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 8560181053094384680996) (lf 15906676933) (lf 15906676933)) (lf 3416479)) (node (node (lf 1400875) (lf 783720898263105580) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 945863679390810120) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175177937) (lf 8560181056392919564330) (lf 16175177937) (lf 16175177937)) (lf 963877534184423468))) (node (node (node (lf 42334217805837) (lf 1080971125838446656) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638579237) (lf 954865381221548084) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653250196) (lf 7453376395475658784780) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3162371) (lf 9002920938456868274236) (lf 3162371) (lf 3162371))) (node (node (lf 1507478) (lf 864776894657495068) (lf 1507478) (lf 1507478)) (node (lf 103916399648923) (lf 1135012667535753280) (lf 103916399648923) (lf 103916399648923)) (node (lf 9298167940976811344028) (lf 747687704002871332) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3457353) (lf 1044946171204403274) (lf 3457353) (lf 3457353))) (node (node (lf 88255274414891845003001860) (lf 9297942731852075089960) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6778560517) (lf 891802890870751240) (lf 6778560517) (lf 6778560517)) (node (lf 8121032745) (lf 8560280132286187012132) (lf 8121032745) (lf 8121032745)) (lf 878301993364799516)) (node (node (lf 3020251173) (lf 7084369473998944649260) (lf 3020251173) (lf 3020251173)) (node (lf 100949364644900102929465414) (lf 1062960569982205960) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 112434528969722038816768052) (lf 8707691962986127622194) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 954870335063883822)))) (node (node (node (node (lf 1335435) (lf 117660831105076) (lf 1335435) (lf 1335435)) (node (lf 130304812884139) (lf 9150512896649229615148) (lf 130304812884139) (lf 130304812884139)) (node (lf 132506252353743) (lf 7231862344203410636812) (lf 132506252353743) (lf 132506252353743)) (node (lf 13872496542763149099064) (lf 1044932977064869938) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 13892968591) (lf 1135023667417153620) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 138546787221556) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967257) (lf 8707908114877520871436) (lf 8120967257) (lf 8120967257)) (node (lf 3522847) (lf 7748542345840383574084) (lf 3522847) (lf 3522847))) (node (node (lf 85835946946058649289785356) (lf 8265006121918684200988) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738221977629) (lf 1008922871206674508) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876163) (lf 9002812838871671652388) (lf 1876163) (lf 1876163)) (node (lf 3375457) (lf 9003056064037875679324) (lf 3375457) (lf 3375457))) (node (node (lf 8486322024707362447522) (lf 7822284270745919422504) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5436399625) (lf 936842186350477320) (lf 5436399625) (lf 5436399625)) (node (lf 62129722466349) (lf 8560199068592405823526) (lf 62129722466349) (lf 62129722466349)) (lf 837761900606865448))) (node (node (node (lf 11074183301) (lf 981891933365026870) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810471) (lf 1008901980485484590) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929188018558074372242) (lf 8560054939110678544396) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 14020088513050675347516) (lf 7674737348549831868472) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14161240211) (lf 1135030264486920288) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813353) (lf 1135030259721961524) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057755) (lf 8560090972305744085012) (lf 68725987057755) (lf 68725987057755)) (node (lf 3244337) (lf 1062957271447437380) (lf 3244337) (lf 3244337))) (node (node (lf 990895282651873428) (lf 8265105201110486532124) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139101174472877) (lf 9150666041026793046100) (lf 139101174472877) (lf 139101174472877)) (node (lf 7047258149) (lf 7305793448880598712356) (lf 7047258149) (lf 7047258149)) (lf 3277173)) (node (node (lf 7046897705) (lf 9150539916047970631720) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 1044936275599491080) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152620) (lf 8117414162626811232298) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 783720904101576748))) (node (node (node (lf 5033271307) (lf 1135009371618508858) (lf 5033271307) (lf 5033271307)) (node (lf 1369129474180087848) (lf 1135002771931103278) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 64327135043605) (lf 8560136003903971360780) (lf 64327135043605) (lf 64327135043605)) (node (lf 14093861976347205419070) (lf 8117450201319434911804) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 1237127) (lf 6715389547731715719196) (lf 1237127) (lf 1237127)) (node (lf 136902151184553) (lf 8855301948771138011194) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725718491165) (lf 9002902902068126203924) (lf 68725718491165) (lf 68725718491165)) (node (lf 3375425) (lf 1044943972181147718) (lf 3375425) (lf 3375425))) (node (node (lf 303139) (lf 8855211866882985787432) (lf 303139) (lf 303139)) (node (lf 12953551032) (lf 801722100888010760) (lf 12953551032) (lf 12953551032)) (node (lf 15369543845) (lf 909817290588504100) (lf 15369543845) (lf 15369543845)) (lf 3539325)) (node (node (lf 90068884532266470469812234) (lf 819749693805723692) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928551710733) (lf 1062957271447273480) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679251) (lf 8707800044979138199594) (lf 7852679251) (lf 7852679251)) (lf 1008913530458210348))) (node (node (node (lf 11610988683) (lf 116561319460940) (lf 11610988683) (lf 11610988683)) (node (lf 64325524299827) (lf 1135009369000722484) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106587159) (lf 8707754992490189996044) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293443) (lf 9002956967253887303740) (lf 3293443) (lf 3293443))) (node (node (lf 1946378251) (lf 963856087936040988) (lf 1946378251) (lf 1946378251)) (node (lf 103366643826858) (lf 8855392024062220468288) (lf 103366643826858) (lf 103366643826858)) (node (lf 794719) (lf 6936741473815424745508) (lf 794719) (lf 794719)) (node (lf 3408207) (lf 8707908148962381332554) (lf 3408207) (lf 3408207))) (node (node (lf 774711505958748292) (lf 92364077432872) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1026937276495052932) (lf 90165859352584) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1117024664621465828) (lf 9003056033251550101540) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 107212853313564)) (node (node (lf 24741897609229) (lf 7084387488397454164012) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858267791) (lf 120952453791752) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104664461525) (lf 8117414167024857743410) (lf 139104664461525) (lf 139104664461525)) (lf 1008901984982138926))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135002774548742190) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020201997) (lf 864785691555921964) (lf 3020201997) (lf 3020201997)) (node (lf 113813011087502) (lf 1062970465587003400) (lf 113813011087502) (lf 113813011087502)) (node (lf 1135041812513980628) (lf 7748515314347014651954) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1171471) (lf 136352529055820) (lf 1171471) (lf 1171471)) (node (lf 64325524332597) (lf 981890277923356724) (lf 64325524332597) (lf 64325524332597)) (node (lf 14430027926) (lf 8117477196528920117260) (lf 14430027926) (lf 14430027926)) (node (lf 3195149) (lf 8707854098070271393852) (lf 3195149) (lf 3195149))) (node (node (lf 10537361555) (lf 1134992876326256668) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026805) (lf 8265123235300205346880) (lf 35738222026805) (lf 35738222026805)) (node (lf 12986944728738600517712) (lf 765702102512386084) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162451) (lf 990907372917162066) (lf 3162451) (lf 3162451))) (node (node (lf 1368103) (lf 1134999473396023336) (lf 1368103) (lf 1368103)) (node (lf 1035945575865442498) (lf 801731996492808200) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621449384) (lf 828753596807315494) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 1080953531236483100))) (node (node (node (lf 872488965) (lf 136347495333923) (lf 872488965) (lf 872488965)) (node (lf 130304812884109) (lf 9298113870836938735660) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728595) (lf 8560027917512914272268) (lf 1728595) (lf 1728595)) (node (lf 8389615731) (lf 7231970454783723536440) (lf 8389615731) (lf 8389615731))) (node (node (lf 1704078) (lf 1117010366271782998) (lf 1704078) (lf 1704078)) (node (lf 93696104730988573316399126) (lf 1117009263874179124) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357895706) (lf 7305649324896429572116) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3309861) (lf 9002920942854914785348) (lf 3309861) (lf 3309861))) (node (node (lf 85837127663781805736230924) (lf 963856087936237596) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33538661785629) (lf 1080983764853276748) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892515) (lf 8707691955289546227748) (lf 1892515) (lf 1892515)) (lf 3514795)) (node (node (lf 2751782949) (lf 9298023796645367906344) (lf 2751782949) (lf 2751782949)) (node (lf 7047094341) (lf 846774590507466760) (lf 7047094341) (lf 7047094341)) (node (lf 110016824881924623630434348) (lf 9003056034351061729318) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 954870334661230632))) (node (node (node (lf 4764803079) (lf 864793393975787578) (lf 4764803079) (lf 4764803079)) (node (lf 11745411214) (lf 837765193303277614) (lf 11745411214) (lf 11745411214)) (node (lf 64327403610195) (lf 7305739392490930634764) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980549821) (lf 936849883469054008) (lf 16980549821) (lf 16980549821))) (node (node (lf 10182981046450943836164) (lf 756690502795198492) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953542185) (lf 7896071254737473241142) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718605901) (lf 846758099712180244) (lf 68725718605901) (lf 68725718605901)) (node (lf 3359031) (lf 8707908145663846449220) (lf 3359031) (lf 3359031))) (node (node (lf 221207) (lf 9150666010240467468316) (lf 221207) (lf 221207)) (node (lf 1135012671898730652) (lf 9298276029010826690656) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564517) (lf 8117450188125295378468) (lf 7852564517) (lf 7852564517)) (lf 3449251)) (node (node (lf 128105521160357) (lf 9150593959243499175976) (lf 128105521160357) (lf 128105521160357)) (node (lf 981897982089117834) (lf 990895278289027080) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 7674728333653995716650) (lf 7584210991) (lf 7584210991)) (lf 878304193461829676))) (node (node (node (lf 13624254603) (lf 954870336271843392) (lf 13624254603) (lf 13624254603)) (node (lf 102816619585683) (lf 9298239972726016966702) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470319253) (lf 7674728317161321299980) (lf 134704470319253) (lf 134704470319253)) (node (lf 2040049) (lf 891816086218522684) (lf 2040049) (lf 2040049))) (node (node (lf 12282159239) (lf 9297933718055750565916) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 9298167921729048674362) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733455517) (lf 1044916484390453268) (lf 121510733455517) (lf 121510733455517)) (node (lf 3547567) (lf 8707908146763358076998) (lf 3547567) (lf 3547567))) (node (node (lf 1368227) (lf 7084333443002902364200) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 1098959680723648520) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 8707800041680603316260) (lf 15638257863) (lf 15638257863)) (lf 131954482479139)) (node (node (lf 102816082649227) (lf 954857684640104492) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132458639373) (lf 1044943972181000200) (lf 51132458639373) (lf 51132458639373)) (node (lf 16309182643) (lf 8707908131370195288106) (lf 16309182643) (lf 16309182643)) (lf 107214061076526)))) (node (node (node (node (lf 1335429) (lf 105564055535668) (lf 1335429) (lf 1335429)) (node (lf 7315234829) (lf 8855301941074556616748) (lf 7315234829) (lf 7315234829)) (node (lf 62127843434573) (lf 1099008059235991560) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986667575) (lf 9002893911361545863218) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171595) (lf 1008919579315667022) (lf 1171595) (lf 1171595)) (node (lf 64325524299813) (lf 1135012667535654964) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526426882133) (lf 8707800028486463782924) (lf 66526426882133) (lf 66526426882133)) (node (lf 3375389) (lf 7674737355146901635140) (lf 3375389) (lf 3375389))) (node (node (lf 12550627475) (lf 8264979100320919928860) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 9298167925027583557696) (lf 33539064504365) (lf 33539064504365)) (node (lf 12986944728738332016672) (lf 6936777502612443775012) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3424599) (lf 9003074072938827055186) (lf 3424599) (lf 3424599))) (node (node (lf 100617059377319) (lf 9150404808059149271080) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 891803990382395400) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 7674728331454972461094) (lf 15906726091) (lf 15906726091)) (lf 1134996726765027356))) (node (node (node (lf 4630618117) (lf 138549404860468) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674252) (lf 8265123224305089069100) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 120410953392339) (lf 7231871351402665394188) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255135803) (lf 7305793459875714990136) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659219) (lf 1080983768276009050) (lf 10134659219) (lf 10134659219)) (node (lf 828762948696850582) (lf 1080981565829988404) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 990912328639266970) (lf 7305676346494193844244) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260711) (lf 945863679793578052) (lf 3260711) (lf 3260711))) (node (node (lf 103914386186381) (lf 1116978477548535836) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187757) (lf 1117024657037197388) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990851) (lf 7453331372673524531236) (lf 1990851) (lf 1990851)) (lf 3178861)) (node (node (lf 7046766631) (lf 1080956277062467624) (lf 7046766631) (lf 7046766631)) (node (lf 7046995977) (lf 97862440861704) (lf 7046995977) (lf 7046995977)) (node (lf 132507057873069) (lf 7305739408983605051434) (lf 132507057873069) (lf 132507057873069)) (lf 1008898686447255592))) (node (node (node (lf 11208417415) (lf 927843788759089210) (lf 11208417415) (lf 11208417415)) (node (lf 4362461225) (lf 8265006131814288850990) (lf 4362461225) (lf 4362461225)) (node (lf 64327135158293) (lf 8707691942095406694412) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664527069) (lf 1062950674377670712) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537312389) (lf 756690504405811228) (lf 10537312389) (lf 10537312389)) (node (lf 94300641436780481776877608) (lf 1008906378532192310) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 68725987057749) (lf 882786896731209748) (lf 68725987057749) (lf 68725987057749)) (node (lf 3522871) (lf 8117477228414757322822) (lf 3522871) (lf 3522871))) (node (node (lf 1269911) (lf 6715389554328785485864) (lf 1269911) (lf 1269911)) (node (lf 516155) (lf 828739301008310280) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 7453376408669798318116) (lf 15638241477) (lf 15638241477)) (lf 3219847)) (node (node (lf 1044936279962468516) (lf 9298275998224501112872) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928820162635) (lf 891820483057057800) (lf 59928820162635) (lf 59928820162635)) (node (lf 13577312605488510992464) (lf 8707746001783609655338) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 107213927055404))) (node (node (node (lf 13624369291) (lf 1008911880586788928) (lf 13624369291) (lf 13624369291)) (node (lf 1089973376418857106) (lf 1116992771199516724) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098999269653364932) (lf 8560172032700990390284) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1974465) (lf 7748542341442337062972) (lf 1974465) (lf 1974465))) (node (node (lf 12349259924) (lf 8855220867485170778140) (lf 12349259924) (lf 12349259924)) (node (lf 94905178124558541550665754) (lf 1008911876090331200) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053717661) (lf 6936723459416915230756) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293509) (lf 8707809069770579001418) (lf 3293509) (lf 3293509))) (node (node (lf 29140078370853) (lf 8264925063722461151272) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 828752495148040200) (lf 1613893) (lf 1613893)) (node (lf 8121098345) (lf 1044925280483475492) (lf 8121098345) (lf 8121098345)) (lf 783715955829489692)) (node (node (lf 8633913990596238000266) (lf 1080958476085526572) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939109294114897932) (lf 111056580591624) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528305913909) (lf 7305739413381651562546) (lf 66528305913909) (lf 66528305913909)) (lf 878307492130979886)))) (node (node (node (node (lf 1335431) (lf 113262784528436) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 1116987273641558060) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965261) (lf 6272631652368769122316) (lf 7583965261) (lf 7583965261)) (node (lf 13872496543863466164280) (lf 9002902918560800620594) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11745222795) (lf 1080980469741125716) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337380) (lf 123151745384500) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510288981) (lf 1062926485121859596) (lf 6510288981) (lf 6510288981)) (node (lf 3522845) (lf 8707755023276515573828) (lf 3522845) (lf 3522845))) (node (node (lf 8043618171440365453450) (lf 864776895462899740) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860077) (lf 1008919572671742028) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892581) (lf 801730899531415588) (lf 1892581) (lf 1892581)) (node (lf 3473755) (lf 1099005860212703320) (lf 3473755) (lf 3473755))) (node (node (lf 100617059360903) (lf 8855274917277769089064) (lf 100617059360903) (lf 100617059360903)) (node (lf 4765294601) (lf 846770192460890120) (lf 4765294601) (lf 4765294601)) (node (lf 62129722662989) (lf 891803991590617126) (lf 62129722662989) (lf 62129722662989)) (lf 92369915904040))) (node (node (node (lf 10000375941) (lf 107214598144054) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 9298276000423524368428) (lf 7449468971) (lf 7449468971)) (node (lf 120410953375891) (lf 7305676342096147333132) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329235005) (lf 8560172056890246201400) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12013723795) (lf 1080987068958376032) (lf 12013723795) (lf 12013723795)) (node (lf 100617260679318) (lf 1117012562409111604) (lf 100617260679318) (lf 100617260679318)) (node (lf 1810525) (lf 7305712375291212873748) (lf 1810525) (lf 1810525)) (node (lf 3260715) (lf 9002956971651933814852) (lf 3260715) (lf 3260715))) (node (node (lf 121508719730829) (lf 8265096193911231774748) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021037) (lf 8265105231896812109908) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315726437) (lf 8560136017098110894116) (lf 7315726437) (lf 7315726437)) (lf 3482023)) (node (node (lf 7046766629) (lf 7896161319033439420456) (lf 7046766629) (lf 7046766629)) (node (lf 7047159817) (lf 1098976173398310920) (lf 7047159817) (lf 7047159817)) (node (lf 139104127590573) (lf 9002839863767970807850) (lf 139104127590573) (lf 139104127590573)) (lf 1116999921246863400))) (node (node (node (lf 1188972292462395396) (lf 1008913531397734458) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7583670313) (lf 1008901980485681198) (lf 7583670313) (lf 7583670313)) (node (lf 48933972254741) (lf 7748479264659274694668) (lf 48933972254741) (lf 48933972254741)) (node (lf 1139544861982818492) (lf 7453367414664683094076) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1237015) (lf 9297915703657241051164) (lf 1237015) (lf 1237015)) (node (lf 136901614297257) (lf 864793388137316410) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057693) (lf 7453376399873705295892) (lf 68725987057693) (lf 68725987057693)) (node (lf 3506491) (lf 8560226107782356140102) (lf 3506491) (lf 3506491))) (node (node (lf 4362346525) (lf 7822194198753371848744) (lf 4362346525) (lf 4362346525)) (node (lf 4362575929) (lf 1044912086343319560) (lf 4362575929) (lf 4362575929)) (node (lf 15906676901) (lf 8707755005684329529380) (lf 15906676901) (lf 15906676901)) (lf 3441021)) (node (node (lf 32438747504683) (lf 8264925065921484406828) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336231399437) (lf 107758045659144) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145169) (lf 8707755008982864412714) (lf 16175145169) (lf 16175145169)) (lf 981879287706239020))) (node (node (node (lf 9887797121270128132100) (lf 1116998271643877440) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64325255864371) (lf 1008908577555300404) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 7748524300655548481548) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 7748569363040101335100) (lf 3187075) (lf 3187075))) (node (node (lf 1507476) (lf 85767007666204) (lf 1507476) (lf 1507476)) (node (lf 103916399583387) (lf 8265069192104676802624) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135030266232520860) (lf 8117315080136474017828) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3162443) (lf 1062960569982320714) (lf 3162443) (lf 3162443))) (node (node (lf 88255274414894044026257412) (lf 819747494782468136) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 909817289648668680) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132506789404841) (lf 8707854084876131860516) (lf 132506789404841) (lf 132506789404841)) (lf 837759151358033948)) (node (node (lf 4094009387) (lf 8264961094718503436332) (lf 4094009387) (lf 4094009387)) (node (lf 100949364644900102929465358) (lf 114355115524104) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676543674628493180980) (lf 9002839868166017318962) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 963865988708352046)))) (node (node (node (node (lf 1597579) (lf 119857706909748) (lf 1597579) (lf 1597579)) (node (lf 130303739125901) (lf 9298086849239174463532) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206735) (lf 7305649320498383061004) (lf 15101206735) (lf 15101206735)) (node (lf 16712114361) (lf 1098976173398622258) (lf 16712114361) (lf 16712114361))) (node (node (lf 14026924173) (lf 981902379597906006) (lf 14026924173) (lf 14026924173)) (node (lf 30239992635415) (lf 1008919572671742004) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 9003074034455920082956) (lf 1794139) (lf 1794139)) (node (lf 3178789) (lf 909834882774548548) (lf 3178789) (lf 3178789))) (node (node (lf 85837127537679366701088780) (lf 8855301932278463594524) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723839311925) (lf 1117009263874179148) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876131) (lf 6936804524210208047140) (lf 1876131) (lf 1876131)) (node (lf 3408225) (lf 9003074078436385194076) (lf 3408225) (lf 3408225))) (node (node (lf 8486285992611741450374) (lf 7896071247040891846696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047159879) (lf 93464394285064) (lf 7047159879) (lf 7047159879)) (node (lf 68726792429645) (lf 990883183661350950) (lf 68726792429645) (lf 68726792429645)) (lf 864783498371137576))) (node (node (node (lf 13221666949) (lf 1008913531129298998) (lf 13221666949) (lf 13221666949)) (node (lf 96218744414351) (lf 1080959575597154350) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206032956583854226) (lf 8707628891700623392780) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 14020088513050675216444) (lf 891813887195267128) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14161436819) (lf 1117024662070427760) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136309) (lf 1117024657037197364) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 9002812830075578630164) (lf 53332555816989) (lf 53332555816989)) (node (lf 3162419) (lf 1098986069003272260) (lf 3162419) (lf 3162419))) (node (node (lf 990895282651873420) (lf 8265123215508996046876) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472861) (lf 9298276022413756923988) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852630117) (lf 7453367401470543560740) (lf 7852630117) (lf 7852630117)) (lf 3252619)) (node (node (lf 7046766601) (lf 9298113868637915480104) (lf 7046766601) (lf 7046766601)) (node (lf 50033081294923) (lf 882808885621522440) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135039063399415980) (lf 8560136020396645777450) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 94568939159596))) (node (node (node (lf 5033517067) (lf 105564055633984) (lf 5033517067) (lf 5033517067)) (node (lf 1369155862459154472) (lf 8855392014166615818286) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 102762089264516544363790356) (lf 8707709956493916209164) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2072825) (lf 8560172059089269456956) (lf 2072825) (lf 2072825))) (node (node (lf 1499287) (lf 6862963500321660567580) (lf 1499287) (lf 1499287)) (node (lf 16711688377) (lf 9150449853951027707962) (lf 16711688377) (lf 16711688377)) (node (lf 123709890978005) (lf 7748542319452104507412) (lf 123709890978005) (lf 123709890978005)) (node (lf 3408193) (lf 1062958370959065158) (lf 3408193) (lf 3408193))) (node (node (lf 319523) (lf 9150359772062875484200) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 882786895388639240) (lf 1597507) (lf 1597507)) (node (lf 9003074085041038983332) (lf 8117477209723059650596) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359103)) (node (node (lf 102816082665643) (lf 837764092583641132) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928820162629) (lf 1098986069003108360) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852679219) (lf 9002956957358282653738) (lf 7852679219) (lf 7852679219)) (lf 1080958479508570156))) (node (node (node (lf 10537246853) (lf 117660831105100) (lf 10537246853) (lf 10537246853)) (node (lf 29140480991253) (lf 105558217064500) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215052822) (lf 9002902897670079692812) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3318163) (lf 1044938474623008828) (lf 3318163) (lf 3318163))) (node (node (lf 3959660571) (lf 981870486713958428) (lf 3959660571) (lf 3959660571)) (node (lf 103366643826842) (lf 9298113881832055013440) (lf 103366643826842) (lf 103366643826842)) (node (lf 778331) (lf 7231889378995314442276) (lf 778331) (lf 778331)) (node (lf 3440975) (lf 9003074068540780544074) (lf 3440975) (lf 3440975))) (node (node (lf 1026915284316102818) (lf 963862685005807656) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1630279) (lf 990882084149297160) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063144) (lf 6936741474914936373286) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 954870333855924252)) (node (node (lf 59926403964965) (lf 7822257251347178405932) (lf 59926403964965) (lf 59926403964965)) (node (lf 114363102478534) (lf 127550328864776) (lf 114363102478534) (lf 114363102478534)) (node (lf 9298276040563618513108) (lf 8560136024794692288562) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1008913530592428078))))) (node (node (node (node (node (lf 1106053) (lf 107214597963828) (lf 1106053) (lf 1106053)) (node (lf 7315234853) (lf 7600923344060025405484) (lf 7315234853) (lf 7315234853)) (node (lf 1712209) (lf 1098999263142838280) (lf 1712209) (lf 1712209)) (node (lf 1135043461982748884) (lf 882803389405626418) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5301723147) (lf 138551552344140) (lf 5301723147) (lf 5301723147)) (node (lf 31339638464533) (lf 1008911876090232884) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211594469526) (lf 8560199054298754662412) (lf 118211594469526) (lf 118211594469526)) (node (lf 3244301) (lf 9003002003250161090620) (lf 3244301) (lf 3244301))) (node (node (lf 10537361547) (lf 8264961085922410414108) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026797) (lf 9298140903429819285568) (lf 35738222026797) (lf 35738222026797)) (node (lf 106389051217826615441096736) (lf 8560054952304818077732) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3293523) (lf 1062964968028831826) (lf 3293523) (lf 3293523))) (node (node (lf 30239724216359) (lf 7084369471799921393704) (lf 30239724216359) (lf 30239724216359)) (node (lf 963883583311200390) (lf 828753594659684360) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742795) (lf 9002857875967457067046) (lf 7315742795) (lf 7315742795)) (lf 1080971123422527516))) (node (node (node (lf 2483101701) (lf 136350381572148) (lf 2483101701) (lf 2483101701)) (node (lf 846771849111306380) (lf 8265105209906579554348) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 50033618231379) (lf 8707601870102859120652) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389615723) (lf 846777890921480248) (lf 8389615723) (lf 8389615723))) (node (node (lf 1704076) (lf 1117010368419266646) (lf 1704076) (lf 1704076)) (node (lf 101717107957927) (lf 1135023662652096564) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 738671708655091732) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326245) (lf 936856480538820676) (lf 3326245) (lf 3326245))) (node (node (lf 86322065875085) (lf 981870486714155036) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570810925) (lf 1135026961187029068) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990891) (lf 9002839860469435924516) (lf 1990891) (lf 1990891)) (lf 3539297)) (node (node (lf 22542605918217) (lf 963862685006004264) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436383241) (lf 882803388063301640) (lf 5436383241) (lf 5436383241)) (node (lf 110016824868412175078228012) (lf 6789203553321033809962) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 963862690173468712))) (node (node (node (lf 4765048839) (lf 878307492936286266) (lf 4765048839) (lf 4765048839)) (node (lf 3154485289) (lf 864786791067549742) (lf 3154485289) (lf 3154485289)) (node (lf 48933972369429) (lf 7453313345080875483148) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980484317) (lf 945857082723811384) (lf 16980484317) (lf 16980484317))) (node (node (lf 10182981059645083369476) (lf 6715371533333206204444) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023605) (lf 8265006136212335362102) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398229021) (lf 9002857866071852417044) (lf 51133398229021) (lf 51133398229021)) (node (lf 3408183) (lf 9003056050843736145988) (lf 3408183) (lf 3408183))) (node (node (lf 221199) (lf 9298275991627431346204) (lf 221199) (lf 221199)) (node (lf 1135011022429847708) (lf 9298276037806919712880) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 6778560549) (lf 8560172045895129923620) (lf 6778560549) (lf 6778560549)) (lf 3506553)) (node (node (lf 101166412513444) (lf 9298167911833444024360) (lf 101166412513444) (lf 101166412513444)) (node (lf 1053955576127045770) (lf 1044938474622779400) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449731119) (lf 7748515309948968140842) (lf 7449731119) (lf 7449731119)) (lf 864785697394393132))) (node (node (node (lf 11476787339) (lf 963877535526600768) (lf 11476787339) (lf 11476787339)) (node (lf 133603213631667) (lf 864791188308672564) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510330671253) (lf 7748515293456293724172) (lf 121510330671253) (lf 121510330671253)) (node (lf 2040033) (lf 8117459208518689669180) (lf 2040033) (lf 2040033))) (node (node (lf 14429642887) (lf 7084333436405832597532) (lf 14429642887) (lf 14429642887)) (node (lf 32439015923739) (lf 927847081589702720) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766813) (lf 1098959680724205588) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178821) (lf 9003056051943247773766) (lf 3178821) (lf 3178821))) (node (node (lf 1400995) (lf 783718699239850024) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 747687700647411720) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 8707809048879858073636) (lf 15638257831) (lf 15638257831)) (lf 756694358065217564)) (node (node (lf 6862972516324592599178) (lf 963864884029063212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928551661581) (lf 1062958370958917640) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 9003056036550084984874) (lf 2007157) (lf 2007157)) (lf 819750800632234030)))) (node (node (node (node (lf 1597573) (lf 107215269134388) (lf 1597573) (lf 1597573)) (node (lf 59927477723173) (lf 9150449846254446313516) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510223439) (lf 7305577262904345001996) (lf 6510223439) (lf 6510223439)) (node (lf 2039929) (lf 891810588660383794) (lf 2039929) (lf 2039929))) (node (node (lf 1171591) (lf 963886881576763476) (lf 1171591) (lf 1171591)) (node (lf 64325524299797) (lf 116553870311476) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510288983) (lf 945832893468000268) (lf 6510288983) (lf 6510288983)) (node (lf 3391773) (lf 891820484265033796) (lf 3391773) (lf 3391773))) (node (node (lf 14698111123) (lf 8855274910680699322396) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 9150666030031676768320) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101305041) (lf 7231925407792333471780) (lf 15101305041) (lf 15101305041)) (node (lf 3490135) (lf 1044956066809086040) (lf 3490135) (lf 3490135))) (node (node (lf 96218610196615) (lf 7084387486198430908456) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436399685) (lf 91265370996744) (lf 5436399685) (lf 5436399685)) (node (lf 15906726059) (lf 882796792335859750) (lf 15906726059) (lf 15906726059)) (lf 1135014318951071772))) (node (node (node (lf 2483200005) (lf 138551552344116) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763625100) (lf 9150593961442522431532) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 133605092925651) (lf 8560036924712169029644) (lf 133605092925651) (lf 133605092925651)) (node (lf 2072701) (lf 7453367412465659838520) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 1117012567442522202) (lf 10403094675) (lf 10403094675)) (node (lf 101167352135846) (lf 1117010363385823284) (lf 101167352135846) (lf 101167352135846)) (node (lf 120960977617050) (lf 7748398204264028389396) (lf 120960977617050) (lf 120960977617050)) (node (lf 3309863) (lf 8117513256112264724548) (lf 3309863) (lf 3309863))) (node (node (lf 103914386137229) (lf 1134992876326453276) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557187741) (lf 1135039055815114828) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990819) (lf 7674692301558441803812) (lf 1990819) (lf 1990819)) (lf 3244397)) (node (node (lf 57727112241161) (lf 1116985074618302504) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047159889) (lf 990889780730806280) (lf 7047159889) (lf 7047159889)) (node (lf 139104127639725) (lf 7674674290458467172394) (lf 139104127639725) (lf 139104127639725)) (lf 1008913530189774888))) (node (node (node (lf 13355901063) (lf 954870335869190202) (lf 13355901063) (lf 13355901063)) (node (lf 7583686697) (lf 8855301942174068244526) (lf 7583686697) (lf 7583686697)) (node (lf 51133264076869) (lf 7231970430594467725324) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104664527037) (lf 1098979471933505592) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14295474325) (lf 8264898035527627112476) (lf 14295474325) (lf 14295474325)) (node (lf 106115288719529) (lf 1080963973643862070) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555767837) (lf 8117450179329202356244) (lf 53332555767837) (lf 53332555767837)) (node (lf 3277113) (lf 8707773038774536716358) (lf 3277113) (lf 3277113))) (node (node (lf 1269903) (lf 6862963506918730334248) (lf 1269903) (lf 1269903)) (node (lf 516151) (lf 846753699786227720) (lf 516151) (lf 516151)) (node (lf 15638241445) (lf 891802892078989348) (lf 15638241445) (lf 15638241445)) (lf 3375485)) (node (node (lf 127555698237606) (lf 783720896652492844) (lf 127555698237606) (lf 127555698237606)) (node (lf 44535388921869) (lf 909834881834975240) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177961) (lf 9002893906963499352106) (lf 16175177961) (lf 16175177961)) (lf 927836092177694764))) (node (node (node (lf 13624500363) (lf 1008913531800387648) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 864793387331960884) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 990909030104334484) (lf 8707745985290935238668) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1843393) (lf 8117477222917199183932) (lf 1843393) (lf 1843393))) (node (node (lf 1228948) (lf 9297942725255005323292) (lf 1228948) (lf 1228948)) (node (lf 94905178124558541550600218) (lf 1080969471202000960) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520916) (lf 7231871364596804927524) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3342661) (lf 9002956974950468698186) (lf 3342661) (lf 3342661))) (node (node (lf 88255274414894044227608610) (lf 8855220874082240544808) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5704884293) (lf 846766893925957640) (lf 5704884293) (lf 5704884293)) (node (lf 66528037642281) (lf 1062939679261392932) (lf 66528037642281) (lf 66528037642281)) (lf 89620667072540)) (node (node (lf 8633913991695749628042) (lf 1116987273641361452) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 990902974870536200) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 7748461271151486107698) (lf 68727329169461) (lf 68727329169461)) (lf 95668450983982)))) (node (node (node (node (lf 1597575) (lf 116559171977268) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 1135001672419475500) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192781) (lf 6789140486433576091660) (lf 62128917192781) (lf 62128917192781)) (node (lf 13872496543863466033208) (lf 9002956961756329164850) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11745222791) (lf 1080980471888609364) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 131948912148532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769429) (lf 1098955282677694476) (lf 66526963769429) (lf 66526963769429)) (node (lf 3359007) (lf 9002902928456405270596) (lf 3359007) (lf 3359007))) (node (node (lf 1286173) (lf 7822284264148849655836) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 1080977167783411788) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 8117369123332002562084) (lf 1925349) (lf 1925349)) (node (lf 3490139) (lf 1099008059235991640) (lf 3490139) (lf 3490139))) (node (node (lf 127005875298439) (lf 864783492532666408) (lf 127005875298439) (lf 127005875298439)) (node (lf 5973352519) (lf 882798990016725000) (lf 5973352519) (lf 5973352519)) (node (lf 68727060930637) (lf 8560181054193896308774) (lf 68727060930637) (lf 68727060930637)) (lf 107213658423336))) (node (node (node (lf 11074117765) (lf 954870335600754742) (lf 11074117765) (lf 11074117765)) (node (lf 3154436111) (lf 864786790262145070) (lf 3154436111) (lf 3154436111)) (node (lf 133605092909203) (lf 765688908372852748) (lf 133605092909203) (lf 133605092909203)) (node (lf 68726792364093) (lf 8707746009480191049784) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161207443) (lf 1117015863829921888) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 1080987063388209204) (lf 1515577) (lf 1515577)) (node (lf 53332555817045) (lf 7748434233061047418900) (lf 53332555817045) (lf 53332555817045)) (node (lf 3309867) (lf 990899676335767620) (lf 3309867) (lf 3309867))) (node (node (lf 846763051944411276) (lf 9150539909450900865052) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 139100906021021) (lf 9150548947436481200212) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852597349) (lf 8707709969688055742500) (lf 7852597349) (lf 7852597349)) (lf 3506545)) (node (node (lf 57727112224777) (lf 8265096200508301541416) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532535098593296452) (lf 882806686598234120) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 1135039063399416036) (lf 7231970447087142141994) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 1134999476013858856))) (node (node (node (lf 1138699) (lf 1080966176089964602) (lf 1138699) (lf 1138699)) (node (lf 7583834157) (lf 1080959575597350958) (lf 7583834157) (lf 7583834157)) (node (lf 64327403610133) (lf 846753701665669132) (lf 64327403610133) (lf 64327403610133)) (node (lf 1007735) (lf 7748515319844572790844) (lf 1007735) (lf 1007735))) (node (node (lf 5838921751) (lf 6420241642551826022428) (lf 5838921751) (lf 5838921751)) (node (lf 16711622839) (lf 7822284280641524072506) (lf 16711622839) (lf 16711622839)) (node (lf 51132995575837) (lf 891794095985967124) (lf 51132995575837) (lf 51132995575837)) (node (lf 3522875) (lf 945864779305205830) (lf 3522875) (lf 3522875))) (node (node (lf 6509830173) (lf 7895981175048344272936) (lf 6509830173) (lf 6509830173)) (node (lf 11806208975238779568160) (lf 1062926485121237000) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547845) (lf 9002902910864219226148) (lf 16443547845) (lf 16443547845)) (lf 3473789)) (node (node (lf 90068884532267570048622626) (lf 8855220876281263800364) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 59929625469003) (lf 990899676335603720) (lf 59929625469003) (lf 59929625469003)) (node (lf 132506990739664) (lf 9002902914162754109482) (lf 132506990739664) (lf 132506990739664)) (lf 981891932693938220))) (node (node (node (lf 81000834017453136196747268) (lf 1135012670153392192) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538661834789) (lf 1080966172666970164) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106587207) (lf 891789697939456012) (lf 48934106587207) (lf 48934106587207)) (node (lf 3252619) (lf 8117504244514963456060) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 927827290380206108) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 9150512907644345892928) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135028616763703452) (lf 8560036937906308562980) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3391821) (lf 8560280153176907939914) (lf 3391821) (lf 3391821))) (node (node (lf 95119098552453) (lf 837761893560385576) (lf 95119098552453) (lf 95119098552453)) (node (lf 116561454579844) (lf 936838887815544840) (lf 116561454579844) (lf 116561454579844)) (node (lf 132506789388457) (lf 9003001990056021557284) (lf 132506789388457) (lf 132506789388457)) (lf 864780749122306076)) (node (node (lf 3020251149) (lf 9150404810258172526636) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644900102929432590) (lf 1044949469739221000) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664576213) (lf 7231970451485188653106) (lf 139104664576213) (lf 139104664576213)) (lf 963877534318641198)))) (node (node (node (node (lf 1335443) (lf 123158389325876) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 7896161321232462676012) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948559) (lf 7748371178268217606156) (lf 16174948559) (lf 16174948559)) (node (lf 136905641238713) (lf 8560280139982768406578) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1163404) (lf 1008923975214694486) (lf 1163404) (lf 1163404)) (node (lf 65424633258023) (lf 1080977167783411764) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 6567779561946705330196) (lf 51133398278219) (lf 51133398278219)) (node (lf 3195173) (lf 8117477227315245695044) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663781805736280084) (lf 9150449837458353291292) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738221912093) (lf 1135023662652096588) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925351) (lf 7674674287159932289060) (lf 1925351) (lf 1925351)) (node (lf 3440993) (lf 9003074085033454960744) (lf 3440993) (lf 3440993))) (node (node (lf 8486322021408760414342) (lf 8265006128515753967656) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973270537) (lf 990885382684229640) (lf 5973270537) (lf 5973270537)) (node (lf 68726792233005) (lf 1044926379995103270) (lf 68726792233005) (lf 68726792233005)) (lf 92369916100648))) (node (node (node (lf 13221798021) (lf 1080963977066709046) (lf 13221798021) (lf 13221798021)) (node (lf 96218677297294) (lf 1116988373152989230) (lf 96218677297294) (lf 96218677297294)) (node (lf 8929206034056095482002) (lf 6936777489418304241676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 14020088513050138345532) (lf 909828285704781880) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7748434236364146507923) (lf 1135043458626453624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 1135039055815114804) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398294605) (lf 828743701202665492) (lf 51133398294605) (lf 51133398294605)) (node (lf 3375413) (lf 8560280149878373056580) (lf 3375413) (lf 3375413))) (node (node (lf 270363) (lf 9298140883638609985564) (lf 270363) (lf 270363)) (node (lf 139100905906333) (lf 9150593984532266614870) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693637) (lf 7674728330355460833316) (lf 7315693637) (lf 7315693637)) (lf 3375481)) (node (node (lf 101716168335525) (lf 8265105207707556298792) (lf 101716168335525) (lf 101716168335525)) (node (lf 99740291233316286277107722) (lf 891816085010481160) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1135037413930598572) (lf 8707709972986590625834) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 107213926858796))) (node (node (node (lf 9597722763) (lf 107215269232704) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 8855446057362144362542) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 9002857861673805905932) (lf 121510330785989) (lf 121510330785989)) (node (lf 2072817) (lf 8707746011679214305340) (lf 2072817) (lf 2072817))) (node (node (lf 1761431) (lf 7084324429206577840156) (lf 1761431) (lf 1761431)) (node (lf 16711622825) (lf 9298023806540972556346) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218715) (lf 945837291514511380) (lf 139103322218715) (lf 139103322218715)) (node (lf 3440961) (lf 1098987168514900038) (lf 3440961) (lf 3440961))) (node (node (lf 352291) (lf 9297933724652820332584) (lf 352291) (lf 352291)) (node (lf 565315) (lf 891794094777597960) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 8560199067492894195748) (lf 7047274567) (lf 7047274567)) (lf 3383707)) (node (node (lf 96218878664843) (lf 864785690750517292) (lf 96218878664843) (lf 96218878664843)) (node (lf 44535388872717) (lf 909835981346619400) (lf 44535388872717) (lf 44535388872717)) (node (lf 7718199347) (lf 1044928579018358826) (lf 7718199347) (lf 7718199347)) (lf 1116987276527599660))) (node (node (node (lf 11610988677) (lf 119859854393420) (lf 11610988677) (lf 11610988677)) (node (lf 64324987412517) (lf 927847081589604404) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430126278) (lf 7674755338759085572108) (lf 14430126278) (lf 14430126278)) (node (lf 3211529) (lf 1062952873400926268) (lf 3211529) (lf 3211529))) (node (node (lf 6107144219) (lf 1008892084880834588) (lf 6107144219) (lf 6107144219)) (node (lf 103366643761306) (lf 8265105220901695832128) (lf 103366643761306) (lf 103366643761306)) (node (lf 778327) (lf 7305676355290286866468) (lf 778327) (lf 778327)) (node (lf 3457359) (lf 990906273405534288) (lf 3457359) (lf 3457359))) (node (node (lf 8412490009117514285188) (lf 1008898681950601256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5839118407) (lf 1044925280483049480) (lf 5839118407) (lf 5839118407)) (node (lf 1080992019110461608) (lf 6936777503711955402790) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 963877533110681628)) (node (node (lf 59927477723179) (lf 8264979109117012951084) (lf 59927477723179) (lf 59927477723179)) (node (lf 936862535504150670) (lf 129749620555784) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1135043461982863588) (lf 9002857882564526833714) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1080959579020197934))))))
set_option maxRecDepth 524288 in
private def p24578 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ae27b1c1dd05f53d86223844b17a92b76189831f15b93d6e1b580b308753d5e1b5843a8d031c643404f5581ba0aca7a8c1650ace066a7a7c10902793d2e2c8806f03d93b6e2f5863c9c8302040514c3d987a30c40fc8c5c987b082c0fa8c3c993308247204c85990a3ae41d08e8e8d6308043584c85875a0e5476d4c6b990a3d2c63583d319313d2e6428f4b07a231ba7a5c3d7190b322464283e318c53d2679d86829dd7037c2414eab87b20f547604e4f829a03ba724c5e305f5391e0af805d03b539160b1821f030538fe29f83748d630f9c29f858906be057c02c802d03b61ac41ba46ed8e321bb2713c14d01e51a2e38c868a9be300dc0bd4d2182d2036c05a819f0a4209aa0c1c037030532fe2a8864f0bfd323601f817e8c0f15a43034c7f8186047a632cf3b0d39312602e81d88d7b1d2c35e418182c600ec0c042a1869e0a82374c0770dd11d362a7817e8e5f0d9c025809b07191c8e01b817e8deb01941e2468981c6008c0828152823b13ec285811d0d0f1c7433fc7530d1d19f606f80f28cf30244052417f82c605fa0cec165033919de03283c68c0f0594303455f8cee3aac2af8e988cef19dc1ea83d3191919de77583e718fd19d607f84a48abf0f6c1e98c648abb01941e444f78dc2117e392872288b300d40568022887b037416880f2877f18b408182ec86f300f41bc42118bca02f4135420f8122027a063c69f00ef1d3433f40578a66015c725854f0a9a3484719815b0066031c107807702e9083e02b8e4b0a9e34842a48f48818f1a9433e86ed041e031c713420f8d4a19f437686a30cf21cec35086770e5e015c725854d1c660d7c2a78d210066152c72785491c9a14cc319820f04220dd42d384590b0e38fa108c0571c96152c727854d1c661524726854f1a4214cc28d851707a615741f18e3f1c9211641e48f4f094e176c72340c780ae392c2a68e330a92393410883d31c7e15740638bb88423015c725854d1c66153c2a585491c9a0844624835f1a4200cc72785331e960dd465f8441006a04bc7ad80d2818f015c725854d1c66146c28b8395074e38f472283f9078d01de02b8e4b0a9e152c6908e4f0a3a1464148827f197e37c40588e2f04d5015e5dc8f551a4206dc7a880571c7e14cc2af85531c9a161c10381710d4219dc39780770b96168203bcbb91eaa34840db8f510a66157c2a98e4d040e05c435186790d121a8433b86870d3a19d437a80571c7e10f4727851b00ee312401c80c706ed01de3188e490c5e161c1b0805b07b6031c1df8077093a045c27b40c7888218c4724845f08ce391c65f80a90522031a2afc55f17713d565dc855b0abd3d4601480271eae38ca02bc0571772146c28b8f51078d3d4e0f880829ea33d441d98e449ea30fe41d08e3c9e9b3d64350445988b611642248cbf1c92391c0598f5280af2ee402b855f875a38ca02bcbb900ca3124012806f1b623d540af80570032004421e8e4f0a66146c28a855b0aa6348472681b70b1205c434e86a10cea19dc39486870e5e3d847228f631c923d4472383630bb6144c2af8f4d1c793d4628d851908be3d427b1c63107d2169a7b0c02507c201d27a9c51b0a3211042248f529ebf194c2de4f5d8b46144c396874b0e513d6e1af8f4b06ea32fc22480b31c8d1bae3758f598e7a1cba7abc55b1a413d3e14686330be91ac67a786b09e93081c726455d87a60f9c71f8065189110f62ab8e330a96392c1d68bb88423348410885930056393c0ad85330a3a14641af836d07ce157421e8f571e9205d46f88cbf051a02c41368e2705c60bc46d880590b12076c35886750dce1cb41ba85ef0b4d10f61f3835f0a66146c28c869d0d4a19d433e86f50dda0dd47a5844108b2112465f8e491c8e02cc21e849d094e38fc02d8587077d3d5e0b085330a9e152c6908e4f042209fc0ba4f55840207ec72685551a413d4e7238f51894e10f27a7c74b0dcd3d361fc83889e97150c018845b06e93d262a2829102e93d1e07484829e8b00e41bc4f418a9e05f22d4c5a9040e08145ab45a9969208345c045a586d23d02154c56703860aa4026819e8a2316a428885a49e8703ac0a94f418b2201bc1e340ad815e02b40a94e3782d238da799cf330d613cfe3a586f49e7b058c0c04f3b8e961ac279cc0df02a53cde2a68f2e9e6b156c2e04f338e961cb2798c54f0ab615547624f2f86ca0de2354c74b0d511ace39e86b28b83058c0c140e381c6039c01145bd8b82145c2de40e181ca0384011498d81b603640114987821612ba303c051033d1806368875f0e9d0b26058826a858b181c28c860085770aec16382b9058a263215dc2c915920aec4d142c9857a0b244c34f2b840e08140f98c3c9e4b35bc1068c209c8308340fb8dbe95af0c3456b4e378162178c1354e2f81ba03ca715ce2b1c820f9c7174e2b87b60f5471b4c5f87260eb41d48be282e3056c0b8426782ca148413381a0850b0a147928e2a987f30fc60c827f18bd3c967958d3904e637fa142cf25050a09c41418d1a9e5b042417e4f2b84ea0a246864f2986d60da41b28e611ce639ec74383d1093e21fa715cf251c553c9e05880230a5a09b2792cf2504f60a346854f259a4e09dc6fa4e2b9a3a37a413f8e2a882310642088b149e470124026815281e303740784ce1806a034a227c443089e3382790c15906ad) (q (ReplayFast.packedGroup 6 0x2af41528825882e2a62152cabd00620cd453c833b12063e2c15243ed81160fda152ca8b01fa0554181834f0e3a094433f8a3f02420244038809e80632b044818d2115720a944f78349006219b455e4031806203ee1258f7e80630c0c26a859902ae20a44128407069e1c74390867f0dee1cc4399863f0c8219642e68537153201cc1f680fb00620492152cd2115722a6420982a49e433c842eb42a59a420a9455e866d068a312451f8fad1f4e3eaa7d7c07f00f6008a7d6c407083e2a847d3c90315822ae426a8157069e1c6c37c8a990b8e022c1fa83f707760ef41bf8ab5155e044c25984b1085a13e27d2c15101d93e6e2478f3f86fe189630680d708f90a964818ac11a422ae454c84d502ae078418184170b2e0d3c38f871d0d921cc431f86570c5218ac55a8a7902260cb45458251147e07740488301047e097c0c2818d14da18941524d218cd63482790c225014d390604780a49a432af43378a8b06920d141288d208d2b165c26d80ff0c520ef431f8f9b0949189e31f85138d2a1d6a1e0c407081a3eaa0f0cf210cbe0f047d28ab91f4e2a2c0ac8ac11e42260c1818a9909a20d3c38e872704a6093439886e313de28fc1ab8e3f012206ec0d8834514f2090c28980810c56084c0ef81e10baa107c31f83c71abe0f6c612462581aa054a289c253049a27bc51f80911c81116e0a880ee87833e943b18ab88703101c7d640fb82ae13541a7871d0e621bdc33f871b0df201cc2cf875307da048409283eb0c82196431386290c4a051c07c80fb08b617cc39c8f3f0a2619cc1e0838107ed3eb62058fab95423ea604980a48ea713442cf8753069d3e9e3368f209f4b19ac7904fa38ace06727d0cab51f3f042c2584f9d8ad20e2a7cdc6d90eb13e6632784729f2f033c09c4f95822612c2790cabd13063c844c18abd15322b042cb830304aa096412789ef151628fc0488339065a240c53c84db01fa18ac31f874f0da20bbc0e982429f271a1c0904f918122090a7c7c4f7069d3e3607e81209f17134c54c4f7f8cf228fa793c1210d0e0d3a790c25904aa2a2c19d89ee9d57083c51f4e3f849a348651f8c4981222d060ee82428ec7104c54c4761843e37c23afc62909451d7606780ee8ea718fc35cc7310e391a6635c86988ea300ec2a78f3c8e9715242be472982961ca23a2c62909f91cf605e85e504d91cee003801301a51cd639886408e4b05947bf411d82ae047238cc44d16811c5e0b48f268dcb0f6c755467581ba34821afc35f1c7d142e2c58c4889fb13f433a41d782be075a0edc15f03b507660af81d887830d841e0434f89f6142a151c34f0545062e0ae818a831305740c442a5869e0a92175c34d05d505ce0ad817282df056c0b7417582b605d2131c16104c510a61a58f2086af0d2c1ab437586be0dd21b1c3630851128627e84a0894b13f425243f58a020fd234bc6e50d2d1b8e37286e28daf1b9436b46cd8dca1b320a5c72502951a4e39286928e031c9438046d98e4a1c5a353c6d90d4d001638c80048e0f1c6438347338e6a1cca37fc7350dfd1bce39a86f28e131d1438446c38e8a1b0a386c7450e191cc63a987508e271d4c38946f78ea61bda360c7530d811a6e3af869a8cf71d7c33d47118ebe1c42385c75f0e151be63af86f88da31d7c36846c58ebe1b12395c7310e751b3e39886ce8d771cf435d45138e96144a339c74b0ce51c163a587048cb71d8c32d47298ec2196a34dc75d0cb5144e39485128d331cac289414b8d32052a34bc69b029519ee34b814a800b19ec00246738ce60012347c15709f6142c38e87530d1e03f408f87510c5618f438d875f0da20a04176c34d05d90bbe1a682ee894713f4251447d89fe11f21f9c50107e50fde28083f688231054208442b86c610aa282c4fb0a09141e27d8506889f11542274f8982b2115a0c1c163030537c60b18df09c8f162c72346f586d21bd22aec3690ab90efe1a683be9e83058c7a0467786d219da1bcc36506f13d161b28f4482f7058c0bd417d82c605f20f3c16703cd07ae0b381ea83d3059c0f4437786ca0dda1bdc36506f50f161b483c4859305a4164419f82ca067a0cdc165033506860b281a083db059c0f6426982d209a2135c16904d510fe1b5843e88730dac21c419982ca06621c5c367071509be0b4826e84db05a413641ef82ce07ba1c4c36707110e161b38384870f0d9c1c343c786d20f1a1e4c36907910e361b3838c9f0f0b5c1584f678aaa3d9a7a5c1671e953e162ac8180842305a41084f3780723cda154c16505513e0e2a585fe9f030294024c04903393dfe12181989efb03bc7bdc151013d3de606f80ee8e1f1c9438746c98e8a1b227bbc109026d0e3602885690719337e04b809500453336007851b02fd1426291801703390ac606e82b088af13ec284444d889a111422b84531995113666f844d0892333266fccdf08b63ab221dc36b08753dd604882449ee7055418480fd023d0446088808d02a53dc60ab8727023e1a5637286948a1b13ec2864f6f8ace16027b6c0dd05593dae38f87438e8a1d0a7b4c4fb02ae133c2844c8b87a60f9c6454c8d8ab632325a0ccd31d7a111c75a443b8bca10ea500c36b06ca11c2488ca01123e244418388e2887702f421d4add8986133c5a04a0195ba283c1848a009ecf00dc111817e9ecb053407646b98db2) (ReplayFast.packedGroup 6 0x325273bc5990c81121e07484869ceb31ac3728e9f07ce3be271fc0bb016e054a697cef5192a0f5475d4ac18b36165c51a493f89a2134c25c893e957b10142114ab989a2134c2658938956b001c0088082955f04240a94aa584ce3f62377c0d70ddd189e03185858b1e07aa177c0fd0c5a12f417786270241160e2c185150b092a8604b819504892a6606580d100452a2e216848294f315442ff4a6d819e04ea51fc6290c7d27be313811e93071bfc39043bf84c20efa481c0b104d120ae36883be904f03a424247638d7218f2393c36b06d212b2381c09b04891bbe30682a0867b0cf437e46978d2e1c0a0f1c2cf03c51a3e28981208c4f1a4c36a459d81fa18ac31381208783135434742a5831a09020f1c18d048a054415941e1865a3e820e9c09b048500c60e98abd03c21d8c01841d380620f0454c41758d72115a07dc14f014900c60e9803101f62a2c53680811f2d03ee0e9866d02ea2af407d89ee82eb00c40408a6c806300c437780310cc62a9207cc98d01e500c648181d300622b0454c80f913de0cac2cf8e790b7a19b43938a8a81f3240c560803101f20c8c18b8a8b14f219b41ad8fa1157a3f1451f40f992062b0454c8aaf157a07844818ac115322abc55e82a5151600c40e984db1cee07c4550882b104e140c1a784f909ea1c74220849d0cfe29b40388121024a3ef407b80f914f238fc4c182ff042a08740f18d2f1cf2175c017859d0aee15d40ba85310d3a17642188705085639d2557c2a5154b2a2c0e982511efd0a9655084db03a600c4337866d14da2ae455e8071069e165c38e8e790cfe087409080f701fa0a92550c15702aa3f02536c1d3014d1c26389871c8d13048422ec6930dc10a9617f8a7883a720ac41382a50842107c55c8aa10cda2a2c0ac81d313de09241298a3f13060244122818f031a29b422e89030e1201e403e8689155e3e6c247870b0e361432384c2a50cda2a2c0e989ef04923aaa22ec2a50cda2a2c0e989ef049228fc048824504a6260c0c68a6d08422ae40ac841f15422a642698073063e0d3c38f871d0e1a19fc7cd8fbf0241074e0e980811d560a942108ab9006219b454581591532074c7e7834f0e361be438f87090102107c55085c701163f5c7e583f5156a0eec08584e5026e2a94060849506de117421284b283a70a942108ab90cda2a2c0ac8a991206134c1a7871b0da23eb451f80911892090c53c81d301fa0c24177862b1f993eb61528421157219b454581591532240c269834f0e3a1cc433f871b0df2107c55085c701160fd4481866d15163eb41918fcc9f5b19b4545865f08422ae454c890309a605645608fad14f23ef431583db0c7d0a967f08a8b157a095c12889ef147e209448181551fc22a2c55e8251147e095c4f78fb115320a947d9890315162af41288a3f04ae27bc7f38fe5061218ac26d863f0a263f6a7f3cabd0b2e3f963308ac09fc319bc7d8cabd1f622a2c12b825113de28fc0488fe112063f8e040809e9fc32af47d88a8b04a228fc12b89ef1572056454c84d3069e1c7433f820f1fb701c47de8fb3989229e27d8cab9157a00c41ad8fb102ae240c16c8983049e09547d94fb180620d6c55e8fb11fb627ba7efc07d0d113ec655e8ab915323f844818fdf1f613f863318ac109a20d3c38d86d11fbe28fc0488c49048629e419cc1d301fa0ce27efc03106b63f161278fc4820b041408380229fbb037c2424fdb84aa3f1219cc31706713f66155826a9faf00c47a7813d14f203dc0858ab51f9634847eac7130df53f4e08482fe9fa3393c09b4fcf89a23f3632f8ac09f970ef47e4c5c707e93f1e01d85c09f8b0b644c14fc38dc2117c2864fc1951619bc55c4fbd81fa0c240904fb989aa0d3a7d0c1dd05fe053c5a0438181fa0ce631582ee80630ce40f08a99070200c20f0c66b157100c67dc8a8b03c200c47cbc9ef0e4f19e41248a3e806307840188081014d078619c81e10062108420f8ab915423ee4545872715820cdc19f8a7913de092451f8091048a090c0c681d31e963ef47cb8fc10c5a3e827cbc03106721c9c5608fb91516108455c8a99067e27bc1248a3f1f7a0cdc04882431e9605641a7850d09723e5c55a812d09613f0653683030e3e1c6c38686d11f360bbc7dfcaaf01ee3ce27dec0911f751c9e19c842115723ee454581591532107c01883030c5e1c9c4f783430ea609240848629147e2ad404882430b4a12c47ddc135013d1c9e181833908422ae47dc8a8b02b22a64268834f0e4e1b8c21482b7006220ac4138081013e3e2c046808f1f553ee633683389f6f1cc436e4fb5931a03b27d5c0cd0192008a19cc031157a0ce47d54fb393de3ec651f88258102083a19cc66f06710cf6386847c86732af40188ab9104a0ce419e833f1516095c4f74f978062125455280cf1c9e3e5a19ccac115722af40188a9906723eae5458257054a02044f743398b2e134401881e106060ce419789ef14f218ac3a9863f027e1d3c36882d905de075407a8a3f025e083a152ca8b04a23aaa018c031054a198455c4fa780720dda152c76305493c9e15b80f4854b00c415286ef8cbe2af2152c90302ae0a944f780310606095c545833114f203f454c84d300e63c9a353c6a70ddd0a96018865f05493e2e7d2809e9a4318b41de84a4905301fc05342a5854a2ae43308030854b))) (q (ReplayFast.packedGroup 6 0x6a45b35089a11235e2613d0d1184d32966ab8ca50502344286ec73d0569306e1068c1aa1b7182c84f4a4f949e095c125825512c935d608983009abb35746b08d4907a235d2527ca4f134209244b750d980a2067286bcb67035a2dfa679cb7b035633ca86acd6f03f2341285dd0d5217607e468383a119fd309e68481f7184d42b604a90aca1ab2e04869c1f916d1434610681f91829433e5ac8b829a0335940fc8d008c330d5c803861898bf2ff462f8bd4a19b053c12250cb97d2302c1c98bdca1930bcc1364a4f84a6091c52750c797fe3c4c1d68ebaa18b317c5ed50c38bd6185a860c2a902a542d685a89f70572283a85fc2d905ba160a7f7cfef217e2dc41c88b72a17f0e7c1d58d3a9f8705647e150bd80c204b404150bb9af242dc5c04fef96f6350c1ca8d4e9e933d247f750b98e7e1d2436286e3054605041ab50b78742355285ac2bd058e27ca859c9f10b2e2782858c159213d42be0ab909ea15b018c11f49d186fe11f24a4c9d104a209644a449d192a2093c4e850ab8ae6256a854c15909363f0a853cf3b0a153e261d083ad1d2913de7c484f708513f0e7e18428a14b13141de8ef8a14737c410750a18126027a84fc49b2097412c286509d8c1618626aecd5d1a8a0f5c69e4d5d87a60f8c6ae509b9a522dbc84cc3ab1a6142468488d48a12f024411f50958e421ccc2e65093970242461d58d6ea11f0f5477d508d972a0eb46db508ba1162c3c1248a62a117095c1258a509407422c18e83051405422e4fd831114213bf60a7809e993b3b2477e83d5193942266a483ad170141164ad89ad0b3e272a800d0010416082461350019832083469b4e79807605ea629cc53041a39e27bfc06b03d5069e01381a68d331504800436186c21a62375c3d30dd52a960268aa49e4b3dfc79243c186220f027e5c02d208934860458fca8403040c690405984020162817c0dd205d403e019900e9f2f0c5c7cb4fb982ae3ee2285c15f0a15189e10e86268807024c2015087a10e09241268790a10f1e7412387c697770d0c1a48109060107662ad8e4483772eec0d881bb16fd016602c858903b10f2625383c8a10b09140f350838076420609980d2a0ff02b4069507789ca41da150c60b054141f60e3854f039d41ee031805f048541e61a7898307ed41de21689869dab148c28d857a8737013c1c3438f871e0e9c1cd8e8e871f2f8c1c78bd49d27012c0a94e2383722eea674cce9197209dc6534ce9851609e468a4be5811e054a1ccce93073233a41d08e2287333a4c5f28bd107322f62749ced519d23a4c7114ed597ca2f32749cce907663a32711ce931d5133a61d38ed499b733a413f827d19b533a665a82911c2932ee6748e23052232ea674c27f04fa33a283ace9704fe380276ac3ad072a3b52749c3b307363a4a5f2cbe517ee0e4c5f04be5874a0e3c5f24d97875a0e546cb41a7834e3fa67f48054a0e7024c0a95071a0e20f8c1e98e6ea0e3396c1eb8e54a0df2dec5d68277178541b6182830911fd41ae1308296a0d337c40e28fdb0bad419e03181ec9f173e2c03e80791f6941960ab811ea0c7055c090464f8c9e0d22830c5e1087d417e2f185fe98cb3194723505d8162034a82dc5270a3216fa82cc15f03ea08cc285505780c607aa670c12f19c141562a98f44a0a704bc1a4425d84660972828c58f03d91a5e3288604893f1a5c1fa442b893e10aa827c5e3209b02c4136504b9ed61862824c2d301e53fe628a8ff8a08f2a5447a84bd152541161ea83748113149c21f4087810e022433950438ab2060a7dfc0331f7e0dd2820cf45013d40fe0a0850ca07b056431484bb063a3f147db863ca077001c28a8f2ea07315540c04439816610e281bc221206b15547e3503382260bfa375c5870a7e1baa0e4c16502c607227cec0511f3940c67b58616a05f0b4c1594b5b83e216fa0c4c04703112d665ad827f05022d625adcb5b05222daa816c5d10b6e147c3108ffca05715941c450298b1e086c2df50278b1e16ea812c58d078d408e2c883c8a043042c259501f8e0e1ada80ec3a11a9d406e1d08edca0330a9c0cf50178742307280ac05b07b601d2809c0df0901404628b851507f20e2400883c6a01f00ac0138b5084bb062412e86bb0d55403601a80d3201700640415009834a05c2215c0ab0bbe10aa001c00304c5401e3718748a00b1aa40c450038b12168a375c3750dd6168a7fec5491ff940060b78f4d9e9a168a7ffc12f01053ff62e8857a8d33162c34c8e469ff73cec0ed4ff98a3e16fa7fbc00702fd3fd628f85b69fe7149c2ff4ff180c607ba7f7c05900e93fb62c8806f03dd3fae28f83c69fd3031c0b84fe78ad201440d04fe58b1a15727f0c22901053f6e2aa8223030529ee1848a7a9fb323cc478830b12093f5e03181e69f9f15941c54fcd8bbe02ac1b14fc98ab23cf2201c41f08053f1618e83569f830d34315869a9f7f1a9c0b84fbd8c5618fa7d9c5571e893ec60458fc89f5b117c36c834f027e12923b1c4bb0c52055c7dc83290ec53e8608984ae9f37023404780229f2f03f431582ec9f270cd417f4d2389720ef42058ee887030cac0ea83808c831ae4320459d862e16725ddcbbb037a06cc6914bbb977606d45b6445980c6059c22c44579f26115a177c15705dd3dfe106820718493c966bc820519353aae7928207040a) (q (ReplayFast.packedGroup 6 0x1b5c0a2c2a1028a0bb21f2cc6b1cea1b941f483e51d451cd626d87348c37401c30d5163a00e430a8b0c16702c6089a0c5c04703150ce63688338a2bf165c7de515d861e0c444904f01a2923c02575caeb15e5456e0ac850c8b6b16d4298474182b21d02825c6090922412a8acc60b0582186232bc40f0cad3f062f58fc0a2af0e0c0295155872a3b7a8a9c0b308d93946191868e9c6b0e4c62f417589aa05d2571ce5118960f9c71a4adb92362b6418b8b0c92172b6c497830b12152b6e7c7830915c5178e2f1826a87ff024c1ff490f921e2a2456d830f123945460478052a29f3adc5fd83951db1453609f8bfe99cb33946b6514b9d7a09fc7035149a2920ea41da8bbca29339741d58bc6a0db0ca45894f019cfa39641d68bc29da741cc2114bf5871e3b4c5fa4ea797ea3a9c1d68f0081cb023c072805295cb218c204885e92270c1418d831d122529d68368ae5121a0ca453a45e58bc617928a3c16702c608aa8a1d141228622e28a0c49b228145162499141113e126454c8b34914b123c4525143891e229a8a0c493114144fe11682fd03dd29de0588a76a177123c5804ad38c122b4a397c1570e5d29de53b8f9a88bb136c2648b228237055418d912d08ba046a4a3c31b063a251a81fc15506361a248964a778a5a09aa487c90f12020c2453b490f86360c1448748ef86360c744774eab86020d126f2c5ef19391c367618f1b07263b8a37ec37f07ee1bf437c870d0e3640fc4e8405f80c2017c0a94dd98b523c941da8eaa88fb02e417982688097012c1c441498c120dfc0a4847c9bab37645c04ba3a17607cc1038de51baa0e845d1513d813e44ee04889489383271424789c09ee3125c7b85139840e36fa89bc127010544d60a880f2a26709b415a45e188de11cc2f085fe9ac70dac1b2846c8bcb179423846d590de217c20588628c030eb45a9438189aa0e0430086d5041a1a4c6b1460186560e043008fbc8a2718a426480ff0a252bae2648aeaa26316642cd8a9a993307e467d4c3d993230f2897c4d30239260e207837f0a1a260c1f651018116103c06b504981ba4122818d101037a40c2896c15506360d5a895c16502c6071a894c1b3171d144e08f85131db5237646e88d90612277246ec31b060a23727bfc2fb1efe0bf2893cf8f11b544960a880a481470544051442f885e120a87ac4d921e9448e06d81a1038d448606d80f298ff03f41878c7ea23f3dac30d4fc19f8218ac18b874f0c7927be7cb831701fa27ba88ec9df04a2273a88dc5e708e14466007801d0105445e19488dea22b0dac1b3847e8bcb05a41b585e50a611f6e3ec87db0a61444e160909ca2230374887c2d701e54436163894aa2170a3c6b8510985023452883d107145e123c51451078936124c5135105a20a124c2458a22a20b287c24c8a28a207354c1ca8d46a15715b485551019e5640c2711c16702ca425a6b2c42f1dd506ee71181ba9a03359468050ff89a2281230bc5eb0c2d3dc62f684cb1ee11d06268831d19491b06130860b052a1b043a08614a1fb182c84e8261213e1cfc0a086c5054143ee2688504937b167c32047438bda17ac4de471f8cd6256232bc60b215d185e282871f0e3a1d0c39886170cae3b6a831d0630a0d019e03381eaa1f3260c69050d5a1aa43e41248247134943e6529825312e543564ec895f049a2842598cb310bda2a6a7eac2011faa34824f4cd2113d135961038d649bc3378486a433d8116035e06b833ca1ef18a407f90f58c7a43ce289811e9bb717bc0184d659bb607cc6b250f1a1e6091c87850f3949a094c4b6417582ea3ef2875c7430e6243aa7d6c3bd0c5228fe51f8fad0eb143ae2f590eaa1e309244cf433d86fe183419e50efa1de094c1238a50a1df25c412489a2a1db209c4ce4de183e6081c6f050cf80ce027a818cb7b036a2ff27dccd971b213e7e0da81a517253dc681885049e5706cc6b64cf7837a06ac0d98cf69bb307cc5d14c279e56309a273c4e71f3d37166ec83ad1b8935ee07482b48c8317ac3204d19990a317c1d081248d730c9435c464189aa3ee419486408d7317ac35c4cbb9ee20d3a642ccbb190a34646bd50638d0e418a092c125219d43ae31d86570c2d346614082911a3143a65bf827f17610cf619e83f69843080c1048c209f1f135419184f69f1b351c0d98bd89ac7055c1898f8c99b712c4255810f1ead32a618f8900994b3e3c2144c85997632a262fccdb1949275e6e581f31a8d05260a483f692b7321462f494992b6293c4a48a0d049a275a69fc3ad074234ea5bbcb771a7e0eb46b150e7881e3f0a872c03306e9438e17b81529c5742542864c4d873a3a5239ac7350db9311e7158c4d18860f4c6234ed39da60e54753435f87a60d7a853d0a702e130ee07482b2986b2d2c61a83a1187543860198172a00b401434e50df993631bc1c98c7aa193326c5ab83a118f5429e853869c8313158c0c442a38d8a0a8a672cce504fa386a863c0b9219139de0aa832306ad373638986dc92b7293c4a4895a96b304fc5ac90c697cf2e8c6e683ad1bc91a3e07f868f147d2d9609f8bff16b32f9c1c88bda827f04fc74a839f1d7504fe1ca83ab1db904960b58b5916ca09f45da4123824604fc09246b989aa3ee435c8e768e5f13547dc868702490e361c6872f047d43460fc8cf896cf01340cf41a98372) (ReplayFast.packedGroup 6 0x25227a4c5151fe932e66738ca704fe32e2155c2ab21c5325e2c78f908a771c0c29d49898a2e3fca29dc5a5048114d629d89891a9214d46a34adf86522b7a631c65118c5323e5a38c8f0892325a6cdc1f10b8101667a480589abf45bc525824f15f533be6af8cef035a351a6afc1b5034a3642678ccf1036a06946cd4cf19abe06b46785197835a3092576caed09222ba2034c09300d146562eb865f0b7d464e83d808285cb085482b41db8b6608a2001c2e50006076a200c093083e10028c8ca8514fe051e2068146a31f163c10e906685870b0c533518d81ba2d9a8c5c303040640020b5c16b1a9510662b684188b4327bc2d04feb85a63f9a6ffc5210a3215ea663c00700123fac1c44cb184fe0a341488cb0997b32f413e828b1bfd32f6663827719793cce0c682448b3b0b641ad433989b6167487e85930d1a0ce411445a783fe169c7998e46a1fb03f418b81208d1f13243474fd9a292256a484c3d107ae3aea384cfd91226457448446838d063cec02cc23300b1135e29085190b0112b626b8c7e87eb14642db4143877a18b408182010e121c540a186ff07e90f2623983c908e110ce08784330959106624d841921f941e625c83bd0e130d3c38484a4a0d341a4053474b96121d2a598c5c320f100be188802e963b2c746ed8b30a1d7217c42e8022966714ac28e85be87bb0f744cb8a47049e2bba1eec3dd166626b284fc5250a3a15ea835c167184e1f2a669cfff228d120e88a848302a602cc7cd416b82d6328c706827d19a53c7e29f85390a863c7a5a3c44308a63242560cac11466167c5a3457d8a3e145c2be410182023a3a802c5250a3a15f27ffc52b0a3a16da58fc5290a3616da369c51f0a2e15ea14bc2c7063a17ac14b46bf804e015219ec5c706790a8e24d85730586061c84e909f0e7e0504151468b92462c7c26a8b1a88a300ec3a642ed8ab600fc79742eb806a3ffa14ac417069d051616383570dbe43ac36e41019dbe112476b40c5a00a05c2017c2bd04c2182c31585eb028a1afc39f874f20d60a5486186150c7a18ec228853523161b4c7cb82ed05d604040fe8573005e05c4352868b0189462e2f5862b04c20af40a286bf20d6030436482a101aa03ba0a2c6c50da2051222bc15708ad46262b2838480d301a41e351878a9615ea7dbc63d1f6e0d5a8c2c11305f9400e39690028b1b0da42a8858ca307053c2595181822612ca01ec03d06f516362c68530a2ff147c2dd41d78b12075a8bec2170b0940262a39008a2f700fc79a51799e82153c7e381c501e932960ac8ca4a2ef108433c502380de408a8bac41f01220914881c05122ed32ce79181a09947328c148827f1965370e6e18dcb07422e5a69fd1751a7e440a8bbc569071145d65bf8b7107262dca651cca30502343a8b2c51f0a2e16028aacbad17520e445d350dda1ba226c45f85ed105d43766ed88990bd62062860d0c104894366008809520c3067c1224ddb8bd2376a816c4db098a23f258ecb1f151e17ac58e4fa98aa63cba786c567033d3c2e0e18f6e98c7156430245b58a9215ea2d7c5af0b692ca616b8f549377107c7d447438e8626ea56bce4f027129ce75e9155180128267ce8244820f03340648cdf02a6041c7d549bb806226ec2f789cc898311cc830846e884f13042138f0a93fb282453989e5060a27f2539c319060e29ca504ca0915ae2a0258bc48b11312746304849313a12c2628a851f0b710fa60b480d901ba0fa24dcc9bb0ada26e239bc03d06ed03a607488271e8e157c86e4147877a170c2cb84c50c52173439b86d90e0212940a383f49197230c468825111952b6e78a83a11dbd263e46589a5062e263a53aca7515b52c1648d8b0d09922c12568cb091e192a9605a8aa49313151c8b243ed8b8e0fb22afc56921b1127e19b8f2c8823140424f43e18a9240b21efc98907c20f7c57843e1857e0b2c56843df85862b0a1eec25904a2259a1e7c55f079b0f3c1ee83e1079a318a1e7c411079e0f7c751441198de0f2c644440996521044204840f162d338e38c844d08aa110c67151738a9216ea594c41108122ca2599c24d14ad1026208841308122cca254c06d095204528b8c55502fd45be126825914b945b67bd82b296172bfc2498b0a926b24d424c894096132c24126825914bd42560538ed39dfa3dec7694f0d9e1a267a621d095069d26264d789970582262256ccf7b01e524364868ad8969b2d341d68c42a2d705640ab88caa1af0eb41ca8ee6967715cc2b88b3a9f3f111c2288f0a99ef33dc7cf90d6933725ac4cd8251137145a612782590fd5459e16582c313e5459629f85391af114ee29d85410a8e3b12805c00b201525a61248968a1e71124375506589261264447506389a63c5e0ab906296132c241278a4c9e1b270c128896c9e0f449407d80a520e6012a6e2c043034d27064e08493093626fa635c5730ae22cb25cdcc6b172e2e841d28b9a98d737141d98c6a9d933c1c75d8ec9088a3aca783cf070886114c7864f079e2e11247834ad992362b641898a0a963312f458c505f82aa4562803c00d0036020a73ac0ff097a4192635c3a71b952436635890d060e2382635c31f061227fa05ec0bd08e11cd60ee833504511b9628c826c8daf43cc31f46cd863a1cd4896465b8aa2417a1f4c26b0a5a26321a6c34d0c160af4130865b0d9a)))) (q (q (ReplayFast.packedGroup 6 0x21e43bc844910de1b541e041e18a5a008410081e104da024400b85230fae4184048859d013e08647c844ad85a21f5c178835a87d7378c737878e8287198c0a14201a232083a0a1c01d0a520da41b58201028621ac8c083eb10e63e442d981ec87d7050c4358e5b10be0da41b584e310ca12d48c0884703c61de4330886f02ae0a5438e867f095a203a0a1c1e30ef2198443781570402112443184bd081e225c283871d0dee0fac0a1887287d7164c2d9885f0f920ef403983ea82871124431885f077a198436a820109be194c0f1877910de12f40ab8593012214b4010851b0a52003c2e485c3052a16ec0a1871d108e1bdc0ee8f6307d608fc1358071031a3cf411344df83c61de4330886f040211244318021002e0074007840f0fa212f40ab88970a0e1c6c388859306ca0d9c1b48e9f1d9a3ba427e83930cb23bdc71585d110e508060f187790892218c100885f09be21ac1de84c70b3213a4432873590be218c1b2836706d20dac6b1459986ca0d9c1b48e9f1d9a0e545f744df89be396a100c36906ca217c00e800f03c6080404183cf08920aae32f84228403008400b801d001e43ac43781e30ef2134c0ab82ab108e1124431840b112e141c38e867f0e361c44100886b1cb6138c4328c7f101d0aae048852d0042146c00781dd066a1cd411f82fb1e7a063413541e3904a11240f188630122146c00e852906d20dac3e48a3f055621e42cc8f911e6645dc0f6885f0b7e333443786d52302167c3f984d110d60c0c7d642ab812228fc00e85291eea3e440f682ab093d28fe0f187c90892218c28d801d0a520d941b3836906d63e440f6885f230221ac1de8a3f10f216fc2cf8ecf1d460e545f94a3f803a14a47c881ed0a5a0084135849e8b3328fc0f187c90892218c28d852910e6166442f85bb0b360da4273886b0f92217c1de8e7106d2146c10482031912060c6b0459983c621cc51f851b0a5221e42dc81e30892218c3e4859906ca0d9c1b4836b1d220c54423918110d6217c1de81471d9e0e4c7514e91803a14a41b48e711d7e11240f188630042005c00e800f06d20dac8c087d110d51fce3e4801d0a520da41b587f31a6e39c40f98e911b7d1fce1b4836b04060c546b087f3108d3a460f687f3a3021fcc4354a3f8606078c3e4844910c60074294836906d63e440f69181066e21ac43c86291d2245dc42f886f0daa167c26283bd147d3a460f188790f92112443180910a3614a443985b90b323eec1b490a510bd32f61b2836907ca217a0f1c52d00420074294882503c609ac65e41e3904a007429481e31d220cbc75fc1ed1f213a46048801d104a091400b85290a460d6c80c8cbd9f2207b4658c32f1e592f2e6588cbc974b2f2c5d2827f16dd1f5e16882b08f8b0da41b580ff01fa1f5c8c087c49cdf22ec25e88b09cb70da41b584aa9bc7378c26484d51155378e3c184bb0f01358e1b78e8b06fe404c4334d158622203a62cc10b10d5225e1b5848f1dd6219a448c0c30bde43d2444c1dd044d1386270810a906f0c5c7de47f38042005c00e800f0fa30ef4875477d8bf2358a25fc59721d512064238629230221aa224c36706d20a1209dc66b0276120426584bf0cbe1df41b2836b08911df6296851b0c091c9e1b38369080911267828eb708923c42265c36b092a122c77588a0897f042c26588ab097e2202265c10b099612dc43f44818cd604ec3c1848109961dea240c783092a0d9475b836f0ef5042e0858726836f3afc5eb83a11d2104ee3be813b112619ac09d88930902198458f836506d20f9443d413b890204ec08588910212213c316814f01ee0d941b383690fe61f4443d83e5106e21940ac81b7113616cc44b841720f2101444441b7861606da41bc66d0cc62c7a3f9c4810276042400e852903e207b43f988650cda20da3f9c2491f221fca41bc51b0a520d941b4919910f5120609d8109029e0074294848110ca02043e881ed0492090c3f944818902224c09d810b1122042428d801d0a5219b4040889710f61f442dd81ed0b3612e474281f51bc512063358081112e1f4412b866f10c90a1604d8404827704ec40c41b786ca0da425d8c591cb639bc09ec3d510f504ee09e852d0a3604ec302889b0e4e22440db831d10ca21ec33684c5163e225c334859721ba3c720dbc52d0a3604ec3028727036e224c33390dd1e5106de296851b0276181444d872711220d941b484bb1d0e43740db8e8520e221ea0dbc4bb0c52164c7ed863f1a661d6c14486e3085219a4432413b8a5a146c294865d0c06195409d8fd31e9e087432f85ba8277146c296865d0c06195444c802106ce0dac427826d027604f47ed828501d619842408893111e1824248906f036e20dc1308e1d1bf21e961468d14836f0adc16882d310ca1e9418281590c3206dc698510d85ae03c2610cc211a6132ae886895c993f28d47c788e294f70c8c38449138e12244c53d428f84f20a3465e427984f232ac13d8c9e84f309e41478d1aa33f0b1c4b04f7786663dda8cec41f0bad466e32f8ff8a33316ec1f2519785a23db2151c60b054545be613879099df232446a802f118d328e0ab84bd197530be1858fbc926712e426984cb1265304e6778cf107aa304c0d29196982730bc0da8c1282d7328c0b54ff59fea25e2871c7b10f2609443ce4ff5930209444b04ff39eea) (q (ReplayFast.packedGroup 6 0xd941b38fef0a8e0fdc1b48ecb04c606340e38e3d03121e5a131c16106ce36541b48ecb06ca3fbc2a383f712b62fd428d85230af63ff42e4914d040e161c1e98f4d201106361b283670c42256a0b0c3f706ca0d9c7f7895b17ea146c291836906d605840e18f0b0afe187c2e485d1229a081c0b983951d960404375417386d20dac5fc8bed21e630020b0c36506ce3fbc2a383f7010e256c5fa836902c20e540d98ecb1c7a06243cb880707fa05cc0c68ed50d461f9436780d683130a1c14482730506335c76f8e0f1cca413c17882e3031237420b0c36506ce3fbc2a383f706d22fb45dc81b102c20a1c144827305062d8460091551786413c17882e3173a06260f98c6502e105861b283671fde06c42a383f7010e256c5fa85230f2e201c0b9818d0d461f9436780d71ffa45341e9881281af1e5c3078579059a0944411408786ce0d944ad80170a460dac14c80d71fde021c5f18161033e06840e1844902862ee415c881506fe3bac40d416186ce0d942968299004209ac06b8fef010e45541b48bed0a8e0fdc4ad8bf50a36148c20d818904fe058460040d78a5a0a64010826b06ce0d944ad851b001e3cf41ff81c50835021e1b58367072a3b5c2968299004209ac70785df06d23b2c014836512b62fd41c7851b0a4606cc043841b01ae09fc76f81618c3e15ec3018ffd0b9211048a682070dd5035e2a3836706d23b2c1b2895b17ea0dac1fe81731daa1a8c307861f0e56098a043c1b30a8e0dac1b383951dae14b414c802104d6383c055816106d23b2c014801706ba148c0cf81a1038611240a18e3d057220541fe817310461a7477585c3010e035c40d4263820217cc76f418986d62fe405585df06d22fb41b38be302b614a41ae836f171e05cc023869d0ce61aa435e805d00b606241318b9d16a608c41718ff088370d9c20d83951c1e38f414d8d9488370d941b3915517720a6c5c743ff802e148c0e0819e87fb17242e88edd040e161c1e9869887ef00a40198b7a87df146c0078f3c86df33cc0d291288557151c0b8426f838a088471983551cb10806331810a8317158c0c541e199ce112c784410b86ce042c43183690277024c202410b821621e409d81e107de0aaa0f1c4b91fa904ee0f0886f021621e41b2836706d20ffc431840f10be04ec3bc84e710d60ef46918e9909da0dbc432413b90be0784437836706d20ffc431840f02861fb404585c7112e13ec085887906a214b4010801706ca148c1b5815709a6141c38d86f907ee34841bf886b10ce460472d84e30276121c137886501ee0684419836f0cf6363414e8e0283c3042c330887882770da41b584b2821707843bc813b0402078c23c810b09ca21942f7880e8217042c1b3841b10c6100c1fe441b90d604ec0a187ed0902217a100c20110de07843bc84b50976316209dc2010275078e085859303c6106a1fec021002e007400784bf10e5078e1fe84e10216164c10081e30c5e050c00e852906d20dac42f84ef0b3e46043e484df03de1c741168731060618f2270c10b03c21de40a187ed06d211e4272885f10d6165c439840110c6120687c84de88f3042c2c9841b997a0ff608581e10ef2020442f859f0f910fc623c84a282170804085813b880e0ff436a410b840221bc42f84d107e221cc0f0877903c6050c3f6841b021621ac26f871b0e3a1be43988d210c7e218c1818727029e29b409d43fd86ce0da41fe441b8c5e080420d849d09de217c0f0877909be033c24044df840221bc44b90fa8903080443784d103c60d941b5871d0e62446c31c441b90be21ac100886f09a2078c44b85050e3a1cc431f836b06d2460468a884687e3217c31785c9163e0fc40f087790a5a146c1b28369101e3dec3ae88650c0a37921f8c1430fda07843bc808104961f22100c1e10ef21384435885f07e213ac432841b0402218c1de8734883707843bc83f109d6217c3178873163e165c432862f0a5a146c1b2836b0c0a3b221f8c85f0c5e0fc43358873163e165c0f0877909c221ac26283691df20ef420e886287e307843bc84e110d6217c262862f06ce0da43358873163e0ff42cb8ee110c63c0c1f88ef883c70da41b5862b0901078631781e1163e19ac31781e1163e0d9c201841a83c30d9c0f0841b03c6100c439441b90de055c42f84db02861fb41b4836b10c61b541a7871b0e3a1be433f87311a423ec44359181108e43f41ed883683c70784437815710be136c08b862f02861fb41b2836706d20dac2e28597082e0a54621871d0e6220dc423918109ea3b841c98ec083c30d9c1b4836b03c20c5c423918103c621ac42f84db02861fb41f783bd0e8a1c5437f8ae51a41078642f81e10cd621ca100c36706d2106c1fe41e186ce0da40f081e390c610741ff41e182861fb42cb85c509b60d941b4836b0d2a10344359181108e457c3ac87570e021ccc1f685cd07260e7475d414383c6078440781e303c2112443184df10de103c0f1814303c21de41b583690402460443580ff10f218a426f886f0652055c4488865099232ec3b180c10bce280226fd17703c6050c0f0836b06d208048c0886b0ef221e4194844910c6008400b801d001e21cc34a90ea8403078c0a181e10ef221e419483450402050c0f181e110f20d941b3866b10be2c7c43985971cd639fc1c88e5e8403078c0a181e1108e) (ReplayFast.packedGroup 6 0x391a131c36506d60e4471841a782e60d9c1b5828304c6063423482990512069a14cc36706d6385c23b8e14850705cc4538f8710720d941b3866902160ae4138cdeb072237b2137c173060612d4296851b026613ac27284ed140217fc2f3826f04c622a4450889d221a18a441c863d0e9e1b441df8851065e042c15c903c84df14b4010815c84c70d9c1b5818b031a0a1c0d3cded08ee37ba0c6c36706d6344c23b8d1083170d9c1b58cb708ee32d20b9c1730313445440d41738926123c0188667103d05861b2836706d6381423b8e0082bb4434135415b888200841b2800f06d6056c8408ce282b71104296851b0d2d0406234804481af151c87040c582120be2055c5390b96142c1e98f3b200502a66a783931ad9021e2a38fbe80ef033c2374075851a0a2c673405d94f6244a012cd2f004a3a741ed8c6880b314b428d86670bfd011e16b826a808b00840079080804b0f4c02c4005804a001428d83650a46003c1b38bf512b63ff475d804503e2081c2e08d42808b0d941b480051d3a00941b3895b0a462fd47fe8ebb0b0e146c2bd85c9010e068c02e8bd506d63ab4747835d008e350c0e08d8f02ba158c0228ebd0bb614f47ae4045800a0d941b3895b010e2f5402e81a3004a148c5fa8ffd1d76146c2bd85c906d23a742c380471a8607046c780451d1e14b401080750c5e144439686a903160a6414d826b1c0d01d6012852d0a3617fa023c027008d01160128087034601741b2800517aa0da474e851b0a460d9c71980450af607142e48d43004e2fd47fe8ebb0b0e081c023c5411e9a05c2022c36506ce256a012c36506ce256c1b28005004a350c04385790a5a00840228e3305b6187c16a810b1d7a09ac2a28e0704fe208c12b8251018901161b28005004a350c00e800f008e396403a8c691e4e04bc7a9800506ca011c72c807518d22f54013808703460d9c7478045025e19a402a80770d3e05c42a085451d763af4112864e80eb0d940028bd5004e021c0d1805d06ce3a3c02283691d3a081402d80750d0a01dc02a4025810e0d940028bd506d23a7428d800f038a07047198d8f008e39642e08e4503e208841098c691d76372401286832029021e1b2800517aa146c007808703663cf46a140878f4201761b2800506ce3a3c043805d222a02a41b383650a3601740028bd5001e06cc79e8fee81530d9c3d4837f08061e8a02ec00506ca021c0d1805d1cb219b4054405d800a0d941b48e9d06ce2fd44ad80870ba245341ed8c691212453c5ea8e8f008a0dac756852d00420d7409a911903e2087c10c8fef1b92056c013854100ba05c434e8f3b0ce6391c05582e304da381a054c10b010e0d9c1b2895b000a2fd42e8914d17aa3a3c022820b06aa38cc0e281c31fde363c2a081a6810f021c0f8851b0a460d9c1b2895b0afe068c76a800517aa3a3c022836b1d5a0da474e835d0cd2042c06b876502024534484858707b631a4040878702aa058472c821f04323fbc6e480270a8201740b8869d0d423cec3398f591c8e02ac05485a082c30c6c411410181ae021c1b3836512b63b5428d85230afe0da40028e9d163e09bc0808fef1cb20d54719861f10460a3475e40d7810e07c41b3836512b63b5428d85230afe0da40028e9d04a2035c8a68b1f04de3fbc0808e5906aa38cc30f80c50a8a3af2080c2250ca631a41ec8eb681af021c0f8851b0a460d9c1b2895b0afe068c76a800517aa0da474e83db0b2a31a40628e33008e396410f82191fde372401390a6818b068c1b3836512b600145ea8e8f008a07140e18fef1b1e009c2b180c4810f0d9c1b2895b1daa146c00283691d3a0074294800f0b76453448483db229e31a404181350cd2396408583550c4238ca02cc3e719050016296851b06ca0d9c1b4836b17ea256c0b08005072a00a47658ed7010e17242e8914d00b2399410586eb088204042258cd71f0a15e4301405986ce0d945fa895b010e17448a68005072a058428d800f06ce3cf402c81c11b29021e1b3816106ca256c28d85230afe071407a8005072a0d9c1b2895b1daa058428d85230afe071471e80471cca07046ca9037229a01661b383691d9600a428d800f0b8207c4722821318ee37441ea8058808f0d54016c669021500160b0808706ce0d944ad851b001e0da45f18bed000a0dcc1b8802d16a60fbc0d181c503822ee45c7818b0d5a1aac36786b31eb2011c76a85c10312391406b915504e22f0a023c36706ca256c5fa851b001e17242e8914d0b0e011a002c36917da0dac5fc816106ce0d944ad8bf50a36148c00281a30afe33342e485d103e245340b986eb1f0a3d845b0400586ce2f8c0b0836512b60dac00281c107fe142424384490f520dfc3d1400586d22fb41b38be302c2021c1b2895b17ea146c0078b8f03161aac7ac80050b9217448a6853f0b0e0f4c023cd9b0b4500161b38be3171e062c35586b30d5a1b3c357804702ba0da45f6836b17f20d944ad851b06ba148c007857f1daa07145dc85c101ae06248aa80ab04e200145e1805d04262e720c4c51b001e17040f8836917da14b4010826b04da0b8c1598e4702a22e7410a809e81af14b4010880701ae0abc3f2826d03ba0a920b0c08706ce0d944ad8bf50a3614a47f783f702c20dbc0c48395171e062c354869d201207c4103914d0ba216ea0c4c16106de))) (q (ReplayFast.packedGroup 6 0xefe296851b0c1e12444498373819e0a5a1b8c30b02150b6e015813d03f60acc27684cb059b123c44942b3891e1e0a0fdc66103f60acc245889a8567124c0fd82b3091621ea159c1fb0a5a146c33388990bfa0acc1668ddb05b50d76334810b063a20621a7c36706d20dac1a741fb89d613a40fd434f9dda11dc76741fb8f1e1dec0b0815b09261e2a0adc66902160c743b8413d827a124c0ad416182c207ec1ea8286852f17fc500415b827a44548a0815b115213a4832415b8c1e0d941b383690c5e21f433588a3163e165c76a856d1d8a423c86f413da22a056c09e81738cce229a09ec15b022e00ac0108365001e0dac09e81730cde042c191831b063e0a5a16dc36506d20dac77783d51d690b361b283670886111423b8e9685670d941b58b4718ce111463842979032034c41787bf19c61934117418b83160a2c0c64173827a056c2748173008d04f60ad9115005605840fd828707aa04f427484dd110a221c43f82970bce11a440986690216443441a82638572098a152c36706d60a9214bc4dd09d20d941b58471018200b443f80ff110e18a425a81550dae08342c9822f0f9904f608b8287052e04f40b042a5998211dc66142978042003c1b58441052d056e08b911500560084007836b02b60abc152816103f60a1c1ea887b052f0a5c22180d319850a9608b836906d60acc44c866902160c24152884e8567045c1b4836b091222e4334810b06120a9442a42af8996223a152d18109e10a5e1b2836b088e115472b415ba22a12d41b4836b02b60a5c450889d02ae46042718851115218ac7cb831713de1b44060874f1402179c31e429782b600ac247828885273a6c23b8e8a850f0d941b3836b050d0a261b2836706d20dac455918109c6215444088bb062e05840fd83d5050f395c23b8e5282b7056c14388b9111a11243fe866902160a2412888b485130d9c201428782b644540d3848f0507222c138c4490fee0da42008251114507ee1b3836b18a211dc62a41a7821619a48a141898646055c07f8cbb069e030438e8a010e62179c080417386460c6c417415b893a045c88a802b096a13d40ae88b91142220401683bd02c203fc296851b0a52148c0aa831f06121f6c42a865f116a10340ad88890ff905861b3836906d6398c23b8e6c82bb0574247887c82bb055c07f840b02ba042c0b0866902b6229a0aec40b077a055c07f834f0e361c440b986f902b905ce0ab836506d6229c2fc8471018232ec18d818882c3050c08586691005057625284a10cb211dc1f9415b877a0d4469085c701161bec208871308f61282023c66f021501161de8744805744540b9815b0a5a008428d802b008a223c02388990c9618140ae818b031a0a4414c4047a0ca00ae296851b0056183c0238a010ca217fa023c02b0266011c249877e808f05cc0108469005614b400b8523008e0d4c0a1843d034209ac0b082d9034e0a6468d8d81034a1ea20d3c52d02e60084135802b0bd6124c00b852306a6050c0d088390fee22a43d4833b030e21f43e9807318550586296802104d60d941b381610c2609c20b0c52d004209ac6fa8299057a20e2023c0c1060612d408582c702aa0d5c36f86e10d861a4c14b826f0c96016c458402b82e60c0c25a836906d600ac15b8047018204cc0b0810b034e0b5c3c5912d0dc21a4c7b9826f10b2460445741a78266058408580c1056e0c0c25a852d002e148c16481fb05be067c0d387a90efe0a1c34886c305060a4a143c36906d63dcc1378851230222720d3c0170a46067c0c681a70dde0a0c3cc41a7802e148c0cf810b060612d436586930c96069c1378769050706cc0d28b8484df055407f811e83f70c0c453878b108206340aa86ef0d961b1434986db0246047c7b98fc5040a1f1442c8335117d058629680170a460d4c16c82d105ba050c3da819f059221044538803031a061c0d98b84808f00ac15b852d0a36280432885ff008e3e1c0b082dd034f0c0c085805b113a22c441d86ef0d8a1b6c2148e77115613ac3c0416182e600ac50085e70ca214b428d85ff008e3e1c30f82b70606005c29182dd05be042c0cf81fb04c622a40b081a70ddd098e25a903d02021d543ad86c90dc61bbc73b88a109d61dfa0fdc4b5108640f4080883d0eb613ac3718e770ee5069e25a83690d961b1c36286930e621b6c2148101117613ac443878f01fe055409083d519e21ee2080c6290c79016e1b4836b230213941a24047940214b428d86510bfe0084023402b82e6056c296802106d20dac13781a704da460401588a70cba199c27a402b8a5a008413682f105c60d9c02d810103f6098c1418289054a00ac6228287181d0a961b3836919aa0a1c71c42899b5a0a1c656428386ca0d9c71682871991098e1b283671fdd07ee1b2836b08ee098c0fd83911a8107ee1b2836906d60a1c6088ccb19ba00ac657405b8a5a008413682f105c60d941b4836b0506016c23b8eef192235a46ee802b1d69016e1b2836706d23b4463e8e971aae375c015c05b07aa00ac2a381fb0b160abc1ba428386ca0d9c1b48283054a15141448e39188a36b4716805b1f9607ec2c582af9ff61b9a152c36506ce0da469d8d4d19fe30742a18fcb0dce3cec0fb8e468507146c294836506d20dac23b8263051235046ac8c1f1a06150c3588fcb1ace1b9c3298f3b16b6) (q (ReplayFast.packedGroup 6 0x11c09884eb0cc205cc43d4047a22a00ac00e8071096a1dec2458669222221ec085883509ba21fc40980ff057240fa016c885222a124c015c02d0056069a016c0470057007403884b5103600b4450805904e6229c09e802b0efd04f6296851b026213b414b4059805a007432e88a1103612d4296802106d20dac454831d04e2222c02c88391f0e09b48c0889d00b61dfc279840f0311016e098910c80b309c444582b9081e3292016c81b003a12d41b2836b005a198402d813109d60164671888e80b722a443e881b0a5a00841b283670efe19ac4518b1f2222165c1358839027e04f45d9402d914e007403884b500561dfc275818c80570b1c1b4836b207e03dc07f84b31139007602d8503222a450400e802d222a07ec015805b0cd2042c0ad881b0efe13b42728299019e097c50085e70315056e247805a805b00740fd852d0a360d941b5878b09da17fc159401d803a146c0078f3d0a5a0084016904904d500b688a805b005a056c3348f870216123c0ae881a805b445402d85032286445402d865d005a123c454402d803a00ac01682018a36003c79e82df06ca0d9c1008e2484e7223c24b88a683f7016c2819115091e0aba015c05b003a008428d800f1e7a07ec841834f222a223c248802b113107ee00e851b001e17041098f3d0a5a00841b2836b02b60b7c33481fb08e2188c06781c11c4e3d5413583010cba0d1209dc36706d204ec21141fb8a36003c79e82df08d203d20adc05b0a0644548a1405b82b607ec02d888084df0ae441e4201872205861d58bbe80b708040ad81fb222a2284220801d0a3614a402d85bf044205841378783077e0f62137c15b03f64454450805b003a14a428d82010b7e088408b8289093a13d2100c15b03f6445445084ed11021e0c02d865302c2207c18d820083f713ac27484dd03f64454337877f11522274085832304dd07ee26e84e909d6007425a851b001e07ec1818f3d0b820884337805b0216221c43f877b10260554314827501ea0304289827283f713a40fd8161052509d615b82df110a17ac7db41fb83f609d44438329102509d628d852900b619ac2db415b84ea056c1b883bd06e621ec0b08493113219a4085831b10310dce1b8815b003a146c294887b00b6194c1b943bd86e2056c00e851b0a5207ec330887b00b60dce11085be86e3122c0ad434f8a5a00841b2836b2106318c671415ba22a056a1a5c259021509d6265889280570b7c07a401d869600741a7805b04ea11d4015825f0a3614a41b4836b2286132c4498f87107a0dc42df881f04c221548c084f5019e3dda1b8c01d069e191c02d434b891e0072016c3230059050e1a5835102861ff21aec5c30b8a223422487fc869f09d400e848f110109d600e82750527124c139c6671109016e1b28367069e016c14983db04e611dc630429386ca0d9c1b4836b0525016e1f383d300b50d3e1b3834f05b60f541c88c7a85b70d941b3836b1d6611dc74a428386ca0d9c1d48c4c84eb19ac330836506d22c7c28783ce84e70d941b3836b18ea0e4463341738c0a338a02dc36706d20dac63984771901007688a805b114200740adc88f093205ca02dc01d092a223a00ec01d02b6016c8a1830309d613743bf889d04df21f4454836506d219ac4518b1f0d2a0f3c20e888a80b7016c33388a080b700ac00e815b0cd2042c0ac88a90606097c1b2836b1036016c44e818b0bce09d414084711f8a04cc370877f0d2639d20c5c89d115240f47c3815d857220e20adc303096a0d941b4836b0ca2194c27684e909c611c43bf88a1113a21f4060815701fe0f3465d401d803a0574454401d82b600743bf802b04be21f431788a70a5a146c1b28369103617fc19485eb187e39841ea8e7282bb056c274914282b700743bf802b096a183c334810b02b622a427484e3114222740ae828282b7097c40d813d1f0e20e209ec32306d20dac13082b910a239dc8c086e10dba227434987310c5209bc140863c803b00ac25a801d09d6139445488a110fa227409e881b005a0da418e82711116102c1de8ca504e634b209ec52d0a360dca015c52d0a3600ac88a813d02b61dfc00e818b06e60a660c5801d06ca0dac14c82b3819e11c214cc8a908d2179c40d84e5113a19a4886810b10720c74131418b803a062c0c688a90cd2042c18e881a831b4194453418b911e0074454852d0a360d941b5818b114e17f42f48e7b088639820c5c667003a0da41b5902109dd00761b2836906d613b433084e7111e228443e889d092e229c334810b003a09c444583bd1cda110c72a401d8a5a19844508497114e19a40858021003a003c40d830510a2127c13583e9221d056e09e802b03f6063414c815b0ef613b4443415b827a00ac0fd818d0566062c3c1815b09221e2a0c5c02b027a07ec0c68299056618bc22083bf110a062c40942b385321dec25a84e5019e21fc50081370c52179c084863d109620ac3a742999102122443d418d805604f40fd836906d6058416d818d0882122424684ef117222ec8c0866906e221520c6c2db005604f40fd816105660efc0c6889b06ba22620c6c02b027a07ec15982db0a5a146c1b982db005604f40fd81610566062c41780cf0cd204dc08581090616202a0c5c52d0042062c13580cf2219062e0c6818b051a11a414c43d9917222ec40f831d0059) (ReplayFast.packedGroup 6 0x1e740b18165057233b40d98b88857300840b181670466069467d42b38042093415787b70f221e6c8b0807102c602043cf876702aa0ce2137c26f0f8d0a7e010824d22c202043b34297a10e00820c3c16902ce0bec12e82b300420a7c2ce8791030e05a40b287c3052e1ef41308d7e853f19b412e8299053d0ace152859d0cda097401087b1048e1f72157c16902ce0bea152c24b00410a7e010883f04961f0214cc16902ca465a010ce2300410a5e14b87bd10120c544164297852e0c4419387c2852f1f84186885a852705a40b28f6c8513058c0b28cf6850f0ba414e829f0e510a0e18287bc84e30c041a0426f86161f0a08bc1170ed60c243e14117860e0c7c3ba41038f8e21dc18a884482031f74438830710ad01ce8a3906a8043008408087bb00e61ffc12b87ea80e709c43f7810302021eec0b18167184e2ccc329866b0ff6045c3b6807309a630e40f98c22822f04043dd80210fd6058c0b38271184e2ccc33587fb05061fbc08b801b0a5626ec3f183c704de139c65284b90ff109c6141811700421fac33587fb050e09c465242878202401c33587fb0fde006c29584d1097220143fc89bb078e139a141c7ef0cd61fec20589bb0fe1040e08b81010f76059c1398103050607cc89c428382c6059c13acc991a6d09ce0b1816703fa080660c81f719f507f60f982051861040e080851d0a56040c2dd411782021eec01087eb06321f8a081c10100421fac0b4801b0a56045c3b687ef16663dfc33589bb0fd21fec3f883c702b2102c27387f9020618b483c41178202045c803410180421fac0b1816704021db40aa810103fa20141918227023e01c43fc87ef027e0ce43f441fd83fa04040b6411f82c6059c11482270b2601c434741018fde07f413982010eda00843f58101100a047c2d987e9228e1f8c07e807104de40fa080c2010c5e20143b680210fc60d14080813f0ff109ce100876d03fa134c139420183fa09cc10081fd0fde134432f8804840308043f481fd00421fac0fd8303067e20143f1826f0102451c2c98c2f0eb61b8c21482738cd61fea131ce871a6609fc6fd411f82d2059c19a82fa820300843f5815504c61b7439886e10db21a4c36f86c904de0c8c0b280ff099218a40808edb023e128c4008281084a2ca477587e70dde1fd2138c7e304df00843f58165058e0ae44008b290fcd0406264810084c700843f5831d02d205941ab82b705723db43f3420182d2059c19980c483fb1ffc01081fd22d21e4a0fec1630a3a059429281c703960b7c2bd41fb810245820b6c16302ce076a010c16902ca00848cb87e6804319a410081fb00421fa4297816902c6059c400816d0fc6098401782bd1bea37a46d38d0b100a32fc19d8df303fa1eea0b6c2b705b21f8c0b6866d0ffd05b601087e9100200bc40282610f2608040fd81690b9215bc80286c11bfa05b419d87ba840300843f487e30622080212ec16302ce198c3368fff045107ee0fd82018cc620120fdc669100217ac3f1402182d2059c17d816902ce0084198832d0f76058c0b390071666309a09fc113027d078628e852f0c09028600280cd1f563e6c03c80a0839b001405380a5011e3eba0d3c265060106360fc825c8317113438c8ce303c1058639b80ee82bb2fd40b0815d07460e445f04189863a24ba0b9c49512b505860ae8bcd072e2f420aec39f07620eac746415b862e2a320a1ca7d22ba2b5209fc16902ce0c0209ec13d063a0c6c49c413d954e0c8c47c413b831e4542098c16b1c6a3212085cb8d17260e4c5c540778b8e440202dcfb91b2e0e846c44059875a374a016cc9d19163a941ed8c70805741c47388e5f07a23a12010c32f0189007618e82c70851005e2e38982801f0b2c7c74005800a4454085802b0cce003c33288b4801f005c1b4836b0956042c00b802b0cce003c02d88bb06ba00743c1881f06520dac1b2846d0bce050c02c84ff07d622ac07f86290c7a1d643a786d907e21a6a007c10b002e00ac3338893003a1e0c010800f1cb622ac261802c805701dc015410b891e016202dc0170ef9016600e801706ca0da41b5877f00b2223c236846f0bce030440d805b1142055c08585f91152135419490f7113a4604428904f13de3e1c1308838821701644478077a286016e1b5801706ca11b4296851b0cce19842ff4059803a1dfc00b852d0a360da41b58441092a2284337810b0cce19840aa88a7095622a42fe889d064613642f48f9f21ed00b6069801706ca0dac2278ccf088e3aba00ec02d003a199c157848b0cce0074166402d803a00ae02c818c803b005c1b2836b00ed005e88a802d2282450c015801d06ce04f42658893103e19a40858017026a04c402d84ed09ca280441e88bb07b222ac2f382b904c60a1c1528201072209f46954017805a04f488a802b06ce04ec201888d06fe450c40f801d0cd2042c3c1831b2232005c0b08286802f005c291821f04323e443fe824d22221ebc0d082df0af2073209ed115091e00aa09dd1150056123c0169115228622d409f802d116a04ec016911522860b7c40f802b1102105409e8669209209bc085413f8f5e19a41a5413d86ce0dac71d84771c8500b6335911500560d9c01686671daa01642748b1f092622f445f859705b60a0c1c88ee480b3124c58b404782aa3942016c01d0a5a146c1b2836b005a))))) (q (q (q (ReplayFast.packedGroup 6 0x44c81982fd00de08448c042bd857a106215cc4c905390ace1c88c7880e70f9403942af801a0cfc66942ad83c603ba027c04f1d250aae2fb843108d901be037859103d50a0669c82811a1901261808153047a0122152c14d026e0a7e03c807d03c50a7607f875f1b9a39da14dc1c503010a66292851d0b010a5629285670aca014c01142938baa03ea147ca3714fe299c19e8a82850f2bd45268ac7067a2bfa141c061226d028606480a084e70b1c8b18fc4800b00142d7426f800a3f7a082c0050209041e002810681f3001407c4261800a3ed212ec0051f1508ee0028f9a847300147d54237800a2a6211ac00508b107ee0028fae81c3001407041e3800a2632071c00501c5008e002802283b7001429841d5840a081c63741c987b60f9c6c541a7834e126c45241a7916e124c44f417582ae05d208bc519022d0116262804480bb0d4c02e40d581aa438a0c3c303051d01ce0b1807280ef123c03b416d821a069a0afc0330555052e16880f082930014118802119bd048620786fc823f055c65d41178a421792084c4930291040e0b48a76802f123c00b410182be0d82062c30522b9006e0e9838c801b045c00d800d03f604043ee401b8036059c01080c503aa058c67d800d03f6147429585bb22710316010816902ce0bec06288570212094442240c582d2059c17d800d004207ec33681c90f85006e0b48167018a0bec00d86610206047c18381211376052a08fc109018a006c330811f10da21744dd840b10c1052e429884d08162122081c14b0f96031400d866102961f6420b840b0fba26ec3e74101818a008412886630f8d006e0a5816902ce031417d801b0f86198c0b6401b854a052c0b48167018a0bec081801b0cc6040200dc00d02d2059c06282fb0042006c295866b137619b41e384e703920084183885d10da21840f188688207052c006816902ce031417d8021003614ac3e187dd0cd626ec3ec87cf078e1f2c27381e3020505b614187c6829707ec006412190ae212420b8852823f21c442e841710d9040e08187d4822f197c06240d582da0082006c00d0cc20312006c0d504ba00340b4816705f6045c3bb82371089045e006816902ce0bec08b8775060a1dba08bc16902ce0bec006830906362022006c0d502ce03140b18117001a09740ed88310042094441f400d81aa05a40b382fb001a047c12e8844801b05a40b282391afe003417380d50296058c0b3823b045208d406285b322c2097403882610eee061c43881210d0e0a52130c25d10b908ee0b48165047235fc13080d50042094408188208473003406a814b046a0ae40108239047613ec1a882e7050d08d60ac815704ba1dda0a5c0d50042097443681030295045e08b82d30525061e3bb84d310b9045e14c80d5022e0a6406a8021020605b61268021049e21c208bc0210462438c081c16d0189035600680d503ea07cc16d40d58042003411a816902ce031417d816302ca1f0c3ec84fb0cc61f1c843811705720ba40e382d305be1f043de834d0fbd0036062866301aa008484380d5018a0084118816302ce08a42d9800d0f3a45a4438400d818a058c0b382290b66458403880d5030e040c0068309053d040e06a802104622b4206ac103018a00840b1816701aa1f6443682290b66052e12888b281ab061c062816302ce03548b0822900e216cc0a5877710e2217407e815709a60a5438e867f024208de187880c829701c4010800d061209443c2400d818a008428e8167001a09443c2888301fa0bbc26988ad1b76115c32684e31b8222541bd84531b6d0356081818709f605a40b382fb00420d440b287c70ed6045c0ac80fd1afa36a411b80d502961b841ab82b705360a4c3e040d582d2059406a829d0f820b4c1564187820605a40b382fb0f8605a40b382fb108a047e0b48167018a0bec0108163045216cc1288856820705a40b382fb02060424137410382ce058c081831319f607c480381fc8213198c06241038042040c12587848207008433682490eed0316010811f0206075406281f102ce2ccc0848dbe8207040c08f818704df00840e4c249108904260b38163023e031401081d5040e33ea081c10302d2059c17c8109023e07c48034103818a09cc08f40c58392047c0f8818702d2059c190832b020603143bb41c9823e00840c3824910ed047e0c3816902ce072408f87e1055e09bc19182f902121daa157c2af023e0c3416f852f0a3a1ef42ff82b305990c3689582ae823f0724157816302ca047c0e342db8042058c0b281670621047e297851d023e20b40fd878d06360acc16682df0bfd0b36010816502ce0b3208fd1610102047a159c2b90042058c0b281670629047e15b816322c201c418682db02aa047c159881d027e202419c881085670ae40b18167045200840b282b3062b09fc188ccfb046633b2159ce770dba1cc42c986cd056618ea16dc30d05be1dbc010852f0a3a05940b385ff05b61e22186c31d06461dba159c16902ce18ac17d884883930abc0c387c70566072416f830c8393059c0b1822903920c360c3880d10ee0084297851d02ca059c43a85ff05b717ac166cd870466370215cc02102d205940b38da9046635fa0e4c51d0a5607242bc85b68567061c3e39161030e21dc040877706522032157c187055e0acc43b884505720c4440642b9830e) (q (ReplayFast.packedGroup 6 0x2d3462543ef83f236f21c0c99512de23444e1838113950bf684281eb05fa149c13543eb979207e45ca43cf9b6e07e472f4279979208345a7427583e2022c7ed90351ef9099e03182fd03cd08061008db884072e540fb8b4e840307dc62b41fd83c6054a0d0c15301c232ca090cefd06c1013601b80910e46145428b907b1f22020c0f681a1009a2aba045c08b0122048412241a1833e04140708152824307f40458091034209d4031812103e2080c5b782011e6e099c694420196de003469a83ef074234a469580390401080e0fe808b0122068413a8063024200340f8820b1702080c79b8d4904cf0eac13c4203970235e484483a100723554100c0831f3a014413741b98696020a0d0c08b1eea022c0f88201034217440dc8f90834307f404581a10402048482a91751a7d06860fe9055024206841f78d28834307f404581f120f608042de9055024200340488c971f220f3c33185bb231e15440d08d3f1f3a440c20e86470cba080c17b8f3884070484133818704ae080c543803111e6134c2b68d7287b32ddc1ec8b710766351a1ecc3a5074e2dfa13cc1211ade082c698427582420f6413a426784f232a454441a1812201f40d0420384ae24541928a7c837315242c781b882430fac10382030242081413343eb840604841038e8917920ed473f43cf806a08d41418f22824304842e783ce824304842c7808b03e2024412283cf0a9206e60dc85b8879f07f482a8203079e452472c43cf840645241e783ad1cf90f3e8a48bc2840319e404541b98ace06e20fec20f011507a60da81b3178d06e632e857a8343078c55741219f22022e0f481a101164004090820b21263cdc6a441218342022c80083cf03d1022e04585cf03d1022e09081e90342022c0f8900103fa07d410581b91a1107f60d0900103d2022c0f88d3703f233ec0dcd0570a3e145c0fe412183420fac0fa82010c4e41545b4812103710fae0d08b6f0402189c82a9099037108060d081e90a9207c4813820083d306840f881e920020fac0fa820b1a12415c28b8f4521110fae0d081e9200207c469b81f919f6415c28b8d3516de3d141d68d2887b307d41058d0883d306840f4862720aa06e41ec81f51a0e0eb45b443d9834207a4313905507de06e21e6c5150a3e46520f4c1a1040207c40f44201840207d41048c1484a7094c1e641b99a5207d467e41a18406081c10281a10372099e62e8267179107f6310857a837306840f9820303fa189c0dc41fd8a92080c0f881fd0b1e0faa1aac5d1014d068610381f3040607c41aa81a11b7e3a245e490570a2e0f621f4c3ad1cbd06860f9820306aa189c0d04355840a081c10181f103fa31740f4d0cf0b09022e1aa83e903d2022c1e7c3cf16dd0d561aa81f107d2415c28b81e901160fc47a28d2887e307a404583ef96de0eb469a43e983e20d540f490010b1e0fa42a483eb8b9e16ea1f4c35503e207a480085850012022c69a8fa91a520ea461041e986aa022c10381e90c4e2f241f4862704cd0fa61aa81f103d2415c28b808b040e189c5e48e8907b30eb47a28e5e83d30814103835b06aa022c0f88c5d014e0f640f485d1038e293a1ecc08b040a081c62e81f106aa16140048fa9189e2d3c1d68c5a879f3cdc84c8d2884cf3cdc72f83ab1cfd07a62b3800d0b0a163c2a4801100d607a40ed826705f90f364b4899886ab0d540458cfb03ee30640fc8d3720aa426a1aac08b03e6081c0fe8dbf037341546db8b95075636e20d0cdbd20aa4232045c20303ea082c104808b1a12305482a8cfd16d204861d58d04811706e433281b906b6022c2c78627024206842e781d08343082410190ef0342197c5ad41b9811606e432e81f10b7906e61ad808b0c4e07c42c7820902420d5410181b9034216ea0dcca5104962c3a0d0c5490aa230943088c288117082c0908203037206841ad808b0cca293a0d0c1f12316018c0f390570a3e080c10581c71702068401c90908343462c0f881a1011e01341dfcaaf0105068600680230342043413282fc837306e45c0408b811604861df820303ea082c1048cf91a4a189c60b408b86b60d347aa835b03e2293c0458f810a2a147c2b3919481170d6c877808b233e2592045c35b149e1084878855f08060d3487782491332171c04590ed0936182409043bf9a3a07cc10382051b5638a43138c40877b44744f642c1a16a276c4ef82c100610e5e7ee910686e70dcc018425384a6091c524429185223a021c6c9eb081e278a1bfc5890b4d0dee5158a1d13b228c403b89f8801f27c446c89df13d6003c4a543738936124c555437199720a4413e8e1c86d70da42eb8f37014d0da682a80a6869702441a5809e86cf03740a94365859e0d6c0e3907d1c8a45b21b0c09102a50a065e5828119410d761e1918308090d3e178873c8147174c0514127a0fe049c0a9434d857625d401882c112f10d2e03e807903c602440a98105031e091219fc04f07110c1649f83048673148428c857e8663123c59b40ff81fe328a18ac00703390c462b6857111a5035e06b85470d4e4392187c49316690c360ac84910c1209ca184c25111d10c16177892f0976249a177c4bd09aa2c9a174c2e9099e2c62174c927096e248a173c4971ed10b6e2688ca4859b157c413429b8a9e0a6a001c5dd0a7a18cc2c485f50e723cec35e8002858f) (ReplayFast.packedGroup 6 0x3bf483980a70cde108a0fec3d904aa091c0fe8a5f14ca23b453189bd14790d961ac808a83fb26b41238a5682533f1c09483ee83cf07f4051804d011607c40f38163006e37c472282cf06ca145c331905707020f3e097825c870342f4041834700be0cbe552830083cf028c0fe804d011607c41c08403079e0cbc331807900fa04b42de81e701c207dc839866f081234021e7c0a303fa0e042018669009a07c48058419080e0f3c33783fa88330cdc05280390475100e010828904961ec21fdc1bb0cc60f661fd83d8879f028c16881fc87030b3c0e841fd83fa00e4026808b03e241540ec8f45217a145428b90571746100c783427585b203d2027c04f071507f605181fd03e237c40458037217a0134722851519660b640e741fd8146198c02681f10b7a0f3c13a807903ce07f213ac3cf04ea028c19b84070cde0e021e7c04d04ea095c2af8cf701460cdc0f885bd083207f60fe83cf1bc110660f8808b065e2ad41ec840720ae147c1c4841d0cd20fea20bcf2303310e06026808b060607c455a819919ee0e041258963118625b44b989670c56055c3a943fb83e20fec46889c91396270c822864087f7092c4b888c312da1ae44b943d992c2092c4c043cf876a0eac4eb433784ae01340f883d91e0e07cc28f9057173509d61e780a283f307dc0eac05f0229028e0ea82ed03aa07e413a80a31bb2022c2a98371205109d60268a4f039607e4850910283ab07e413a820d03aa105c05341d583f209d41068f7b03aa3bf4053808b03e20d2404f8be507f60e2428a8fc70846143c09c427583f2075404581f10c920cda0eac1f903e209d40ea4417813e0fec206c66108450fa61058f42841b2d641068200866f3bf47af903702720d220fcc33705da022c19b803703e242f40f88337009a00dc7ed85c10a2e415c0fc851507d2100e04e804f1e720e2a1f4c337009a00dc7ed81f10b82145c82b81f90a2a3c1a19bc04d149e072c0e882d3066d0dc6324808a866f01340f88fe704ae4154118c2311745095e0268d3f07d207cc31380588463415c01c85171e5d082e01d8102820f041c57d824914b908160f181f683fb375410390d283ef02740a9414b9dfa027c033851f1965041e12b824b1495028e19b820503ee082c1b883a116d101367c8804d0462008404581f1014612b40a580dd1542041c20640a38146083a0fac097037308dc07740a3809a198c0dc81f10122091430390a30116018c20180a3068e07d40fe43ef8a2a0cfa159c04f070d067e0cf820187de0acc4ad41e59e4a07942d4404d8122027c0f880910116018c2018f75009a08041b3440384620084096807d082101360dc860703e208c4010804d00c6028c04181f580720fa20f2c19f074243241038c1c833f07c4102820d16b2323479290b70b51028e045864903e2028c33685bc814707c404581f503720d0c1a481e50b7a3fe4118802101223dd40a98f23033e038403e80a287df318463683a116a10dc660e81f719fd0cde61a81f30416405c5a4423d847203ba054c23d01510bf665c8371221235c2159c3a9056508f611e8d3b073a351a11ec3a90722354a0dcc1b90cda06e432f83ee837306e47c841f980b207e45ac41b983e206e419b823d01160cbc17e820e847b100c0e7840301ea07c40dc8337047a022c01d841583fa1036331834688070b6419b43f7807603ba19bc1b9011607c404883ef066e0d0404f803703f90cde19b809f05fb0bf472243ef83e208c4010808b06960d221f5ce3f1ead0b9659c8b3d09aa24da13cc27919a22d8c1ca8cd884f309e41d6839316bd09e65ae83a1199109be324834883fb08c401081e505ea07f20dcc1d105b209bc13c81f11bb208c4010907b037109be13c826f03ab3c942d483ad03aa306c844426f839609e41f481f101160b940c78f9d012208c4010907b04de0d0417a8f3887d334fc1038b58879f0b640e842fd8a2e419a0dcc03903710b960e991031a7e07cc02c427983e209d604586490b79082e68381f71849082668f81f31b5d080e69381f31b69080617a834083eb0bd4035905083830bd40a9408b83e2022c0e0827503ea08042a7874d0e46002401d8c3d03d6459431080f4840307d413a808b03e207046468201079e0824101420183ea09d404581f10382323420b820104130b9428b872283eb070404581f12145070604581f122f6105420c81f5187a0fa42a781c1038a17047e380070012002c0f5851f04120fac13c8395081a0fbc815838b07f630ec7b282fc841307c420a81f5011645ec105820918de100c5ab43e983ea10540f8808b22f60804101c3f704f10806105820918de2d5c1d68c9a83eb106420a81f1011645ec2aa85c1001245f40fa83e90402080a0fac4150832022c0f885550b8200248be917b03ea08245a58c33075630da20cc20f082b07c404581830a2e105482b854f1fb645ec1e7841783ea082c5f3441583e2022c0c1907b0a2e00dc0068f751f22063c8338023021a10460f18360881b022c13c8c53074e0bb41f54403875632521f7ce6b041a31421f5ce5f041a313a100c3ab04010fa662781f71b6d0f3e1f583cf07d20eb41f7440181c60e6a1ffcb9d1bbe0eb46e443fd9f12431202ccdc307fa01645cc43fd87260e545d043f787d2083462d83ad189d0fa61f48e8887e7324c3008c6887e3))) (q (ReplayFast.packedGroup 6 0x26ec0d180491eea33dc1e78421081219b419b81b11eaa0afc1df817f00ae1c8a0bfc1a3191a0fbc57183f102fe06bc1fe440987f6068c67b8e790807037407743fb8346081e332866d05c106c67b383fa81db081c3a68f7b01d906960d281b303622e1a200d151046d0fee7bd80ed22e10fbe62383be80db01b41e243df80f201f4011420984122e440d28b7c877f0efc50243d987b206f40da8b7a87b3068c4ad8bfd191a3caa1e7c5d71ece029a1e6d0ff1421041604f815300fa04121dfc24d13a507b628a851721b22d9c55781ec85cf17b488f82e686430c8424a8499145d0e5619188d88713286c2058a1486cb0c7418d88e4864f283c50d90e7145d0c961928327145e12345134327864e1224514432594460c94510400f801e00c21aacbc7073a2efa1a6c9df13e23e3c46c43378cfa441a0d7c3e7035d0afe8b38a0f057e27da193c497064b124450f43219446126c510431387360c4a18ac4f7141e277c5088a07081e185a189c55f05690b361668d7a835f360c0d78bb6860f0924479832112090bf618988f285eb10ec0c542e9860e0c7c47842e595f22b2c581807714a50b2e1358bba85870b0c5918b1b098624a2161c93305d10aee33e89c0840b0aec102417d806a41fa0bdc17d02f6145418a419f833e03e214bc3611f0105fe8088cc702fd0a0e28a8ff684eb35ec881882684df2ffc80d8f1284a7066c81d8198840b0d3401882cb058503b601d80ec83830bd40e0412d80f201f4096820483d7018c0b3809d083e45d412981eb000e147c1c4425380c63f5c20083be84930c641928327124108c65668b2114aa0cf458a41c78aaa060a0e0c65f068505ae1d5839f20e9049617e816b07560492094c0cf0691041e0a882a90489022e0e3907d1c89013611881c68093013404581f1020e092402481290cd2070452741298c921d2a024c0491ef63bf41b081290492041c3348a4e825309240248107009a15f404f80910251092612480910092027a124c049009a0d543328107009a4594094c049020e01340f8809f00ce3d04613404982520d940244209836606ac67a4049825207c402681070116082452786210afa3fcc7c890670ace0aa417a82f10091082610485cf009908260948107009a022c0f8820901223e4486080630c420bd48b281ec841319940f8804d020e081c877866b21e2459482b83d883fb449407741c1992e45ca0a5cf6f056904a6083804d011607c40a5866d0cd215f409480911f22091483d81ed0ace46340e04129809a041c0a5866d0cd215f40f88663025219bc04590570412101c1e781fc8413029407d808f1f4a3e8c01a812f1eaa0d1c08183008297041c02681f1029608242b3918d01e5082614b90cd215a10440cfc03501e9052e08381f101160a5c1e7826f020e013479b8a4f03e2081c55a8fa30296107c815819e8297041c5278665020e293c0f8804d040e4594335905721e2052c6808f5508260f7a103c54f0e45068611d80a4820f041c0d082d915b106861038107009a022c0f88035025e068416c81c70ace082404884151f21081e13a8106840728f45358a9f067a2ab20b6cadd05c9041e026820702da092404f8091011e02341298237020e0a0c0e282df2116013404581f10da6080c24c80671bc10a0e1248ad884af153c7e342539efa092604581f10492094c0758035025e04e2129c2070492013416f81c501de3de406d8f37009a022c0f882031f9e067a124c04d011603d40d081c70492063c04882351f210926045804d0342071c2b38208848f317c0b58395024908c62b38cb2840f01342ba85771376081c04f80a71ef6012c2e88ad9038a03bc1bc819e840f081c02685d10aea3c1c82a815c840f07c4045804d040e3cdc2bb8e45137615d4106814d067e067a106c29303ed0826824912301e5081e892865f20a603ba101c5b50c922c220f9c1f703cf00d414141e587a23bd20d0c54f1c89067e7f7820716c905b6010824b00420924438414b829636cc0f98d248297081c868413980be020a094c0210496091c3d840a38a5614742dc404d814607c44dd816d0342027c0a5917b009a05f428a804b033d0136051866d03e2052c0d0816d22f6083402681f10296068477e80a303ce3dec5f289bb0116440c094838902721454290864b0b820d0c0058301205e09aa026c1f1029645ec0d080a302da027c4dd804d00ce147c025820c8297068404f80a302da26ec02681f1184e019c28f804b03ca07c40e581d105a6052a0d0c0a302da175c0f3808b00f201f409681f70342058c0f141a1814619b402680a303ce05b403c807d011604b42eb81f7034226ec0f882970406100411841a1839605940f1416d81460e0405181e71376022c0f880791fb601f409681a102da41540fb82030cc62ccc0f1420383e20a5c200825682db028c33680a303ce26ec04581f1025a44945f280a5034219ac03e804d0c4e3f6c14b825321e20f3411d819d19ee05b42d88f45066d05b6026808b03e20d0c86a8665060205b487782e10cb60d34104820308160dc62f5897a8343022c0f3812d00fa01343138fdb00f2028c0f881cb03a20594791802306e202740d086491ff10dc6026808b03e20f3465982cf06e205b41a143d9893637821c0c5d3014d079e0f8808b014619b432f83488147028c0f382559ef6) (q (ReplayFast.packedGroup 6 0x68405980cb1dd604c211ec185001e00341038007070208bc0e2817702f23bf47bd919d1e5e027c0778483011a023c11b81c0841b13d418281419e1e3b641d08bfa81e305047e180f0838f01c420381f71f8603dc08983051e2e248448f861711e5003e10381c7000e089410c8f91043e020418182b70cca0b644dd834503da070c79b81a7047a037c106800e847b46241c78076834f001c79b89bb00fe01ec11e809d034e0a4c79c41a78a0646240d3813103c61004156423d937605ea0f6c9bb000e01fc03d808100e2175c0e5840702ca440c0f182ad1fba07dc060807702260c1465282e509361cbc48f400fa24a003c24241c7838e07862ea80a680ef3f0c172828f01e2134430b8a5115922c0403b8af6838f029c20f8f7b1dfa061410380070702451c04f80ef011a023c11b873703823f74241910302ee072a0e0c3870262256a0c2c2df040d002e25a83050866002a0bfc49b006105ee007815c82b301ac0f74141921603c2005c5031572002a098c49509360cc2084cf21000d007e2978169003e058c0f08f57031604c440b40f19586291c574833d15cd03b602e898e8143001c0408fe31ef60234047823c80af3a0c1d08e6680171a2c26684cf125d001e0039049009219b400586650581001e00380490cda254400586651955002e32f800a803b3dac84e400b8142108400e804900ae002c82489f4801726ec05084210092015c50c800b0cda282c3328a2f01da0cdc2b591130e8e1c3c79f867d144d015e00e9049009203b400586650142108419b8407137615ac33680f10212015c4f98a070cae237a02bd15b1ed6015a078c0a10842101c00e89bb001644ac332866d00920d2c0ac40578212427402b40a18016007489580a5014e02340478fa5046e0284806401d8cbe001c024871f0092001c4af866512ba19b44a880ed0ad600744a540ed8cca002c02480ed039e07444dd80f108420bb419b8111a206256a078c5d7038e029a076c0f10cbe03b2078c5d701e216c42d5919481e3001c024866b12b2001c024895f0cca2574005866d12a21e4433e80a51c82255c0468fa509220c3411c834c81db19b407640bf9c9638f41d08bb8801f3904815400b80920adc0058165030a03c4203841f0842440c0a081c305be0b64169865f017e0564088834b0936003c0ba817a817f27ac5178a0b13ea28c4305831d0bd642e430a90c3076a02fc1a48354828319b432f80f1056e03b2078c00b01e2070c16980a501f6175c048919b196503c600580f10ace0aa404140f18cbe001c024895f0cf20124003800b0cda175c2c989510252066416b866b12ba252c0788958825303ec7914111941e28d41c481408213327c50740bfa20e037c3ae8320805b26ec052808f20560702005c65f0cda3dd415b80490cca02fc203841f084203b4169815913aa27d451889eb145e282c50c8a130c1617ac2e3800b0fb215ac30a87470e921c3c38086e302120fb4690912d144e0df451688e101be4544088823c801701242108f75080e107c076815913d628c451789f5005e27fc4ea8a190bd6282c18e860b1426072c8bd8129067a430c1398a270e8e055406f870111c22abc7d88d21001602741dd8a2d20ee0b140164129a20e452419081291ef105660ac89f3141e277c5088a050c16126c87d8f6b218505660ac89f9146a27c41bd8a170c1642a406f8f7102ea1d7451241598282126c854915b06060c740bf871b139e278c4f082c70df227a20a0c0310e822852076c421000e01244a5895f12a2256418e81ec817f19947ba82b700920a0c14582d31376029405380fb224a0234047866b0ad603b40ac87d913aa27d451889eb141628641a8860b0bd60c7428085c70c2a1d1c39f87490e1e1b1434d86e30c520d5c8968a2d028223844e882a101420f7c513825f086a02fa0acc49b02b227cc5088a07213a103c3a3845f21f628120acc159052e00744fc8a1d0c16103c858429793b60e3486d40ed8fbe03b40dc832085171994141856b056e001c024894b12be25444ae871f003b17ac24d861b00390a0e141906903950a0e2eb85930cca001c024894b12be25444ae871f01e3056424d80f083db001c024840705b6254a0f5c9f1072a277a0e0c36b02b906be783815c82ff280c4f8830b13b905ee7e183cd062905d61b291171421002e0b1905b1ff215547ed903503b617047e8858f00160b2a0a2c31702e903c618e814481db283c0188a35063a0c9a02bd12713f1003e1a689ea800f068c007805701da159c00380f10242079c77e4121a31a3c8c1b0819c81db015c0d1800f01da19b43328049020a38bc15f4105834a2db40d58cea80af003c0d180570ace0aa42ea808381f60a5a003c00f0cca068c7868f51000e00440478f91013e020c0f68f6e80af003c2ea83fb001e029404780dd014e017c0d1866505323d04024866b01de0dbc11b8320801f068c02b800f0376041473c80f0801f015c0d1800f020a03740bd8df1024104160d181051f22024404f872320f600dc0bf410583360a0c0cc400f80ae059433281a300920fec33680dd035e3e448bb8091032a0d8404f80a5020a07040f5823502720e5c01c865f001e06c669f827905163f620d7c0570cca068c024855f035e10841cb83d8835f015c0d1855f014e175c82a839882ff07b404140578cca) (ReplayFast.packedGroup 6 0x39407080e9083e002c06e802b056a440c088800703ee03bc71382b7018203dc203866d010201c40d081130e1244bc0a140e18cbe001c05082191f220c0c00580dd01ca07dc07b84070cda0204038802b017e03a415882b7068a044c0e380f1059a03844df88cf138a271c4cf86090309038627a828301c22c12078c0f9150e05dc4bf40e98baa039600580dd000e028401580bf01ca00340e6801301d208747c882b50abe3e8c1b4839881d3002c06e802b017e175c15a80838ace020a072c00b01ba028401580bf000e089410c85d71f220ad40948fa281c305dc07840a1814e174c05040c5801a08e409b40a1813e02340478efd00163dec053841f018a00ac05f8007228e0ad409091030a2a147c290865f00d217fc07080ef1fba02841bc8237038213e466d815a81c33dec077837912b5031601580bf0016001c0538efd1ef6107c2e8829922ca135c0a585150a9615342a7822b045e04842d2809f06c235ec047808d03de0ccc32f80ef046e3d6c27c918107ca0b0c58e820913823c42015c66501c205a405f800b000e03743368293083e0aec07482ed03da3124132826d010201fc0fb821f03f63cf408985150ab21bd432f84f51c4e0adc15380e5070a3d1c212802b031a03144d4899713622334182829c831b3c04084827302fe0a2c0c6402b89ea00ac084893f050e0a840bf849b128e268a150cf0f17f60eb475b4287854209ca084c109050d0a860bf828b093641b448f428b849a23ba139c4f504e60a0c31a8305050d09b6005816901ba0a4c00380bf01d207b4132809f07ee08ea0f6c0dd04da01fc0f681f684db037404f808f011a03bc01d871683db02e43728f3c81d30a4c00580dd01c2001c1508293083e002c06e8169017e001c0f681f7017207ec13685211c4e0a9c7ba80e501d20e120f6c0e10016037405f800703da147c2938efd02420a2c89942bb8baa0a4a150c29703ee0bcc17b822883db08ac04f820f03d90a4e00580dd02d20a4c003429784560bc411740e18ba6002c003838100f605a403f80e105270734145c0b101dd04260848a870652246a084c32302110a1e4a18b0d06362aea141cbfb037a3c3a13ecafd0652245a139cc011e2a0eb475e40f980622a548548a7c817f4124005c00b15b2001c00580bf225601fc03d80f8847b084c755423193563f0c4cb418d89362bc205fc00b0cca001c0c6807f00f602fc14c80f88287050c53a4207861e2ce2102c305194902fe05f800d031a001c03d800b033d02fe0c68007001619b42e482250432087c0dd8665040a0aec1038607017d0836006823a840f392c7268bb91b62010c6c241ed811a07ba0c6cf7b001603ca078cfc301e1010e02185610319050e4858142835f2a1c534803120be23fa0bbc1af02ed07864c589c712fe27140178992835f042473b815509b61a220c2c15504e505de1268a60821323ac12688ce8017197c103800b02123cdc2ba85d5035d04260f0800b840e19ac00580070212003433680a1137605dc03d807f055a078c0f685d7013a07dc09380f7046e06140df821505da4544780820d14ea0e1417d85210591061615b80710182175c20382df0396440c0c78fdd02da06144ad82871f663d1428c82c9023641bc4a189410bd62b6a0f6c207000e05dc111821d03963e447f390550ba605720bbc2071376042400680a105be19ac0058007013e083c0538efd1ef60234047840701de08dc16284f902c20e04117822d02ee169424183e509620e1c0ad8230834f33a46628d3104fa37e2088ce7d17860e847324109840e19ac00582b7000e0b6416f89bb0212101c0888071010201ec03f8219043e02747c881cb02ca440c1568fdd01823d0c07b816d050e061408d890711d624c419e893a830b2a745348a3b067a2aaa0b6c37302da046c585416d9282124c49d411182da081c4dd82df05b219ac0058007013e3bf47bd9147011a023c07780a1046e1cdc1a281a70396061408841a784260fa41804185a28e08dc27c82c50e6e08ac0e585a522063e547ee815a82db174c084415b926a45140b68b451672376c38640c59356271c46780c5133d03c61268a54818b0c8c015407792fe271c19488ce8017197c005405782b629ba016c02d14fd01160628ade805b29f454680451509003e02b8bc48017003c336800d040e0adc0038185047a01c4040807b00fe002c0f180ef137603040168407013a069c0e281bf042a0bb47ba8153024e03dc11b9151041a0e140f6852100ee0b2417d80f0841b0274056842f15160b2417d81f883db0e1429082c905f60a0a0d3c23d040e003c0c28007010201ec03f800b005a0274203800d03c603bc06089bb00e219b415b8229034e054c11a80f70526072c881818f1fba068403b811301e31c2489780f0834f08f4103800b001e061401682b703da070c0d341ed800e08a404e807f00f600340f180ef137602043368503039608d4881818f1fba0dcc10681ed04be0c6c19482e484bf126c4a3891e841b3fc428b8f45050500b601685d68343140c106400b800e08f403f807b01020614007800d040e16b4111821d1f2241540f180ef137619dc12f800b0ba2072c7f3895a8017140c0d080cb00160b1427c8f111de23adc77f83cb1639097e003807f00f600342e9825e8507126c780848f00ba2c0212fc1e301de)))) (q (q (ReplayFast.packedGroup 6 0xcaa09ec00d000a3dec77e809f011e023406280e1027a3f62070cefd1ef641cc0704197800a0b4c0cb8223043a020404e81cb02da0aec10b8fd905f6011210bc2411fcd065e0028efd013e023c04680c5032e3f640228227042e0bfa113c351044d04f6077895b046e0b1409e82f11bb6126458989470061065e77e8f7b20e60014070cf49067d02b618983b507563a82002c649000a0c54006838d043a020403d807f013a078c15680ad03f6065c8a84005862a00341c6822300f601fc04e81cb03c60ab433080ad024e0da40fd8fe5032603840024351842e08741a88ed2862b19242038389071e0c5417083dd01ba03bc0609039044e01c404081f702ee03dc3308331a25e2b4218ac389071a088c0e5833106290e3e10e838d9ef63bf4839840c87130244120821d013d0c4e5ef8bf107262f3a0a6cd7b0625026e236814d087d025e504809701360e1a1c0c0451e010dee60181ab1b450dc65ee827f174d0db659584c716850dae17f826886d3027455e414da2a611ca087c14d021e0a521b2ccef11a50b3e1678cb30395008e0c78022867b231c46988c9118a00bc46a4185a30a061419e41f585a6072c32481f486af0654170435185a6083c0e5866103e906d60de81b516e1067604f808f033907d677e81f4869b31940b7428583a6408c142434b83960b547f3433d860a002a19bc16d1e921634202433384720ab213ec16d04f90a960ab88f2832f01fc112800d015a41fc0fd865d05c20a9c0cb82fb000a03841524331844a003402881fb0ad23e7421b8004862b3e747a38fe684873fac0e5424183a6440c120423f83960b54659419d9e9206720facf49196505260a4824282a308ec04f4095847e054404a81f485630ac418a833107520ed45e84331862a3aa41d58bf684fb187453c405d939a0ca4469405784fa0572022c0570e120174022405780ba015c384432b86522692193c2fb1f2604342f1431f811e08da18ec48b167d0c66178828d1a7d0c5e647844308a60f54777427d8a9209f218ac3b107460ebc5ec412b8256054a188cd291bee09fc7304263859209ac06c80ee8017002c13140bb817612a213dcb8304f62daa187ca9b11ea0c5c538400b801635dc13b8e2086170c2c186c30d04f61e92186ce1d04ee35c2185ce811bf209fc69842078262081a17ac3d507ce3bea178d0cb21ae3a5c1d08ec685df321c1e98c6c81cf0fcc0738b5507522d42073c3ab076a31b204cc0e70132455a174c6531f310b962fb85fb03b50b6e4bf848f12f90b2e4bd8991119a26c41e089aa858f35d427a41bb8a9a00f20d2c1a501e6036c89a8e2706ce19bc14181bb0e490b0e2498956858315c451942bfa20a256a15dc0b504d506960d280f301ea44d414f809e834b0aec07a82bf060644d40d280c10cc6027c0528071080e01244ac88c10e5e257a15fc35b057706ec00382ba853f04bc006829e85773e444a441bb82ce44d407a809f01e600d403181e28353159402741a58352069407a41a99c4e06a42b38120835303d42288104834b39e40dd4105820a06940d442b19d4e0ac45fe83a517a90ac61d983a71d710aae80e8b7a854b004408a8f22853b0bdc08a42999e8e181c23f427d8aca15fa084c10913d904f609e827d150109967d082648527452c6a1428b9a8a3b0c13f8e088313062453e88f506462a6a143c8ff15662a1c15c8aba85030a0414682771c190a066a5827b1a1d061e0c382808313062457983291229062618d8188849b01241264283800e3fca126c0210f22093c3ee42498cce1984162414791fa241447b8901028e23d20a2c977028a25fa0c6c24d1fe902e60c68248811311c423983c9094e022205ac0b9016a054a139cc6b135a15b44d7426d89ea1302132c987068909661e484710a4e0f0c21f424d849a09641278a3684bf28e41278a96828b26140a288c4849b2a241268a3c84b70cac18f8a8c817b02c405e41c9839230b20c6c573031a2c3a124c18d134107a629d81e8830b46143318cb109e905de0c2817704b2232a102c1d31e960a120f7cd5f1335052e0a5892a83db108c20281e9a04646147f64185830a24720e3c24f14b1035671180d4838315242bf851f22e5068618889450ae623420c6c5710ada268a0c2c8cb049a23b20bbc8cb049e239a0bac51522fd05b629383f482b711cc23884dd087d052e5978aef05722c9200dc55f0ad2006a0a1c44105e904de78981ad1b4104a66cc81ad1de5045e46c89f1062e2772054c36d0151000e13d8002815701240554109a26242ca078c0f111b903e6124817481e30c6417440e989a60bba072c00d0549038627182aa817f149c08b40af8092096a023c4c9008d02865768af0810711c423984e5087d001e3358006805726bc1b889b080170a3413d8d16800f002c0158f870cbe02fc00580dd01c20284003821d1f2200ac11282b5010602bc1668f670cda02044e0837301ca03c408440838ba2020a070c0af001619b406e800701420204038802b017e03a42eb919d01de03cc20381f704ea0ad406082b701ee27041b9910302da038407880e505da3f62078c25f06360ca424d8b1281cb07a45b781bd1a69038618183450226081424d90ba815f197c00380e1001a028400580dd01ca07dc07780af03f600ac07482b5032a107c881866d010202fc08881090142) (q (ReplayFast.packedGroup 6 0xbb479b86550616002c10d805d800e01440d0842301d21c0c7d08158808f0344065800d02a208ec32a840701d6412416f82d903963d0c02f81391fc208dc011815900a23e8480982010062011c20e80e300ba087424982b30311038e0a0821d09262ac4541832311f5011e05e82d4803700fc0688fa908c6119c06580eb040a001c023801b03aa3d1479b81d90a3a038c09c8219031e080c67b82410cde19841a28c490319090621181d304a60b440c6420392f6231426d84d3130a19844bf418f807e03447d480cb08ce118c02381d501d6081479b801b03b23d1428a851d01c604e410c805f046e02747a180f700e20804003824100a233dc0c781a1883a3bac1c2418f880e108c167818f13820b7432e826501d1063e18182b7031e0b4416e833b0341063e1188ad109a605da071c40701d60adc82482df05b2072c02f8237031e014480980e30cc210741a28fa1040200c402e8493156223ec2648aa880bb001c147826f0406017431882511481038e1818407000e08041b980e28403086c100425984fa2dca10dc28505560e7c148420180ba08041358d6c8403080413f8bad0742383a0eac03f019603440a8851d06f1011e075816905a60b1c0a8823b03aa3d0a00dc03f01a23ea42318467019603ac102800704363d1479b81d90a2a14cc28e8047027207c410c81fb003619bc330841d1dd60d141c28c4904b6063200dc00708460b3c0e9825904d2094c00d82d705ab0dcc0a0426999ee0b6c12a425984b2050c1da8268808f01c4003904905be0b640e581390432085c809814105aa19841a28fa104b600c42498ab1150623ec5568aa91522165c02342d586e6096e0a1825b074209a210dcefd02a2059c0b28163228e309c104827105b21e4205ec0bd04350b4e0b482f3053b08ec7a1406b858e3d0c035829c859f0a6404c42c79f42413428c8f2e856740b455842aba1d2302a148cd531dce09fc7094285873a0ed4100827d975209fc5f4426b84fe386a134cd731e3609fc70f425b9c22354413f8ee284b33864788827f1ad509566ce8bfb1b8a35aa123cefd041e105a11fc9cf13b60a8c4f541a186060cb40f082cb20c60cf205cc0b906360682071c1af1f86038c53e41af806206bc55b410b800e44f201fc10b01de036401f800d01b607ec7bd410b9efa3cdc7be803f001a00e4156806301de036c06c845b1c9e0d9c7bc820502160b648bd836b030e0be408680391e5e14541c5821d0221042e01f8205191a393c22d836701de03647be800d00720ab4031836b030e036c024810b12950896855895c84030aac1da839d16e500fe07780db01b2116c112855b007e0802112c22505b203bc06d80d908b6393c1b3809f208200e428c851d057607ec156806304e106be2b681ae844b081422d8e4f01de0d9c06c80db1ef2027c8208f370a2a146428e918d07160aec0fd8cf71a32065a111c9af0926269a110c049220d08761aa83b5073e39a210dc8ff1566131c54a420588d6155c7a28f7c8403058c2e081fb013d07fe8ac8ad30c3100768258fc30a1a007456241df83be39720dac1b51f1906b61bd81bd035a2e420facbdb174e2ef40018b9683bf3b1c7058dcb00063b1203ac30b059201d20dcc2810621067612d8306833729a43128aaa832f01244a5416d8092253c4af894d005e25720a2c2c70689050e5be8c0704fe2eba074c0e9060a24a44a184c51279042e3928cf6808706ac02140e981d2042a001c1ff000504f600387b08087172c0214127806a049a08cc49705cd043e1429185040904360788a6f05fa277a011c1df0045038601d907e816b02d4134407581c201d48858ca6821711741b640b795d62452057c0b7015e2482071c4d311e502f605e904681c333141488d30817b12e426988fc816f131c26d8b06815f131448c405d95b6300202dc18d048e050c13580bd03dd015e83982b2800b001402d805705be001402d85490af615940ae405b85620016002805b0c920f8202dc00507c200143108005071a198404e854900fe01ec2bd8565001a108c1b48fe5021e15242bd85210c86191c0a98f43095e02dc071825907d50016002866900b6089400286671da5016e002866700b601740b6809d01020874111800d000a108c0e980e105a6157c7ec8337015d03b60bb82271fe9038621181d3013a020416a834b1fb2011415d82fa815f0c640c6405b800a016c02e8ed3083a083c04f8f4900963f6410082df20723f440bb811904f1016e002805b00ba3b4c20e820f04fa027c7a4818d00960c647ec405d8cba001202dc65d00b63bf47a4823e80b720946248380800b001402e82251ef63bf4839820f04360884331835303e203840ce8f4904fa33dc19f82f11a7e01642a2900f02e21a8435d80af0466016c08540e1841e3bf47a482ce80bb001433185930cde0384111821d01023d2404e8f9102da09f416c82d10576066c17d8cf703c203b48a4849b00ba00c2076c30b0289038612a8005800a03b411082251ef63bf404f808f011a038408680d506c206348398f4907ba09f4812812105e206e46098742821b3bf47bd836103e9038611280e081db00140068197027a088c10e808100f601fc04e81e305fe3f640a980ed05c2011415382fa81db02048a88cf703f6043407642ff8482157c169c17719ee063478082278636) (ReplayFast.packedGroup 6 0x1ec10f9135033e02940b2912b080e04143b380b70cd2198c337832d03c21cbc3db40b7a2560352050c16f018e1afa045c02d0012028c0509121226a03cc71381a5046a3e44331808b065e0d1a050c02d06920024051800b224244d4713823504e2084471b864b08d901be003836900c306a410b81ce805b03d4004c0a30016001c0048005005a0166075803381a204e2016c0070016002400280fc80130d64004401980a60b2c0f0912f06c9002600c800901d6028c005802103ee41cc0bd402183ee0ac2007d1551fde0dc412c827f072229ca004c0190012003c17080a301f6101c06580c1043201fc03880070292199c1ee817701ee0cc2007c01901d6002415b82df0042070c00780cb014601fc003909f0539003e01080a300f601fc065814f052a11f407d80f70346030410f81f100e2002c2208007213e15ec11b85330a32152c02091512022003c1a281150cc2138c255842d006600b46ae814300de028408d892d09262492019c37301d100b60cb8087028602ec030400f814601ec0038021213e08dc02080fb08fa03dc10c90970ad6068c060821f03e20c0c038800b08820b8c19a811300b210740e38475016e12d42308033000e003c0a381230d1a19fc38886dd003639dc016403381ae040c5bc8b6b16d200cc5ba4103875600a46b783d31ab5035e6a08d3d19fa343c019ce47203e3f32007c19702be00cc34e86a50e0a1a0437686bf001e0d7c5f58fcd175502de84b80a300e2002c220846d084a02dc003814701ae357454d8a7d05722a4a06bc16f0d3a1a9479d86810d7e040c09e80d707c60f445f9413d972e391c5e74103972230145cf823303ad03a612a80e91aba2dec0148d4281d305bc35286810d7e2f5403080d6816f001c0a1806f017635740a580b702360c2205dc197010e0eac1f1800e80df0a4c0308029010e2dea030c3e303c90166211809902b100860d180cb0146086410f807b03e2002c22085350396059411b81cd1e46064c028847d00420d14171811300c210741e2806f08d21194013c95b1fde01640568e470d6e3cec383869d02be05c4013915517ae10ac5e9406f801614d44ad8fef00b208041a680ac80c30d1408980a30016001c0a280e900c226242ae836880c305042368425040205fc14340218146032c0e6807b0016001c330833508460454271802108ca0d741724021800e11b405d83688033002400c832d0cc60b7416c8f790016028c03f807b000e0ab428e8021200a0a242f087a70f2a04f43b387b30f6e1e6c25a84ff0c1217147e040198146002403f807b00320ab400380d48033028c004821f00fe01ec00382df055a0594008d09f039500260038009029e0234047801101a2040c11b816700d609c2008c45b0013028c03780611e86028c0378061001600243b08063002202f413882dd032a0292004c0a300c6018400c800900160b6413883410bc60844169847080df028c175806e81570ffc5f68b8f17fa2ffc11980aa805300a41ba86e900a9076675c83ff17aa3aec0218d8e832f0dc40138fe88323256c100837280df3de403783590321065639280ef1ef2002c003858319ee065c0ec89c10cc210741cd819516ca01241618ac083b3160c6f0802f19c9064617080898cba0d22037c2d906820d24051800b000e03bc72780bd01b2036c1808167055a00dc05281670cc20b7c211809703aa101403780890b22064417241d583961c0c3699056812f3f3c04b8242838f3e748c481ca833b001c33085bc831f06740f540a381462b62017c22521560b02015c2730056063c017825e831f071c596402f831e093c52d8a43005e29120c7cb2f159e00bc570402b8056259c6f382331b4903fe46b88c111c2238c15188da81fb0ba42de40a39efa034406581a1031e0b7416c8f7d0196034400380fd0cc2160c16c82d1000e091c0a88cf702ce334c051916e81fb063c7be80cb01a2030407e800d02a103f616e82d9000e0c0c0538151080e401414487ad0ece03fc3d5813f0f3603f408f84d30f3d063e7be80cb01a2063c0d0c16302a102fe05f82ef05ea0f6c750418f9efa032c068800b031d0656111895a8287095414583ab0285063e0038efd02a2059c0b4800d04e20014115415989ea026a00ac015071505367ce814d070a14848634111839605940a840bf9e620bd464d40bd81de037405f826280d70b64126405d800e425201cc1950569002e02e803900163cd4035400b80ba002c07980db01b207ec28e8f4480d7002c0d2805d00163cdc0e8405d95b2002e005805d00f201f406782ad0042058c0b280811e6e072c67b813d04961e4202ec00b007f033c7be400b807e0344065800b014a08ec28e8f2e80a725fc4bd912f1189011e0bb83dd09a62b4200dca41157e0944546400f97662e0413f8c0c801700fc2318467019603440758fa9003600340a8823b05da002c03582290271002e01f80d10196006c00681511e8a145c299851505da3cdc11d820508ce3ea432a846301d6001c0238f4300be04e47f0823703e2002c02e901300a6003c0ac9013017a3e84088821d06e60b74022411184de044431b830f120a134c55d400f800e050400781598cde199c1ab818c801f0dcc16e800f01c701145a0818c80bb001c028805d041209544c2897b1302165c78c83b51809002e7a285170a2a))) (q (ReplayFast.packedGroup 6 0xb8c169811304ea01b401c818d07ba05341008b5912b611a423280ad004e0f4c0da401b8026001c00580190182028c00091110012037402f807105620084203842301aa03dc11b801d1e02006c10a81d315a205dc023811c8037001c158842300660adc011801a80670e0c413402393820dcc67b81b5054e014405483ab04ee455200dc0070562108c203895b00a20e0c00d401d860608640e98ad102ee011c08f401b800e33dc381801b15a205dc0c6916b063602e44ce904b1345006e1188ad120c605da00cc00101ba028c019801388060002004d0490003028c00e807b00120034003819f0002004c31085828027028c00e8013042a0004004800d00fe01ec15680cb0476002c0cf81e31e02008405a801908ca006c30382991fde256c30e82e10cde0dcc4e082770366455200dc0190146007403d8009001a067c30e801300120034051801d00fe01ec15680cb0476002c0f18021016a07a410a8cf7003211942348f01033e0004170866f0cc601dc77584ab060a270415040198012002c78080a3003a004c10a8001001a01fc03d82ad019608ec003819f000a00643038b6512b60bc418c863300360b7432e80e280370b84018866f0cc6126c55d40198026002400680a3003a01fc03d82ad019608ec00581e3004202d407b8f01042a00040e684070182001c0cf807119ee006416e865d1eea03b200cc2e10cde198c03b8053030a0062009c0010146007403d8009001a01fc15682370082032c0e680070016067c0028441045206047e4851905923c04001895b0c0e40440ec80ab005206f40d58d9e8003028c004800d003a01ec0cf82d905be068c03f82ad046e010406581cd000e002c00281e308820004330841d002605e410a81bf05363c0401080452066022c036802900060844287846c8007006c1d483ab1742302460580031761006e0ef83b503ea2f72009c01d00120034051807f00f60ab406581cd00021074330819f05b20b7c0d18237008208ec003800b000a078c0f8844104521694009856b03861b4c6ff829522a20b240ed8f83038e14cc5458f750046006c02c830a8037062400d814706464644544402380ea008c1d58bc117922dbc1e9808680472ef469481970141004e114800d000e3c040e5818900a2008c5b2895b015a0f5c1e9801308d206da009c31905e218cc00d400181460024006801d00f6067c16f807f055a032c0e6823703c607c40058007084602640268179042a06fc14d915107f2000423484650116004a000c00b0146007403d8009001a01fc0f1819f05b20b7c0d182ad046e010406581cd0476001c00281f108820184481821105760b8c2ec86710c5e00a400080551e3e2f7429b8bd880ab01541d48ba1181201bc5f84055972e2f645c58bcf0ac20402000c3b507563b1c6e58d911d623a8476290590a7a1adc35a87070d021cac02a85f10002124c1b1402983b202ac78f83ad00523c4c1e98ef280c3001c0308670809b0074004800d014601fc03d82ad019607340038423033e08ec11b800b000a078c114804d1aca0e0c164813b03d90136004800700160074051800d00f6067c002822905be01fc15680cb039a08ec0f1804d1c6e026c14a9186813700340e58f9d004607b2026c009000e002c00e80a3001a01ec0cf8005045207c403f81e3055a032c11b82df039a108c04c81a3080e010411d8441017a15ac0e186d31bfe0a5438191511fe20b242bd837d07f24614299809b096a01341b9805980b20eac140404d861a01341dc83b70142040a05ec021039602d47ce81908133068c020800d0476001c78081c5038637fc14a8099059215ec299854b00ea0dcc0dc83ab174901d66988bc300ea028205ac2f70169004e009915103f20fe4255408b864e39242ff406f87a60dfa032cd931d8e2f740218dce80c3195417d84e303f1013637886f30e161c84282819a803b013400e913501ea028c89082350cfa389c0d2806101e64494004835b001a067c032800b000e01240378661033a03e40848b64809b007489a80f50146448411a867d1c4e0694030800901a2002c0d28fd904ae464c026401d80120034051801d224a0294077805f063d016613d8277051a2ed2016c0f9031d0076051801d1be2028c01680df00663de2016c0a300b2028c00480ef01b2007404e800b000e02f401682dd0cde42fc331826d230a02dc78080490c0e0914883811706de022a016c009003a0b84077800b000e0a0c310918d0c0e05d432e802c8177001c14189490c0e043a00ec009003a028c8bc800b0176037c0638f788177028c01b85c10a3214548219179001602ec07580c783ce008205dc0a3001a002c00380ef1c9e0ab406c804f00ca056c1b4401d803a03440758139014502de110895a803b0b6416f80a30012002c0038f7901de036406d8097003a19840ce802d1bfe3e0c0ad402d83622d940248108803b0adc01682a9005a0124883801c805b001c016408b830e26247bf816c803b001c6ff856b080e027415d808b003a012405d8911121e03c448680b713e502ee05d8a0b145e23840aa81fe81773f0c50689f3141e02de15e89fa803b043401881af1f860a9400e408b800e0bec0ea8422805b072c7ce83990362101c024803113ce27b44f588d913b618342b690ae801300b406080090606028c03880070116) (q (ReplayFast.packedGroup 6 0xc003809f011a023c22d824d0471002e0058003013e3bf4046808f0189002e001800b000604cc7be400b80162b5a002c00900060004003809f1ef602340478f7d037603340648017047214ac895800522e601a40394005800a451a007c0c900250026001800f010201e403e80010012032414f81e719c22f940068332801307f4007809d0006000400e80150006003c040904300f201f40038011055a03bc006806b00120352008c00f0006020403c807d000e004400c40158002003c04e800300f201f400d801d055a3de429280148037003c04e80030002007400d8001001e3e9c001808100f201f400382ad1ef203bc0b1852f001a388c03580dd0012016a00dc00f0006004404e808100f201f4000801b003b0a7c093401b800e00661268260801f003c0018f7d0192033404f8001226a08ec28e852f0c3a180a007c0031efa0324066800f013e054404985250095003e00780031efa0324066815102ca058c0b48cf704021e52007c0031efa0324066800e802f04cc106812a80270a7c0938ce10419002e06480cd00150046001912b03a2097401d80c90022003c06d83de8023000c06480cd001607cc007c1a10221002e001800701020abc0a8400980063dec0e581650259000e004800b0a9a000c00080a5007a116a005c00900060294047809320560572004c00900160004806800303f9002e00180a68013000c000882906ee0ac2001c003226a03d4000817d15b1000e00080031f4e00a2001c00f0012000400380030b0642fc19c91110c3e098c00881c1001645e47bc8e4f024a06a41f58b6503162794551859b151d0046003913a801705f404f4003801e002415b8001000e000c00882dd1be219bc0248321005e40c40054011800602740078013083a2ad400880011ef20e1c33380328027000c007801701d6004a00bc009001e3de4077801701ba001c14186750846022405d401785063e7405b4003801e002400b866f1ef603bc73c82dd0092000a00bc00f0012042a008c0eb03ce054a007c0090002001c007809d00f601fc0be82ad1ef2393c292851d1c46013c2bf801f0cc6006a007c0070012003c2c1866700b9003e00b866f000e001400c822f002e10747be80eb0032001c0028009003a027c1078007029e08ac2d2800f00ae004200ec0170012199c170401187ba039c4ad801116c9005e04f8f7d0032083c00380050012101c042814f011a024c115822f06b20c0c000873b01d60adc003801d2222066467b8017090a0df40f7817715a2055c2678ca513322cc44d040178002001c02b8021002d0076000873b01d60b840078057005900661078007000a00240008f7d03023e143a8803b01c2417428a851701a6053c04680930242012c059913f042601a401182d105ba198c196802b017e009400e801880470004003895b07ba00740f7402182e62b42008c3db0159003e7a3834f0599002600080211f4e0004010809d02fa3de407780db20920044018809705be0b640038035004600240838661004d00260be8f7901de036c04b80d91c9e0b7c16c800900920dac007402381de3de404e8001000e00dc01140358002008404e817d00220b641a486610042000404e817d00223de407780db209200c404b82df000e00d401bc4230e060aa405b40359c9e03bc7bc82df05b200d46ff86d304c6415c138403581b6025c16f80b6804703bc06c8e4f1ef20024024836b004500c60be8e4f1ef20b640b191792086060c01b8519055a098c1f58063031609c417c89fd1e01004607780db01b20b7c00381fb02ca058c008402d92b604c4103914506390086000802100533dec0b04027805a3c02010c05d083a009c0188035209200040038efd013e3dec1b0808f004200a416f82d90092003e33082c5077a003c1854035801a0b7c00091791dfa027c22d803b1f8e08ec28a80b3067e404c019c049057d00c6013805d083a0b640038005045a08bc2d281c50a1e0f9433081891e01009e02e82d9004e19841a44027a092001c04f800508b6009c10582971205009e04f845b011e3bf40038005041e017420e82df0002009c11585a50a1e0f94258866104922c740148fdd00622a4421c8a9b151e109c5494031801e29ca014d02b0485003e7f7816b001d009e77e805d05b2198411e401d9d920c5c00e81c880470ef419281a68043116c13180b10a4e019c1b5401d9d9201942228eb11b8e010c5e94017936e26cc4b589b522d6005a00dc1ef02ee0634061827880332cec4dc4013806a04e2005c95d12962554460811912b1000e003802f056e027c04880a7080e00041688247000603fc67b895912aa04644ae4009a0ae099c29382ba800700c411f894a800300040678007000601f403c8081055a093400080cf000601f403c82ad0eba03640058f7901ca04d4260813f01ea14bc041808105b219141a14003807e00060008007001244442c18001087a000406e80f30036198400980070016006400280cb014601fc004800101ba017c22082b10042107406a8237003a087c10a81811f923c0428b804503120f1c089802300060a9c04a8177031a0c6c113850f015e06b2011c04112b601440ec802902520f4c09b401d800e001400e8f01045201140ee8177031a0ca418d822714a6093c588401d800e001429a802100fe07c42208219068a) (ReplayFast.packedGroup 2 0x30002001403e800f01ea00140018001000e032414f8ce1024e003400540078006001403c807d000e003415640078006001403c807d0012001c156801105be427a008c003000a020403c807d000e04bc12682ac8017000c046808f0472116a002c0050016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24578 : (runProg 6 (evenMask 217) (s24578,get4 s24578 0) p24578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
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
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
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
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h68 h72 h76 h88 h90 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u100 := (R u36 Z1818 36)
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
  have good : Claims4 f s24578 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4362,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1086,Z5361,Z1086,Z1086⟩,⟨(R (R Z2027 u111 111) u119 119),(R (R Z6877 u68 68) u108 108),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R Z3014 u90 90),Z7588,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4608 u102 102),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1298,(R Z5535 u90 90),Z1298,Z1298⟩,⟨(R (R Z2237 u108 108) u111 111),Z7010,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3357,(R Z7726 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z630 15),(R Z5112 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5741,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7195,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3686,(R Z7824 u108 108),Z3686,Z3686⟩⟩,⟨⟨(R Z914 u90 90),(R Z5232 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1784,(R Z6762 u68 68),Z1784,Z1784⟩,⟨(R Z2697 u100 100),Z7331,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4410 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1120,Z5399,Z1120,Z1120⟩,⟨(R u72 Z2076 72),(R Z6912 u108 108),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u128 Z3115 128),Z7629,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z4680,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1364,(R Z5564 u90 90),Z1364,Z1364⟩,⟨Z2317,Z7042,Z2317,Z2317⟩,⟨Z3491,Z7745,Z3491,Z3491⟩⟩,⟨⟨Z695,Z5147,Z695,Z695⟩,⟨Z1515,(R Z5803 u102 102),Z1515,Z1515⟩,⟨(R u113 Z2531 113),(R Z7233 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3761⟩,⟨⟨Z969,Z5265,Z969,Z969⟩,⟨(R u36 Z1828 36),(R Z6790 u68 68),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2775,(R Z7390 u108 108),Z2775,Z2775⟩,(R Z4220 u102 102)⟩⟩,⟨⟨⟨Z88,Z4464,Z88,Z88⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z5430 u90 90),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2136,Z6971,Z2136,Z2136⟩,⟨(R Z3203 u64 64),Z7665,(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨Z459,Z5057,Z459,Z459⟩,⟨Z1401,(R Z5586 u90 90),Z1401,Z1401⟩,⟨Z2354,Z7119,Z2354,Z2354⟩,⟨Z3564,Z7764,Z3564,Z3564⟩⟩,⟨⟨(R u15 Z727 15),Z5188,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1547 u90 90),Z5864,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2548 49),Z7251,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3859⟩,⟨⟨Z1000,Z5301,Z1000,Z1000⟩,⟨Z1897,(R Z6831 u68 68),Z1897,Z1897⟩,⟨(R Z2805 u102 102),Z7443,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4522,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1236,Z5505,Z1236,Z1236⟩,⟨Z2169,Z6992,Z2169,Z2169⟩,⟨(R u128 (R u127 Z3293 127) 128),Z7696,(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨(R u79 Z550 79),Z5084,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1442 u90 90),(R Z5677 u102 102),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2378,Z7159,Z2378,Z2378⟩,⟨Z3618,Z7792,Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5208 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6743 u68 68) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),Z7270,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3885⟩,⟨⟨Z1053,(R (R Z5331 u90 90) u102 102),Z1053,Z1053⟩,⟨Z1940,(R Z6849 u68 68),Z1940,Z1940⟩,⟨(R u113 Z2946 113),(R Z7481 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4374 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1090 24),Z5366,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u36 Z2031 36),(R Z6881 u68 68),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u63 Z3024 63),Z7593,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4624,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1303,(R Z5539 u90 90),Z1303,Z1303⟩,⟨Z2243,Z7014,Z2243,Z2243⟩,⟨Z3417,Z7730,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z647 79),Z5127,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,Z5747,Z1503,Z1503⟩,⟨(R Z2477 u64 64),Z7200,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3710,(R Z7836 u108 108),Z3710,Z3710⟩⟩,⟨⟨Z940,(R Z5238 u102 102),Z940,Z940⟩,⟨(R Z1814 u100 100),(R Z6768 u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2707 49),Z7353,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z4182⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4415 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1124 u88 88),Z5406,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2107,Z6916,Z2107,Z2107⟩,⟨(R u63 Z3127 63),Z7641,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4692,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1375,(R Z5572 u90 90),Z1375,Z1375⟩,⟨Z2339,Z7050,Z2339,Z2339⟩,⟨Z3498,Z7751,Z3498,Z3498⟩⟩,⟨⟨Z703,(R Z5161 u102 102),Z703,Z703⟩,⟨Z1519,(R Z5811 u102 102),Z1519,Z1519⟩,⟨(R u113 Z2535 113),Z7238,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3765⟩,⟨⟨(R u24 Z975 24),(R Z5280 u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u36 Z1832 36),(R Z6809 u68 68),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2779,Z7412,Z2779,Z2779⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4478 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1184 24),Z5456,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2144,(R Z6977 u108 108),Z2144,Z2144⟩,⟨(R u128 Z3218 128),(R Z7678 u108 108),(R u128 Z3218 128),(R u128 Z3218 128)⟩⟩,⟨⟨(R u76 Z486 76),Z5061,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1409,Z5606,Z1409,Z1409⟩,⟨Z2358,Z7128,Z2358,Z2358⟩,⟨Z3575,Z7768,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z735 15),Z5193,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1552 u90 90),(R Z6714 u68 68),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2568 113),Z7255,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3864⟩,⟨⟨(R Z1018 u88 88),Z5310,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z1922 u102 102),(R Z6837 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2859,(R Z7448 u108 108),Z2859,Z2859⟩,Z4272⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4534,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1282 u90 90),(R Z5517 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2181,(R Z6996 u108 108),Z2181,Z2181⟩,⟨(R u128 (R u127 Z3297 127) 128),Z7702,(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5093 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1465,(R Z5719 u102 102),Z1465,Z1465⟩,⟨Z2386,Z7171,Z2386,Z2386⟩,⟨Z3633,Z7799,Z3633,Z3633⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5214,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6749 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z7282,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z4124⟩,⟨⟨Z1071,(R Z5335 u90 90),Z1071,Z1071⟩,⟨Z1944,(R Z6855 u68 68),Z1944,Z1944⟩,⟨Z2977,Z7567,Z2977,Z2977⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4386 u90 90) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,Z5372,Z1095,Z1095⟩,⟨(R u36 Z2036 36),Z6895,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3086,Z7601,Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4656,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1308,(R (R Z5553 u90 90) u102 102),Z1308,Z1308⟩,⟨Z2248,Z7026,Z2248,Z2248⟩,⟨Z3454,Z7737,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z659 79),Z5136,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1507,Z5751,Z1507,Z1507⟩,⟨(R u49 Z2510 49),Z7218,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3733,(R Z7845 u108 108),Z3733,Z3733⟩⟩,⟨⟨Z950,(R Z5249 u102 102),Z950,Z950⟩,⟨(R u36 Z1820 36),(R Z6775 u68 68),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2745 113),Z7359,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4426,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,Z5414,Z1129,Z1129⟩,⟨Z2115,Z6935,Z2115,Z2115⟩,⟨Z3194,Z7646,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z440 65),Z4708,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z5576 u90 90),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R Z2345 u111 111) u125 125),Z7096,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3517,Z7756,Z3517,Z3517⟩⟩,⟨⟨Z715,Z5168,Z715,Z715⟩,⟨Z1530,(R Z5816 u102 102),Z1530,Z1530⟩,⟨(R u113 Z2540 113),(R Z7243 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3823⟩,⟨⟨(R u24 Z981 24),(R Z5284 u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u36 Z1836 36),(R Z6815 u68 68),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2790,(R Z7429 u108 108),Z2790,Z2790⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4492,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1191 24),Z5462,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2149,Z6983,Z2149,Z2149⟩,⟨Z3222,Z7685,Z3222,Z3222⟩⟩,⟨⟨(R u76 Z500 76),Z5070,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u76 Z1426 76),(R Z5623 u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2362,Z7134,Z2362,Z2362⟩,⟨Z3589,Z7775,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z751 79),Z5197,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6721 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),Z7261,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3874⟩,⟨⟨(R (R Z1022 u68 68) u88 88),Z5316,(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z1929,(R Z6841 u68 68),Z1929,Z1929⟩,⟨Z2897,(R Z7456 u108 108),Z2897,Z2897⟩,Z4288⟩⟩,⟨⟨⟨Z247,Z4542,Z247,Z247⟩,⟨Z1289,(R (R Z5523 u90 90) u102 102),Z1289,Z1289⟩,⟨(R Z2186 u108 108),Z7000,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u128 Z3316 128),Z7710,(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z5103 u90 90),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1478,(R Z5723 u102 102),Z1478,Z1478⟩,⟨(R Z2396 u102 102),Z7180,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3652,(R Z7808 u108 108),Z3652,Z3652⟩⟩,⟨⟨Z887,Z5220,Z887,Z887⟩,⟨(R u36 Z1725 36),(R Z6754 u68 68),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u36 Z2666 36),(R Z7286 u108 108),(R u36 Z2666 36),(R u36 Z2666 36)⟩,(R Z4136 u90 90)⟩,⟨⟨Z1076,(R Z5339 u90 90),Z1076,Z1076⟩,⟨Z1978,(R Z6860 u68 68),Z1978,Z1978⟩,⟨Z2986,(R Z7573 u108 108),Z2986,Z2986⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4396 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1110,Z5393,Z1110,Z1110⟩,⟨(R u36 Z2047 36),Z6906,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z3096 u64 64),(R Z7623 u108 108),(R Z3096 u64 64),(R Z3096 u64 64)⟩⟩,⟨⟨(R u79 Z344 79),Z4668,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,(R (R Z5557 u90 90) u102 102),Z1341,Z1341⟩,⟨(R u36 Z2256 36),Z7032,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3465,Z7741,Z3465,Z3465⟩⟩,⟨⟨Z688,Z5143,Z688,Z688⟩,⟨Z1511,(R Z5797 u102 102),Z1511,Z1511⟩,⟨(R u113 Z2527 113),Z7224,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3756,Z7849,Z3756,Z3756⟩⟩,⟨⟨Z964,Z5260,Z964,Z964⟩,⟨(R u36 Z1824 36),(R Z6784 u68 68),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2768,(R Z7372 u108 108),Z2768,Z2768⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4448,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1141,(R (R Z5422 u90 90) u102 102),Z1141,Z1141⟩,⟨Z2131,Z6942,Z2131,Z2131⟩,⟨(R Z3198 u64 64),Z7652,(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨(R u65 Z449 65),Z4716,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1395,(R Z5582 u90 90),Z1395,Z1395⟩,⟨Z2350,(R Z7102 u108 108),Z2350,Z2350⟩,⟨Z3525,(R Z7760 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R Z719 u80 80),Z5177,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1540,Z5848,Z1540,Z1540⟩,⟨(R u49 Z2544 49),Z7247,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3842⟩,⟨⟨(R u24 Z987 24),Z5295,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u36 Z1843 36),(R (R Z6824 u68 68) u108 108),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2801,(R Z7439 u108 108),Z2801,Z2801⟩,Z4252⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4508,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1200 24),(R Z5479 u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2153,Z6988,Z2153,Z2153⟩,⟨(R u63 Z3238 63),(R Z7692 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5074 u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1437 76),Z5659,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2367,Z7142,Z2367,Z2367⟩,⟨Z3613,(R Z7787 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z768 15),Z5204,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u128 Z1645 128),(R Z6731 u68 68),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2576 113),Z7266,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3878⟩,⟨⟨Z1046,Z5326,Z1046,Z1046⟩,⟨Z1933,(R Z6845 u68 68),Z1933,Z1933⟩,⟨Z2912,Z7471,Z2912,Z2912⟩,Z4298⟩⟩,⟨⟨⟨(R u72 Z275 72),Z4552,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1294,(R Z5530 u90 90),Z1294,Z1294⟩,⟨Z2192,Z7006,Z2192,Z2192⟩,⟨Z3324,Z7716,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z619 15),(R Z5108 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1494 u95 95),Z5731,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2400 u102 102),Z7190,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3680,Z7813,Z3680,Z3680⟩⟩,⟨⟨Z903,(R Z5224 u90 90),Z903,Z903⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6758 u68 68),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2691,Z7290,Z2691,Z2691⟩,Z4148⟩,⟨⟨(R u24 Z1080 24),Z5351,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2004,(R (R Z6869 u68 68) u108 108),Z2004,Z2004⟩,⟨Z3003,(R Z7583 u108 108),Z3003,Z3003⟩,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4364,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1087 24),Z5362,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z6878 u68 68),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R Z3015 u90 90),Z7590,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4610 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1299,(R Z5536 u90 90),Z1299,Z1299⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),(R Z7011 u108 108),(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,⟨Z3372,Z7727,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z634 15),(R Z5113 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1500,Z5742,Z1500,Z1500⟩,⟨Z2454,Z7196,Z2454,Z2454⟩,⟨Z3688,Z7828,Z3688,Z3688⟩⟩,⟨⟨(R Z915 u90 90),(R Z5233 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1809,(R Z6763 u68 68),Z1809,Z1809⟩,⟨(R Z2698 u100 100),Z7333,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z4176⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4412 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1121,Z5401,Z1121,Z1121⟩,⟨(R (R Z2077 u100 100) u102 102),Z6913,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R (R Z3121 u108 108) u123 123),Z7631,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4684,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1366,(R Z5569 u90 90),Z1366,Z1366⟩,⟨Z2318,Z7043,Z2318,Z2318⟩,⟨Z3493,Z7746,Z3493,Z3493⟩⟩,⟨⟨Z696,(R Z5158 u102 102),Z696,Z696⟩,⟨Z1516,(R Z5807 u102 102),Z1516,Z1516⟩,⟨(R u113 Z2532 113),Z7235,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3762⟩,⟨⟨Z970,Z5266,Z970,Z970⟩,⟨(R u36 Z1829 36),(R Z6791 u68 68),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2776,Z7392,Z2776,Z2776⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4468,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z5434 u102 102),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2138,Z6972,Z2138,Z2138⟩,⟨(R u128 Z3214 128),Z7667,(R u128 Z3214 128),(R u128 Z3214 128)⟩⟩,⟨⟨Z478,Z5058,Z478,Z478⟩,⟨Z1403,(R Z5599 u102 102),Z1403,Z1403⟩,⟨Z2355,Z7122,Z2355,Z2355⟩,⟨Z3566,Z7765,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z728 15),Z5189,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1548 u90 90),Z5865,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2549 49),(R Z7252 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3860⟩,⟨⟨Z1005,Z5307,Z1005,Z1005⟩,⟨Z1911,(R (R Z6834 u68 68) u108 108),Z1911,Z1911⟩,⟨(R u63 Z2814 63),Z7444,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4524,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1260,Z5506,Z1260,Z1260⟩,⟨Z2171,Z6993,Z2171,Z2171⟩,⟨(R u128 (R u127 Z3294 127) 128),Z7697,(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨(R u79 Z551 79),Z5086,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,(R Z5679 u102 102),Z1447,Z1447⟩,⟨Z2380,Z7162,Z2380,Z2380⟩,⟨Z3619,Z7793,Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5210,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6745 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z7275,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3886⟩,⟨⟨Z1058,(R Z5332 u90 90),Z1058,Z1058⟩,⟨Z1941,(R (R Z6851 u68 68) u108 108),Z1941,Z1941⟩,⟨(R u113 Z2947 113),Z7484,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4314 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4376 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1091 24),Z5369,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2032,(R Z6882 u68 68),Z2032,Z2032⟩,⟨(R u63 Z3025 63),Z7594,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4628,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1305,(R Z5540 u90 90),Z1305,Z1305⟩,⟨(R u36 Z2244 36),Z7015,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3418,Z7733,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z648 79),(R Z5129 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,Z5748,Z1504,Z1504⟩,⟨(R Z2478 u64 64),Z7215,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3716,Z7839,Z3716,Z3716⟩⟩,⟨⟨Z941,Z5243,Z941,Z941⟩,⟨(R Z1815 u100 100),(R Z6769 u68 68),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2719 49),Z7354,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4416 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1125 u88 88),Z5407,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2108,Z6919,Z2108,Z2108⟩,⟨(R u63 Z3128 63),Z7642,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4696,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1381,(R Z5573 u90 90),Z1381,Z1381⟩,⟨(R (R Z2342 u111 111) u125 125),Z7052,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3501,Z7752,Z3501,Z3501⟩⟩,⟨⟨Z704,(R Z5162 u102 102),Z704,Z704⟩,⟨Z1520,(R Z5813 u102 102),Z1520,Z1520⟩,⟨(R u113 Z2536 113),Z7239,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3774⟩,⟨⟨(R u24 Z976 24),(R Z5281 u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u36 Z1833 36),(R Z6810 u68 68),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2781,Z7423,Z2781,Z2781⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4480 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1186 24),Z5457,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2145,Z6979,Z2145,Z2145⟩,⟨(R u128 Z3219 128),(R Z7679 u108 108),(R u128 Z3219 128),(R u128 Z3219 128)⟩⟩,⟨⟨(R u76 Z489 76),Z5062,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1412,Z5607,Z1412,Z1412⟩,⟨Z2359,Z7131,Z2359,Z2359⟩,⟨Z3578,(R Z7771 u108 108),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z741 15),(R Z5194 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6716 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2569 113),Z7256,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3866⟩,⟨⟨(R (R Z1019 u68 68) u88 88),Z5311,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z1925,(R Z6838 u68 68),Z1925,Z1925⟩,⟨(R u24 Z2872 24),Z7450,(R u24 Z2872 24),(R u24 Z2872 24)⟩,(R Z4278 u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4536,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1285 u90 90),(R Z5518 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2182,Z6997,Z2182,Z2182⟩,⟨(R u128 (R u127 Z3298 127) 128),Z7703,(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨(R u76 Z594 76),Z5098,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1469,(R Z5720 u102 102),Z1469,Z1469⟩,⟨Z2387,Z7176,Z2387,Z2387⟩,⟨Z3635,Z7801,Z3635,Z3635⟩⟩,⟨⟨Z864,Z5215,Z864,Z864⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6751 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R Z7283 u108 108),Z2647,Z2647⟩,Z4126⟩,⟨⟨Z1072,(R Z5336 u90 90),Z1072,Z1072⟩,⟨Z1948,(R Z6857 u68 68),Z1948,Z1948⟩,⟨Z2978,Z7568,Z2978,Z2978⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4388 u90 90) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,(R Z5386 u102 102),Z1107,Z1107⟩,⟨(R u36 Z2041 36),Z6901,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3087,Z7602,Z3087,Z3087⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z4660,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1309,(R (R Z5554 u90 90) u102 102),Z1309,Z1309⟩,⟨(R u36 Z2250 36),(R Z7028 u108 108),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3456,Z7738,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z660 79),Z5137,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1508,Z5752,Z1508,Z1508⟩,⟨(R u49 Z2524 49),Z7221,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3735,(R Z7846 u108 108),Z3735,Z3735⟩⟩,⟨⟨Z953,Z5254,Z953,Z953⟩,⟨(R u36 Z1821 36),(R Z6776 u68 68),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2753,Z7361,Z2753,Z2753⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4428,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1130 24),Z5415,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2116,Z6936,Z2116,Z2116⟩,⟨Z3195,(R Z7647 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z441 65),Z4710,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z5577 u90 90),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7097,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3521,Z7757,Z3521,Z3521⟩⟩,⟨⟨Z716,Z5173,Z716,Z716⟩,⟨Z1534,Z5832,Z1534,Z1534⟩,⟨Z2541,Z7244,Z2541,Z2541⟩,Z3829⟩,⟨⟨(R u24 Z982 24),Z5285,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u36 Z1837 36),(R Z6816 u68 68),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2794,Z7432,Z2794,Z2794⟩,Z4246⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4498,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u24 Z1193 24),Z5463,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2150,Z6985,Z2150,Z2150⟩,⟨Z3223,Z7688,Z3223,Z3223⟩⟩,⟨⟨(R Z510 u90 90),Z5071,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u76 Z1428 76),Z5639,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2363,Z7136,Z2363,Z2363⟩,⟨Z3593,(R Z7777 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R Z5199 u102 102),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨Z1606,(R (R Z6726 u68 68) u108 108),Z1606,Z1606⟩,⟨(R u113 Z2573 113),Z7262,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3875⟩,⟨⟨Z1023,(R Z5318 u102 102),Z1023,Z1023⟩,⟨Z1930,(R Z6842 u68 68),Z1930,Z1930⟩,⟨(R u128 Z2899 128),Z7458,(R u128 Z2899 128),(R u128 Z2899 128)⟩,Z4292⟩⟩,⟨⟨⟨Z267,Z4544,Z267,Z267⟩,⟨Z1290,(R Z5525 u90 90),Z1290,Z1290⟩,⟨(R Z2188 u108 108),Z7001,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3317,Z7711,Z3317,Z3317⟩⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),(R Z5104 u90 90),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108)⟩,⟨Z1479,(R Z5724 u102 102),Z1479,Z1479⟩,⟨Z2397,(R Z7183 u108 108),Z2397,Z2397⟩,⟨Z3656,(R Z7809 u108 108),Z3656,Z3656⟩⟩,⟨⟨Z888,Z5221,Z888,Z888⟩,⟨(R u36 Z1728 36),(R Z6755 u68 68),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u36 Z2667 36),Z7287,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z4140⟩,⟨⟨(R u24 Z1077 24),Z5341,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1998,(R Z6861 u68 68),Z1998,Z1998⟩,⟨Z2989,Z7576,Z2989,Z2989⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4400 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1111,Z5395,Z1111,Z1111⟩,⟨Z2064,Z6907,Z2064,Z2064⟩,⟨(R Z3097 u64 64),(R Z7624 u108 108),(R Z3097 u64 64),(R Z3097 u64 64)⟩⟩,⟨⟨(R u79 Z346 79),Z4672,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,(R (R Z5558 u90 90) u102 102),Z1343,Z1343⟩,⟨(R u36 Z2259 36),Z7034,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3467,Z7742,Z3467,Z3467⟩⟩,⟨⟨Z692,Z5144,Z692,Z692⟩,⟨Z1512,(R Z5798 u102 102),Z1512,Z1512⟩,⟨(R u113 Z2528 113),Z7226,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3758,Z7850,Z3758,Z3758⟩⟩,⟨⟨Z965,Z5261,Z965,Z965⟩,⟨(R u36 Z1825 36),(R Z6786 u68 68),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2769,Z7374,Z2769,Z2769⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4452,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1142,(R Z5427 u90 90),Z1142,Z1142⟩,⟨Z2133,Z6943,Z2133,Z2133⟩,⟨(R Z3199 u64 64),Z7653,(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨(R u65 Z450 65),Z4720,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1396,(R Z5583 u90 90),Z1396,Z1396⟩,⟨Z2351,Z7104,Z2351,Z2351⟩,⟨Z3547,(R Z7761 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R Z720 u80 80),Z5179,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1541,Z5850,Z1541,Z1541⟩,⟨(R u49 Z2545 49),Z7248,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3847⟩,⟨⟨(R u24 Z988 24),Z5296,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1871,(R Z6826 u68 68),Z1871,Z1871⟩,⟨(R Z2802 u102 102),Z7440,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4510,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 (R Z1203 u8 8) 24),(R Z5480 u102 102),(R u24 (R Z1203 u8 8) 24),(R u24 (R Z1203 u8 8) 24)⟩,⟨Z2156,Z6989,Z2156,Z2156⟩,⟨(R (R u63 Z3247 63) u64 64),Z7693,(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5075,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1438,Z5660,Z1438,Z1438⟩,⟨Z2368,Z7144,Z2368,Z2368⟩,⟨Z3614,(R Z7788 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5205,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u95 95),(R Z6735 u68 68),(R (R (R Z1653 u80 80) u88 88) u95 95),(R (R (R Z1653 u80 80) u88 88) u95 95)⟩,⟨(R u113 Z2577 113),(R Z7267 u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3879⟩,⟨⟨Z1048,(R Z5327 u90 90),Z1048,Z1048⟩,⟨Z1934,(R Z6846 u68 68),Z1934,Z1934⟩,⟨(R u49 Z2920 49),Z7472,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4300⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z4596 u102 102),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1295,(R Z5531 u90 90),Z1295,Z1295⟩,⟨Z2193,Z7007,Z2193,Z2193⟩,⟨Z3325,Z7722,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z620 15),(R Z5109 u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1495 u95 95) u125 125),Z5735,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7191,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3682,Z7815,Z3682,Z3682⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z5226 u90 90) u102 102),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1763 u102 102),(R (R Z6759 u68 68) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2694 u100 100),Z7291,(R Z2694 u100 100),(R Z2694 u100 100)⟩,(R Z4156 u102 102)⟩,⟨⟨Z1082,Z5352,Z1082,Z1082⟩,⟨Z2010,(R (R Z6874 u68 68) u108 108),Z2010,Z2010⟩,⟨Z3008,Z7584,Z3008,Z3008⟩,Z4354⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4366,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1088 24),(R Z5364 u102 102),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z6879 u68 68),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R Z3016 u90 90),Z7591,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z300,(R Z4616 u102 102),Z300,Z300⟩,⟨Z1301,(R Z5537 u90 90),Z1301,Z1301⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),Z7012,(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,⟨Z3373,Z7728,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z645 79),(R Z5114 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1501,Z5743,Z1501,Z1501⟩,⟨(R Z2475 u64 64),(R Z7197 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3697,(R Z7833 u108 108),Z3697,Z3697⟩⟩,⟨⟨Z917,(R Z5234 u90 90),Z917,Z917⟩,⟨(R Z1812 u100 100),(R Z6766 u68 68),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2699 u100 100),(R Z7338 u108 108),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z4178⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4413 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1122,Z5402,Z1122,Z1122⟩,⟨Z2083,Z6914,Z2083,Z2083⟩,⟨(R u63 Z3125 63),Z7633,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),Z4686,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨Z1367,(R Z5570 u90 90),Z1367,Z1367⟩,⟨Z2319,Z7044,Z2319,Z2319⟩,⟨Z3495,Z7747,Z3495,Z3495⟩⟩,⟨⟨Z697,(R Z5159 u102 102),Z697,Z697⟩,⟨Z1517,(R Z5808 u102 102),Z1517,Z1517⟩,⟨(R u113 Z2533 113),Z7236,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3763⟩,⟨⟨(R u24 Z971 24),Z5267,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u36 Z1830 36),(R Z6807 u68 68),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2777,Z7396,Z2777,Z2777⟩,Z4228⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4470,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z5445 u102 102),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z2139,Z6973,Z2139,Z2139⟩,⟨(R u128 Z3216 128),(R Z7668 u108 108),(R u128 Z3216 128),(R u128 Z3216 128)⟩⟩,⟨⟨(R Z481 u12 12),(R Z5059 u90 90),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1405,Z5602,Z1405,Z1405⟩,⟨Z2356,(R Z7123 u108 108),Z2356,Z2356⟩,⟨Z3572,Z7766,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z731 15),Z5190,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1549 u90 90),Z5871,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2550 49),Z7253,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3861⟩,⟨⟨Z1011,Z5308,Z1011,Z1011⟩,⟨(R Z1919 u102 102),(R Z6835 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),Z7446,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4268⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4528,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1273,Z5507,Z1273,Z1273⟩,⟨Z2172,Z6994,Z2172,Z2172⟩,⟨(R u128 (R u127 Z3295 127) 128),(R Z7700 u108 108),(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨(R u79 Z555 79),Z5087,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,Z5704,Z1452,Z1452⟩,⟨Z2381,(R Z7164 u108 108),Z2381,Z2381⟩,⟨Z3620,Z7794,Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5211,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6747 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),Z7276,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3962⟩,⟨⟨Z1063,(R Z5333 u90 90),Z1063,Z1063⟩,⟨Z1942,(R Z6853 u68 68),Z1942,Z1942⟩,⟨(R u113 Z2958 113),Z7486,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4316 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4378 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1092 24),Z5370,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2033,(R Z6883 u68 68),Z2033,Z2033⟩,⟨(R u63 Z3037 63),Z7596,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z4636,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1306,(R Z5541 u90 90),Z1306,Z1306⟩,⟨Z2245,Z7020,Z2245,Z2245⟩,⟨Z3451,Z7734,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z656 79),Z5134,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1505,Z5749,Z1505,Z1505⟩,⟨(R Z2479 u64 64),Z7216,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3719,Z7842,Z3719,Z3719⟩⟩,⟨⟨Z948,Z5245,Z948,Z948⟩,⟨Z1817,(R Z6770 u68 68),Z1817,Z1817⟩,⟨(R u113 Z2732 113),Z7355,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4418 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1126 u88 88),Z5408,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2110,Z6922,Z2110,Z2110⟩,⟨(R u63 Z3140 63),Z7643,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4698,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1388 u95 95),(R Z5574 u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2343 u111 111),Z7073,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3503,(R Z7754 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z705,(R Z5163 u102 102),Z705,Z705⟩,⟨Z1528,(R Z5814 u102 102),Z1528,Z1528⟩,⟨(R u113 Z2537 113),Z7240,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3810⟩,⟨⟨(R u24 Z977 24),(R Z5282 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u36 Z1834 36),(R (R Z6813 u68 68) u108 108),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2783,Z7425,Z2783,Z2783⟩,Z4238⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4482,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1187 24),Z5460,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2146,Z6980,Z2146,Z2146⟩,⟨Z3220,(R Z7680 u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u76 Z496 76),(R Z5064 u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1416,(R Z5621 u102 102),Z1416,Z1416⟩,⟨Z2360,(R Z7132 u108 108),Z2360,Z2360⟩,⟨Z3579,Z7772,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z747 79),Z5195,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6719 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),Z7257,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3868⟩,⟨⟨(R Z1020 u68 68),Z5312,(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z1927,(R Z6839 u68 68),Z1927,Z1927⟩,⟨(R Z2880 u64 64),Z7451,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4280 u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4538,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1286 u90 90),(R Z5519 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2183 u108 108),Z6998,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u128 (R u127 Z3299 127) 128),Z7706,(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),Z5099,(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨Z1470,(R Z5721 u102 102),Z1470,Z1470⟩,⟨Z2393,Z7177,Z2393,Z2393⟩,⟨Z3639,Z7806,Z3639,Z3639⟩⟩,⟨⟨Z875,Z5218,Z875,Z875⟩,⟨Z1712,(R Z6752 u68 68),Z1712,Z1712⟩,⟨(R u36 Z2664 36),(R Z7284 u108 108),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z4130⟩,⟨⟨Z1074,(R Z5337 u90 90),Z1074,Z1074⟩,⟨Z1950,(R (R Z6858 u68 68) u108 108),Z1950,Z1950⟩,⟨Z2981,Z7569,Z2981,Z2981⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4392 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R Z5388 u102 102),Z1108,Z1108⟩,⟨(R u36 Z2042 36),Z6902,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z3093 u64 64),Z7604,(R Z3093 u64 64),(R Z3093 u64 64)⟩⟩,⟨⟨(R u79 Z340 79),Z4662,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1310,(R (R Z5555 u90 90) u102 102),Z1310,Z1310⟩,⟨(R u36 Z2253 36),(R Z7029 u108 108),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3458,Z7739,Z3458,Z3458⟩⟩,⟨⟨Z669,(R Z5139 u102 102),Z669,Z669⟩,⟨Z1509,(R Z5792 u102 102),Z1509,Z1509⟩,⟨(R u113 Z2525 113),(R Z7222 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3738,(R Z7847 u108 108),Z3738,Z3738⟩⟩,⟨⟨Z960,Z5255,Z960,Z960⟩,⟨(R u36 Z1822 36),(R Z6782 u68 68),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2765,(R Z7365 u108 108),Z2765,Z2765⟩,(R Z4198 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4436 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1133 24),Z5417,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2122,Z6937,Z2122,Z2122⟩,⟨Z3196,Z7649,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z446 65),Z4712,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5579 u90 90),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2348,Z7098,Z2348,Z2348⟩,⟨Z3522,Z7758,Z3522,Z3522⟩⟩,⟨⟨Z717,Z5174,Z717,Z717⟩,⟨Z1535,Z5839,Z1535,Z1535⟩,⟨(R u49 Z2542 49),Z7245,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3830⟩,⟨⟨(R u24 Z983 24),Z5292,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u36 Z1838 36),(R Z6817 u68 68),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2797,Z7433,Z2797,Z2797⟩,Z4248⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4500,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u24 Z1195 24),(R Z5477 u102 102),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2151,Z6986,Z2151,Z2151⟩,⟨(R Z3228 u125 125),Z7689,(R Z3228 u125 125),(R Z3228 u125 125)⟩⟩,⟨⟨Z512,Z5072,Z512,Z512⟩,⟨Z1429,(R Z5654 u102 102),Z1429,Z1429⟩,⟨Z2364,Z7137,Z2364,Z2364⟩,⟨Z3595,Z7779,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z761 15),Z5201,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u24 Z1617 24),(R Z6728 u68 68),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2574 113),Z7263,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3876⟩,⟨⟨Z1025,Z5323,Z1025,Z1025⟩,⟨Z1931,(R (R Z6843 u68 68) u108 108),Z1931,Z1931⟩,⟨(R u128 Z2902 128),Z7459,(R u128 Z2902 128),(R u128 Z2902 128)⟩,Z4294⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4546,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1292,(R Z5528 u90 90),Z1292,Z1292⟩,⟨Z2189,Z7003,Z2189,Z2189⟩,⟨Z3318,Z7712,Z3318,Z3318⟩⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),(R (R Z5106 u90 90) u102 102),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108)⟩,⟨Z1481,Z5728,Z1481,Z1481⟩,⟨(R Z2398 u102 102),Z7184,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3661,(R Z7810 u108 108),Z3661,Z3661⟩⟩,⟨⟨Z889,(R Z5222 u90 90),Z889,Z889⟩,⟨Z1737,(R Z6756 u68 68),Z1737,Z1737⟩,⟨Z2680,Z7288,Z2680,Z2680⟩,Z4142⟩,⟨⟨(R u24 Z1078 24),Z5348,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2001,(R (R Z6864 u68 68) u108 108),Z2001,Z2001⟩,⟨Z2990,Z7577,Z2990,Z2990⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4402 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1112,Z5396,Z1112,Z1112⟩,⟨(R u72 Z2065 72),Z6908,(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨(R u128 Z3110 128),(R Z7626 u108 108),(R u128 Z3110 128),(R u128 Z3110 128)⟩⟩,⟨⟨(R u72 Z383 72),Z4676,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1355,(R Z5562 u90 90),Z1355,Z1355⟩,⟨Z2295,Z7036,Z2295,Z2295⟩,⟨Z3488,(R Z7743 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z693,Z5145,Z693,Z693⟩,⟨Z1513,(R Z5800 u102 102),Z1513,Z1513⟩,⟨(R u113 Z2529 113),Z7227,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3759,Z7851,Z3759,Z3759⟩⟩,⟨⟨Z966,Z5262,Z966,Z966⟩,⟨(R u36 Z1826 36),(R (R Z6788 u68 68) u108 108),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2770,(R Z7388 u108 108),Z2770,Z2770⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4456,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,(R Z5428 u90 90),Z1167,Z1167⟩,⟨Z2134,Z6944,Z2134,Z2134⟩,⟨(R Z3200 u64 64),(R Z7655 u108 108),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨(R u65 Z452 65),Z4724,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1398,(R Z5584 u90 90),Z1398,Z1398⟩,⟨Z2352,Z7106,Z2352,Z2352⟩,⟨Z3553,(R Z7762 u108 108),Z3553,Z3553⟩⟩,⟨⟨(R Z721 u80 80),Z5183,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1542,Z5852,Z1542,Z1542⟩,⟨(R u49 Z2546 49),Z7249,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3854⟩,⟨⟨(R u24 Z989 24),Z5297,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1873,(R Z6829 u68 68),Z1873,Z1873⟩,⟨(R Z2803 u102 102),Z7441,(R Z2803 u102 102),(R Z2803 u102 102)⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4518 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 (R Z1205 u8 8) 24),Z5491,(R u24 (R Z1205 u8 8) 24),(R u24 (R Z1205 u8 8) 24)⟩,⟨Z2158,Z6990,Z2158,Z2158⟩,⟨(R u128 (R u127 Z3291 127) 128),Z7694,(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5076,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1439 76),Z5661,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2375,Z7146,Z2375,Z2375⟩,⟨Z3615,(R Z7789 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5206,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1659,(R Z6738 u68 68),Z1659,Z1659⟩,⟨Z2593,Z7268,Z2593,Z2593⟩,Z3880⟩,⟨⟨Z1051,(R Z5328 u90 90),Z1051,Z1051⟩,⟨Z1936,(R Z6847 u68 68),Z1936,Z1936⟩,⟨(R u49 Z2921 49),Z7478,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4302⟩⟩,⟨⟨⟨(R u72 Z284 72),(R Z4600 u102 102),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1296,(R (R Z5533 u90 90) u102 102),Z1296,Z1296⟩,⟨Z2214,Z7008,Z2214,Z2214⟩,⟨Z3326,(R Z7724 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z621 15),(R Z5110 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1496 u95 95) u125 125),Z5737,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7192,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3683,Z7817,Z3683,Z3683⟩⟩,⟨⟨(R Z912 u90 90),(R Z5229 u90 90),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1765,(R Z6760 u68 68),Z1765,Z1765⟩,⟨Z2695,Z7296,Z2695,Z2695⟩,Z4164⟩,⟨⟨Z1083,Z5356,Z1083,Z1083⟩,⟨(R (R Z2024 u111 111) u119 119),(R (R Z6875 u68 68) u108 108),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z3012,Z7585,Z3012,Z3012⟩,Z4356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4372 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1089 24),Z5365,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2030,(R Z6880 u68 68),Z2030,Z2030⟩,⟨(R Z3017 u90 90),(R Z7592 u108 108),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4620 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1302,(R Z5538 u90 90),Z1302,Z1302⟩,⟨(R (R Z2241 u111 111) u123 123),Z7013,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3375,Z7729,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z646 79),Z5123,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1502,Z5746,Z1502,Z1502⟩,⟨Z2476,Z7199,Z2476,Z2476⟩,⟨Z3704,(R Z7835 u108 108),Z3704,Z3704⟩⟩,⟨⟨Z922,Z5236,Z922,Z922⟩,⟨(R Z1813 u100 100),(R Z6767 u68 68),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2706 49),Z7352,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4414 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1123 u88 88),Z5404,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2084,Z6915,Z2084,Z2084⟩,⟨(R u63 Z3126 63),(R Z7638 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),Z4688,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88)⟩,⟨Z1369,(R Z5571 u90 90),Z1369,Z1369⟩,⟨Z2326,(R Z7048 u108 108),Z2326,Z2326⟩,⟨Z3496,(R Z7749 u108 108),Z3496,Z3496⟩⟩,⟨⟨Z702,(R Z5160 u102 102),Z702,Z702⟩,⟨Z1518,(R Z5810 u102 102),Z1518,Z1518⟩,⟨(R u113 Z2534 113),Z7237,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3764⟩,⟨⟨Z973,(R Z5279 u102 102),Z973,Z973⟩,⟨(R u36 Z1831 36),(R Z6808 u68 68),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2778,Z7411,Z2778,Z2778⟩,Z4230⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4472,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1183 24),(R Z5455 u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2140,Z6974,Z2140,Z2140⟩,⟨(R u128 Z3217 128),(R Z7673 u108 108),(R u128 Z3217 128),(R u128 Z3217 128)⟩⟩,⟨⟨(R Z483 u12 12),Z5060,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1407,Z5604,Z1407,Z1407⟩,⟨Z2357,Z7127,Z2357,Z2357⟩,⟨Z3574,Z7767,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z732 15),Z5192,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1551 u90 90),Z5872,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2551 49),Z7254,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3863⟩,⟨⟨(R (R Z1017 u68 68) u88 88),Z5309,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R Z1920 u102 102),(R Z6836 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2826 63),Z7447,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4270⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4532,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1274,(R Z5510 u90 90),Z1274,Z1274⟩,⟨Z2180,Z6995,Z2180,Z2180⟩,⟨(R u128 (R u127 Z3296 127) 128),Z7701,(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨(R u79 Z556 79),Z5091,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1464,(R Z5717 u102 102),Z1464,Z1464⟩,⟨Z2384,(R Z7166 u108 108),Z2384,Z2384⟩,⟨Z3632,Z7795,Z3632,Z3632⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5213 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6748 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),Z7281,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z4122⟩,⟨⟨Z1070,(R Z5334 u90 90),Z1070,Z1070⟩,⟨Z1943,(R Z6854 u68 68),Z1943,Z1943⟩,⟨Z2965,Z7487,Z2965,Z2965⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4380 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1094,Z5371,Z1094,Z1094⟩,⟨(R u36 Z2035 36),Z6892,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3071,(R Z7600 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4652,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1307,(R (R Z5552 u90 90) u102 102),Z1307,Z1307⟩,⟨(R u36 Z2247 36),(R Z7022 u108 108),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3452,(R Z7736 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z657 79),Z5135,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1506,Z5750,Z1506,Z1506⟩,⟨(R u128 Z2494 128),Z7217,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3722,(R Z7843 u108 108),Z3722,Z3722⟩⟩,⟨⟨Z949,Z5247,Z949,Z949⟩,⟨(R u36 Z1819 36),(R (R Z6774 u68 68) u108 108),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2733 113),(R Z7357 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4420 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1128 u88 88),Z5413,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2112,Z6929,Z2112,Z2112⟩,⟨Z3177,Z7644,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z437 65),Z4704,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z5575 u90 90),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R Z2344 u111 111) u125 125),Z7076,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3505,Z7755,Z3505,Z3505⟩⟩,⟨⟨Z714,(R Z5164 u102 102),Z714,Z714⟩,⟨Z1529,(R Z5815 u102 102),Z1529,Z1529⟩,⟨(R u113 Z2538 113),Z7241,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3813⟩,⟨⟨Z980,(R Z5283 u102 102),Z980,Z980⟩,⟨(R u36 Z1835 36),(R Z6814 u68 68),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2788,Z7427,Z2788,Z2788⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4488,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1189 24),Z5461,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2147,Z6982,Z2147,Z2147⟩,⟨Z3221,(R Z7681 u108 108),Z3221,Z3221⟩⟩,⟨⟨(R u76 Z498 76),Z5069,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1425,(R Z5622 u102 102),Z1425,Z1425⟩,⟨Z2361,Z7133,Z2361,Z2361⟩,⟨Z3585,Z7774,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z748 79),Z5196,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6720 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2571 113),(R Z7260 u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3873⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R Z5313 u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1928,(R Z6840 u68 68),Z1928,Z1928⟩,⟨(R u128 Z2896 128),Z7452,(R u128 Z2896 128),(R u128 Z2896 128)⟩,Z4282⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4540,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1287,(R Z5521 u90 90),Z1287,Z1287⟩,⟨(R Z2184 u108 108),Z6999,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u128 (R u127 Z3300 127) 128),Z7708,(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),Z5101,(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108)⟩,⟨Z1471,(R Z5722 u102 102),Z1471,Z1471⟩,⟨(R Z2395 u102 102),Z7178,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3641,Z7807,Z3641,Z3641⟩⟩,⟨⟨Z886,Z5219,Z886,Z886⟩,⟨(R u36 Z1723 36),(R Z6753 u68 68),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2665,(R Z7285 u108 108),Z2665,Z2665⟩,(R Z4134 u90 90)⟩,⟨⟨Z1075,(R Z5338 u90 90),Z1075,Z1075⟩,⟨Z1977,(R Z6859 u68 68),Z1977,Z1977⟩,⟨Z2984,Z7572,Z2984,Z2984⟩,(R Z4334 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4394 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1109,(R Z5389 u102 102),Z1109,Z1109⟩,⟨Z2044,Z6905,Z2044,Z2044⟩,⟨(R Z3094 u64 64),Z7622,(R Z3094 u64 64),(R Z3094 u64 64)⟩⟩,⟨⟨(R u79 Z343 79),Z4664,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1311,(R (R Z5556 u90 90) u102 102),Z1311,Z1311⟩,⟨Z2254,(R Z7030 u108 108),Z2254,Z2254⟩,⟨Z3460,Z7740,Z3460,Z3460⟩⟩,⟨⟨Z671,Z5141,Z671,Z671⟩,⟨Z1510,(R Z5793 u102 102),Z1510,Z1510⟩,⟨(R u113 Z2526 113),Z7223,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3739,(R Z7848 u108 108),Z3739,Z3739⟩⟩,⟨⟨Z963,(R Z5259 u102 102),Z963,Z963⟩,⟨(R u36 Z1823 36),(R Z6783 u68 68),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2767,Z7367,Z2767,Z2767⟩,(R Z4200 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4444,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1135 24),(R Z5420 u90 90),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2125,(R Z6941 u108 108),Z2125,Z2125⟩,⟨Z3197,Z7650,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z447 65),Z4714,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R Z5581 u90 90),Z1394,Z1394⟩,⟨Z2349,Z7101,Z2349,Z2349⟩,⟨Z3524,(R Z7759 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R Z718 u80 80),Z5176,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1536,Z5841,Z1536,Z1536⟩,⟨(R u49 Z2543 49),Z7246,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3831⟩,⟨⟨Z986,Z5294,Z986,Z986⟩,⟨(R u36 Z1839 36),(R Z6819 u68 68),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R Z2800 u102 102),Z7434,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z4250⟩⟩,⟨⟨⟨Z194,Z4502,Z194,Z194⟩,⟨(R u24 Z1197 24),(R Z5478 u102 102),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2152,(R Z6987 u108 108),Z2152,Z2152⟩,⟨(R u63 Z3237 63),Z7691,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z531 15),Z5073,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1430 76),Z5656,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2366,(R Z7140 u108 108),Z2366,Z2366⟩,⟨Z3596,(R Z7782 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z762 15),Z5202,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1629 u64 64),(R Z6729 u68 68),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2575 113),Z7264,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3877⟩,⟨⟨Z1045,Z5324,Z1045,Z1045⟩,⟨Z1932,(R Z6844 u68 68),Z1932,Z1932⟩,⟨(R (R Z2908 u88 88) u119 119),Z7460,(R (R Z2908 u88 88) u119 119),(R (R Z2908 u88 88) u119 119)⟩,Z4296⟩⟩,⟨⟨⟨Z272,Z4550,Z272,Z272⟩,⟨Z1293,(R Z5529 u90 90),Z1293,Z1293⟩,⟨Z2191,(R Z7004 u108 108),Z2191,Z2191⟩,⟨Z3322,Z7714,Z3322,Z3322⟩⟩,⟨⟨Z618,(R Z5107 u90 90),Z618,Z618⟩,⟨Z1490,Z5730,Z1490,Z1490⟩,⟨(R Z2399 u102 102),Z7185,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3672,Z7812,Z3672,Z3672⟩⟩,⟨⟨Z902,(R Z5223 u90 90),Z902,Z902⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6757 u68 68),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2686,Z7289,Z2686,Z2686⟩,Z4146⟩,⟨⟨(R u24 Z1079 24),Z5350,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2002,(R Z6866 u68 68),Z2002,Z2002⟩,⟨Z2997,Z7578,Z2997,Z2997⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4408 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,Z5397,Z1119,Z1119⟩,⟨(R u72 Z2066 72),Z6911,(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨Z3112,Z7627,Z3112,Z3112⟩⟩,⟨⟨(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),Z4678,(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88)⟩,⟨Z1356,(R Z5563 u90 90),Z1356,Z1356⟩,⟨Z2300,Z7040,Z2300,Z2300⟩,⟨Z3489,Z7744,Z3489,Z3489⟩⟩,⟨⟨Z694,Z5146,Z694,Z694⟩,⟨Z1514,(R Z5801 u102 102),Z1514,Z1514⟩,⟨(R u113 Z2530 113),Z7231,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3760,Z7852,Z3760,Z3760⟩⟩,⟨⟨Z967,Z5264,Z967,Z967⟩,⟨(R u36 Z1827 36),(R Z6789 u68 68),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2773,(R Z7389 u108 108),Z2773,Z2773⟩,(R Z4218 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4458,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5429 u90 90),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2135,Z6960,Z2135,Z2135⟩,⟨(R Z3201 u64 64),(R Z7662 u108 108),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨Z455,Z4732,Z455,Z455⟩,⟨Z1399,(R Z5585 u90 90),Z1399,Z1399⟩,⟨Z2353,(R Z7113 u108 108),Z2353,Z2353⟩,⟨Z3563,Z7763,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z726 15),Z5186,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1546,Z5858,Z1546,Z1546⟩,⟨(R u49 Z2547 49),Z7250,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3858⟩,⟨⟨Z998,Z5299,Z998,Z998⟩,⟨Z1896,(R Z6830 u68 68),Z1896,Z1896⟩,⟨(R Z2804 u102 102),Z7442,(R Z2804 u102 102),(R Z2804 u102 102)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4520 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,Z5503,Z1235,Z1235⟩,⟨Z2167,Z6991,Z2167,Z2167⟩,⟨(R u128 (R u127 Z3292 127) 128),Z7695,(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5077,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1440 76),Z5662,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2377,(R Z7158 u108 108),Z2377,Z2377⟩,⟨Z3616,(R Z7790 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5207,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6739 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z7269,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3881⟩,⟨⟨Z1052,(R Z5329 u90 90),Z1052,Z1052⟩,⟨Z1937,(R Z6848 u68 68),Z1937,Z1937⟩,⟨(R u49 Z2932 49),(R Z7480 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4306⟩⟩,⟨⟨⟨(R u72 Z285 72),(R Z4604 u102 102),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1297,(R Z5534 u90 90),Z1297,Z1297⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),Z7009,(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,⟨Z3352,(R Z7725 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z622 15),(R Z5111 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1497 u95 95) u125 125),Z5739,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7193,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3684,(R Z7823 u108 108),Z3684,Z3684⟩⟩,⟨⟨Z913,(R Z5231 u90 90),Z913,Z913⟩,⟨(R u36 Z1770 36),(R Z6761 u68 68),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2696 u100 100),Z7321,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z4168⟩,⟨⟨Z1085,Z5359,Z1085,Z1085⟩,⟨(R Z2025 u111 111),(R (R Z6876 u68 68) u108 108),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z3013 u90 90),Z7587,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4358⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24578 ok24578)
