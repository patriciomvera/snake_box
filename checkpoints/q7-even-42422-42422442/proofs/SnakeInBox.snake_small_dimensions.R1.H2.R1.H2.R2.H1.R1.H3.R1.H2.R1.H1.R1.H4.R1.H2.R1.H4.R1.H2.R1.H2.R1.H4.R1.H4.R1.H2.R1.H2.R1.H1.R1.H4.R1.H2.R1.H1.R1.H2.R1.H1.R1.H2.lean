import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s23961 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13691543628) (lf 57349) (lf 57349)) (node (lf 128104984289447) (lf 109962706092076) (lf 128104984289447) (lf 128104984289447)) (node (lf 14295916741) (lf 882786895388737556) (lf 14295916741) (lf 14295916741)) (lf 14020088513050675347548)) (node (node (lf 40133315338247) (lf 918844288233209928) (lf 40133315338247) (lf 40133315338247)) (node (lf 31339638464533) (lf 7379517376979811090472) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832804045) (lf 891802890870751264) (lf 14832804045) (lf 14832804045)) (lf 3260709)) (node (node (lf 14161191059) (lf 954862082686615568) (lf 14161191059) (lf 14161191059)) (node (lf 1482925) (lf 6051198663690790535176) (lf 1482925) (lf 1482925)) (node (lf 15906676933) (lf 140753863868448) (lf 15906676933) (lf 15906676933)) (lf 3375457)) (node (node (lf 1286173) (lf 9371810764144247308312) (lf 1286173) (lf 1286173)) (node (lf 12101532526851584983048) (lf 9003056017858387312648) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1144045712696983726) (lf 1153030368606601272) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 123156241842192))) (node (node (node (lf 1597579) (lf 17046683715) (lf 1597579) (lf 1597579)) (node (lf 8560118009301034123400) (lf 100067638165556) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14430134423) (lf 7231952420594004721684) (lf 14430134423) (lf 14430134423)) (lf 17249067233)) (node (node (lf 900812293645844612) (lf 1008923977362178134) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 65424633159703) (lf 8265006130714777223212) (lf 65424633159703) (lf 65424633159703)) (node (lf 193520556818524) (lf 140748628738080) (lf 193520556818524) (lf 193520556818524)) (lf 3457327)) (node (node (lf 117110136316053) (lf 6715317487938654404632) (lf 117110136316053) (lf 117110136316053)) (node (lf 1441187619047669792) (lf 8781325793804024987656) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040927463) (lf 8560118002699601379364) (lf 16040927463) (lf 16040927463)) (lf 3375473)) (node (node (lf 53330676293657) (lf 109961632350236) (lf 53330676293657) (lf 53330676293657)) (node (lf 14027399305) (lf 1062926485121400844) (lf 14027399305) (lf 14027399305)) (node (lf 68727329169461) (lf 8707908145663846449220) (lf 68727329169461) (lf 68727329169461)) (lf 878307490654584856))) (node (node (node (lf 10000343173) (lf 918841537910636588) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693858444) (lf 109964048269376) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1745049) (lf 9076897043945958047764) (lf 1745049) (lf 1745049)) (lf 3350935)) (node (node (lf 42334217707533) (lf 819740897712504848) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772715033) (lf 9298113875234985246772) (lf 31339772715033) (lf 31339772715033)) (node (lf 827459) (lf 1071957873766367264) (lf 827459) (lf 827459)) (lf 3547567)) (node (node (lf 118209782161559) (lf 117657945423896) (lf 118209782161559) (lf 118209782161559)) (node (lf 1663171) (lf 6125057697579801018376) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 140749300875302) (lf 7449976939) (lf 7449976939)) (lf 3416479)) (node (node (lf 8412526037914533249156) (lf 9371756723147742019612) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121510062301381) (lf 747675606019473422) (lf 121510062301381) (lf 121510062301381)) (node (lf 13798732086116386390102) (lf 1153052359779008582) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 878296495806578716))) (node (node (node (lf 2617434119) (lf 1008905283517022260) (lf 2617434119) (lf 2617434119)) (node (lf 1071953480082833550) (lf 139651667968076) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1728715) (lf 140749300744214) (lf 1728715) (lf 1728715)) (lf 3277077)) (node (node (lf 3154255887) (lf 17046683664) (lf 3154255887) (lf 3154255887)) (node (lf 12416622761) (lf 9298167931624653324364) (lf 12416622761) (lf 12416622761)) (node (lf 1990819) (lf 140750776483872) (lf 1990819) (lf 1990819)) (lf 3359055)) (node (node (lf 31337759285257) (lf 9371729699350954491928) (lf 31337759285257) (lf 31337759285257)) (node (lf 6912925767) (lf 8781478916191355863048) (lf 6912925767) (lf 6912925767)) (node (lf 1135037413930598604) (lf 129756332163180) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 548880)) (node (node (lf 31338833174565) (lf 9371909845535072895004) (lf 31338833174565) (lf 31338833174565)) (node (lf 1504262754990112782) (lf 1062963870799069198) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 17249001657) (lf 11275624488)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14228676692) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121808009) (lf 123156845821996) (lf 97318121808009) (lf 97318121808009)) (node (lf 16443416773) (lf 1062930883167911956) (lf 16443416773) (lf 16443416773)) (lf 1153060609204256988)) (node (node (lf 40134926082057) (lf 954875282128011340) (lf 40134926082057) (lf 40134926082057)) (node (lf 11363446580124630417428) (lf 9297942734051098345516) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14832738461) (lf 1098968476816801824) (lf 14832738461) (lf 14832738461)) (lf 3211559)) (node (node (lf 46731190509587) (lf 900819985864507408) (lf 46731190509587) (lf 46731190509587)) (node (lf 2072749) (lf 936830095480487944) (lf 2072749) (lf 2072749)) (node (lf 15369543845) (lf 936839992964333604) (lf 15369543845) (lf 15369543845)) (lf 3490145)) (node (node (lf 10478164982626875817996) (lf 9371864807339775852568) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 128106595147973) (lf 1153052355618258952) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976937) (lf 1153049060304551992) (lf 7449976937) (lf 7449976937)) (lf 734172511369134104))) (node (node (node (lf 1089541) (lf 819747502097350696) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 116560312827956) (lf 24741897609229) (lf 24741897609229)) (node (lf 16577650839) (lf 8781478922788425629716) (lf 16577650839) (lf 16577650839)) (lf 17249050817)) (node (node (lf 1138699) (lf 702645106632753168) (lf 1138699) (lf 1138699)) (node (lf 135801968320663) (lf 9371909854331165917228) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520556818464) (lf 13960085536) (lf 193520556818464) (lf 193520556818464)) (lf 3178809)) (node (node (lf 7822230218758660702340) (lf 8264843990133075312664) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526449) (lf 747672307484590088) (lf 12953526449) (lf 12953526449)) (node (lf 16040911047) (lf 1044949473765949476) (lf 16040911047) (lf 16040911047)) (lf 3195253)) (node (node (lf 1351843) (lf 123155772080156) (lf 1351843) (lf 1351843)) (node (lf 630859) (lf 936838891842076684) (lf 630859) (lf 630859)) (node (lf 13724936101522781667380) (lf 1153052359644790852) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 954870333587488792))) (node (node (node (lf 11074117765) (lf 1008900885470511148) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 123158187999296) (lf 61026049777679) (lf 61026049777679)) (node (lf 1646745) (lf 882787994900365334) (lf 1646745) (lf 1646745)) (lf 3547567)) (node (node (lf 81000834017446539126980612) (lf 11274616848) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737953443865) (lf 9372080995515052818484) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892581) (lf 891820483057057824) (lf 1892581) (lf 1892581)) (lf 3293509)) (node (node (lf 7896026202252887867526) (lf 6641584554839210524696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 97926681079912863791333380) (lf 8560027915313891016712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 1062963872409681958) (lf 1941613) (lf 1941613)) (lf 3539325)) (node (node (lf 88859811120685952419553314) (lf 9297978754052024352796) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 121509793800333) (lf 114358739009550) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880247) (lf 1099005866386817128) (lf 16577880247) (lf 16577880247)) (lf 864776894657355804))) (node (node (node (lf 10134560903) (lf 1144013272338382900) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783081) (lf 139652204838996) (lf 106114751783081) (lf 106114751783081)) (node (lf 8389402717) (lf 8707745990788493377558) (lf 8389402717) (lf 8389402717)) (lf 3277079)) (node (node (lf 11678113930) (lf 1134999473395925008) (lf 11678113930) (lf 11678113930)) (node (lf 12953526425) (lf 135247849324571) (lf 12953526425) (lf 12953526425)) (node (lf 7852597349) (lf 135253889826848) (lf 7852597349) (lf 7852597349)) (lf 3391829)) (node (node (lf 84122774184073) (lf 7527082313574408159256) (lf 84122774184073) (lf 84122774184073)) (node (lf 1035945575462789314) (lf 8707745983091911983112) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9298226494919463764140) (lf 140753059053672) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 107213926793232)) (node (node (lf 57728185999399) (lf 94569274638376) (lf 57728185999399) (lf 57728185999399)) (node (lf 15034097868) (lf 9076861011850404134926) (lf 15034097868) (lf 15034097868)) (lf 2105589) (lf 11678277678)))) (node (node (node (node (lf 1335429) (lf 15033172003) (lf 1335429) (lf 1335429)) (node (lf 128104447385737) (lf 105564793733166) (lf 128104447385737) (lf 128104447385737)) (node (lf 9003002017000365523092) (lf 140747420729364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884496544365527102)) (node (node (lf 79791760605869319544422404) (lf 1135019267223158860) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 134702591025317) (lf 7379508371979579588652) (lf 134702591025317) (lf 134702591025317)) (node (lf 8523620447) (lf 828753594659684384) (lf 8523620447) (lf 8523620447)) (lf 3457321)) (node (node (lf 29139004465157) (lf 1135019264605519888) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362592303) (lf 9002677715489687502856) (lf 4362592303) (lf 4362592303)) (node (lf 7986815079) (lf 882802294994272292) (lf 7986815079) (lf 7986815079)) (lf 3260771)) (node (node (lf 18143888220177) (lf 9298122867041077215256) (lf 18143888220177) (lf 18143888220177)) (node (lf 114912455614601) (lf 7305577262904345001996) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443662547) (lf 936857587298123844) (lf 16443662547) (lf 16443662547)) (lf 13087473688))) (node (node (node (lf 4630585349) (lf 963862690173468712) (lf 4630585349) (lf 4630585349)) (node (lf 1351139264859242508) (lf 139650057355316) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1761493) (lf 8560172037099036901396) (lf 1761493) (lf 1761493)) (lf 3187075)) (node (node (lf 13624254603) (lf 810731499300257808) (lf 13624254603) (lf 13624254603)) (node (lf 1107986675685179542) (lf 7084369478396991160372) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 141302345490641) (lf 134152230699040) (lf 141302345490641) (lf 141302345490641)) (lf 3391803)) (node (node (lf 47832447000599) (lf 94568200896536) (lf 47832447000599) (lf 47832447000599)) (node (lf 140750441873584) (lf 891787497707929608) (lf 140750441873584) (lf 140750441873584)) (node (lf 15503777959) (lf 1107999868549251108) (lf 15503777959) (lf 15503777959)) (lf 3277175)) (node (node (lf 88255274378863047984037892) (lf 7822176177757792567324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053954476615417994) (lf 1062963870664851468) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16980549861) (lf 1071971073811923014) (lf 16980549861) (lf 16980549861)) (lf 1134996726496591896))) (node (node (node (lf 13221798021) (lf 864786796906020910) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567594819598) (lf 117661166649416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 761883) (lf 1071939182068498454) (lf 761883) (lf 761883)) (lf 3260681)) (node (node (lf 774704907278172292) (lf 12214255632) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101717107974313) (lf 9371954895824997842998) (lf 101717107974313) (lf 101717107974313)) (node (lf 1876131) (lf 1107993268392067104) (lf 1876131) (lf 1876131)) (lf 3260743)) (node (node (lf 18143619768341) (lf 6641602569237720039448) (lf 18143619768341) (lf 18143619768341)) (node (lf 125907840344261) (lf 8560036922513145774088) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389501005) (lf 1044936280431722552) (lf 8389501005) (lf 8389501005)) (lf 3506559)) (node (node (lf 100617059360903) (lf 9298023790048298139676) (lf 100617059360903) (lf 100617059360903)) (node (lf 8707800064226900869260) (lf 140747018076174) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577781943) (lf 1108015264664830060) (lf 16577781943) (lf 16577781943)) (lf 918823944650850332))) (node (node (node (lf 11208351879) (lf 1135007172595253302) (lf 11208351879) (lf 11208351879)) (node (lf 105564995961004) (lf 138553498501216) (lf 105564995961004) (lf 105564995961004)) (node (lf 6241820701) (lf 1062963871335940118) (lf 6241820701) (lf 6241820701)) (lf 3490073)) (node (node (lf 18143082831885) (lf 1008900880973791248) (lf 18143082831885) (lf 18143082831885)) (node (lf 516139) (lf 129754184122395) (lf 516139) (lf 516139)) (node (lf 7315693605) (lf 140753058463776) (lf 7315693605) (lf 7315693605)) (lf 3424599)) (node (node (lf 10268893321) (lf 7084369463003828371480) (lf 10268893321) (lf 10268893321)) (node (lf 1035945575395639430) (lf 1153030365385375752) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 909415) (lf 140753461706862) (lf 909415) (lf 909415)) (lf 105564055535632)) (node (node (lf 57727112224777) (lf 116559507521576) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929188018558074372242) (lf 936831195797438484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2105577) (lf 13087703092)))) (node (node (node (node (lf 1335431) (lf 16912769148) (lf 1335431) (lf 1335431)) (node (lf 6789194545579406164104) (lf 117659421818926) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12618104422856248672326) (lf 792724803814735892) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 140754603065566)) (node (node (lf 110512261111941) (lf 1008922877850550356) (lf 110512261111941) (lf 110512261111941)) (node (lf 31339772796967) (lf 9371756731943835041836) (lf 31339772796967) (lf 31339772796967)) (node (lf 17114603743) (lf 1044926379994693664) (lf 17114603743) (lf 17114603743)) (lf 3506477)) (node (node (lf 83418980840614172431630340) (lf 85772107743256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8523341871) (lf 6789077433839769534472) (lf 8523341871) (lf 8523341871)) (node (lf 7449927719) (lf 1098975077108449316) (lf 7449927719) (lf 7449927719)) (lf 3260777)) (node (node (lf 53328528777233) (lf 95667980976156) (lf 53328528777233) (lf 53328528777233)) (node (lf 14027399365) (lf 828739301008474124) (lf 14027399365) (lf 14027399365)) (node (lf 68727329415253) (lf 1062963874422947908) (lf 68727329415253) (lf 68727329415253)) (lf 783715955561054232))) (node (node (node (lf 2483200005) (lf 878300894926897196) (lf 2483200005) (lf 2483200005)) (node (lf 11879686285) (lf 116560447045686) (lf 11879686285) (lf 11879686285)) (node (lf 1761433) (lf 1044949472692207636) (lf 1761433) (lf 1761433)) (lf 3285391)) (node (node (lf 15944059559941) (lf 1134990677302771728) (lf 15944059559941) (lf 15944059559941)) (node (lf 31339772813353) (lf 8265006135112823734324) (lf 31339772813353) (lf 31339772813353)) (node (lf 17248821457) (lf 891813885987192864) (lf 17248821457) (lf 17248821457)) (lf 3408193)) (node (node (lf 84023517546404981246148614) (lf 105563317338136) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 614467) (lf 1071931485487104008) (lf 614467) (lf 614467)) (node (lf 15638257833) (lf 828759099599945766) (lf 15638257833) (lf 15638257833)) (lf 3187075)) (node (node (lf 99517145063557) (lf 7084360458003596869660) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912724082885) (lf 1153051256375050252) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298262528114529304756) (lf 8781695123058330501190) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 10469531676))) (node (node (node (lf 2617319431) (lf 918833290969448500) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 116561923440716) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827037) (lf 936838892513165334) (lf 1827037) (lf 1827037)) (lf 3195149)) (node (node (lf 7527046286980775231620) (lf 14227767312) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953526455) (lf 9298167925027583557696) (lf 12953526455) (lf 12953526455)) (node (lf 1892515) (lf 1062958370958917664) (lf 1892515) (lf 1892515)) (lf 3391821)) (node (node (lf 31338296188951) (lf 7822194189957278826520) (lf 31338296188951) (lf 31338296188951)) (node (lf 8412670170696942895236) (lf 7231952413996934955016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68726792233005) (lf 140750643134532) (lf 68726792233005) (lf 68726792233005)) (lf 107212584452112)) (node (node (lf 8486285992611741450374) (lf 9298077833243826683932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449698375) (lf 140749300678670) (lf 7449698375) (lf 7449698375)) (node (lf 16577896681) (lf 9076870070726705397868) (lf 16577896681) (lf 16577896681)) (lf 963877533110681628))) (node (node (node (lf 13356032135) (lf 1008911880586788928) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 6715425583125804515368) (lf 1482805) (lf 1482805)) (node (lf 15101305045) (lf 747687700647411744) (lf 15101305045) (lf 15101305045)) (lf 3490077)) (node (node (lf 1224996691971768328) (lf 1135002771930857488) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1581237) (lf 5460866824533992112136) (lf 1581237) (lf 1581237)) (node (lf 15906709733) (lf 140753326932000) (lf 15906709733) (lf 15906709733)) (lf 3440987)) (node (node (lf 12416393365) (lf 9297978751853001097240) (lf 12416393365) (lf 12416393365)) (node (lf 57729259986953) (lf 1098992667415445512) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523735087) (lf 936856486981173304) (lf 8523735087) (lf 8523735087)) (lf 112163272884240)) (node (node (lf 101716168335525) (lf 95669054717996) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132995510293) (lf 1153003977911222292) (lf 51132995510293) (lf 51132995510293)) (lf 1153056760913526968) (lf 12885450816))))) (node (node (node (node (node (lf 155653) (lf 13691805772) (lf 155653) (lf 155653)) (node (lf 101716168335497) (lf 112161729380396) (lf 101716168335497) (lf 101716168335497)) (node (lf 14295916693) (lf 891794094777696276) (lf 14295916693) (lf 14295916693)) (lf 1711436586065756268)) (node (node (lf 22541666230281) (lf 954873083104755784) (lf 22541666230281) (lf 22541666230281)) (node (lf 64325255864357) (lf 8265006128515753967656) (lf 64325255864357) (lf 64325255864357)) (node (lf 16980353237) (lf 114360215437344) (lf 16980353237) (lf 16980353237)) (lf 3309861)) (node (node (lf 14161207443) (lf 1008905279020367888) (lf 14161207443) (lf 14161207443)) (node (lf 1482909) (lf 6789068426640514777096) (lf 1482909) (lf 1482909)) (node (lf 15906676901) (lf 140753998102560) (lf 15906676901) (lf 15906676901)) (lf 3408225)) (node (node (lf 18143888187405) (lf 8265042148516679974936) (lf 18143888187405) (lf 18143888187405)) (node (lf 1477237857281671176) (lf 1153049057083326472) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 131407344877742) (lf 1044949475108126776) (lf 131407344877742) (lf 131407344877742)) (lf 123158389325840))) (node (node (node (lf 1335443) (lf 17047249022) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034107016) (lf 105565196386356) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14967038151) (lf 7305739396888977145876) (lf 14967038151) (lf 14967038151)) (lf 17249067201)) (node (node (lf 7379454317793297612932) (lf 1135024764781297750) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101717107859607) (lf 9371810775139363586092) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457348640) (lf 101166881374240) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3506479)) (node (node (lf 6641530511650192507012) (lf 7084252369413516525592) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 175926223028256) (lf 9076473698983914684424) (lf 175926223028256) (lf 175926223028256)) (node (lf 15638257863) (lf 1153022670682914852) (lf 15638257863) (lf 15638257863)) (lf 3408241)) (node (node (lf 53330676293649) (lf 112160655638556) (lf 53330676293649) (lf 53330676293649)) (node (lf 128107132035209) (lf 1107962482066194444) (lf 128107132035209) (lf 128107132035209)) (node (lf 64328208916533) (lf 1153049061109858372) (lf 64328208916533) (lf 64328208916533)) (lf 900809545872900120))) (node (node (node (lf 11074084997) (lf 954857689941966892) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 112163071557696) (lf 1433647) (lf 1433647)) (node (lf 1843401) (lf 747680004065984534) (lf 1843401) (lf 1843401)) (lf 3416479)) (node (node (lf 42334217805837) (lf 864776894657298448) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737953542185) (lf 9371900851529957670964) (lf 35737953542185) (lf 35737953542185)) (node (lf 843843) (lf 1098979471933243424) (lf 843843) (lf 843843)) (lf 3178821)) (node (node (lf 819738705199775878) (lf 123155503644696) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1728707) (lf 792723703497785352) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 8560118003799113007142) (lf 16040960235) (lf 16040960235)) (lf 3441021)) (node (node (lf 8412526040113556504708) (lf 7084369465202851627036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130306155323589) (lf 96766552965134) (lf 130306155323589) (lf 130306155323589)) (node (lf 13798732086116386390070) (lf 1153056757825585222) (lf 13798732086116386390070) (lf 13798732086116386390070)) (lf 810737553593761820))) (node (node (node (lf 4764917767) (lf 1008913530995081268) (lf 4764917767) (lf 4764917767)) (node (lf 130853629116558) (lf 117661971955796) (lf 130853629116558) (lf 130853629116558)) (node (lf 122060556353738) (lf 936849887629606934) (lf 122060556353738) (lf 122060556353738)) (lf 3293461)) (node (node (lf 95667109314694) (lf 810740295393411088) (lf 95667109314694) (lf 95667109314694)) (node (lf 12416622745) (lf 9372081013107238862932) (lf 12416622745) (lf 12416622745)) (node (lf 8929278100447367282850) (lf 127557308317728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457359)) (node (node (lf 31338296188937) (lf 6715425574329711493144) (lf 31338296188937) (lf 31338296188937)) (node (lf 5839052807) (lf 9002839845076273135624) (lf 5839052807) (lf 5839052807)) (node (lf 1135037413930598572) (lf 130855843790958) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 1597456)) (node (node (lf 22542605918217) (lf 9298167905236374257692) (lf 22542605918217) (lf 22542605918217)) (node (lf 1504262754990080014) (lf 1107999867072856078) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 2023657) (lf 11543085091)))) (node (node (node (node (lf 1106053) (lf 14362632278) (lf 1106053) (lf 1106053)) (node (lf 128104984289445) (lf 138550008840236) (lf 128104984289445) (lf 128104984289445)) (node (lf 14295802005) (lf 1071938082556870676) (lf 14295802005) (lf 14295802005)) (lf 2089087)) (node (node (lf 79790579942186610048679940) (lf 954875284275494988) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11363716797751741530132) (lf 9371729710346070769708) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1826911) (lf 1107975676205760544) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 29139004497941) (lf 918839882200645648) (lf 29139004497941) (lf 29139004497941)) (node (lf 2072733) (lf 8559955857719852957704) (lf 2072733) (lf 2072733)) (node (lf 9003074085041038983332) (lf 8560036937906308562980) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3514795)) (node (node (lf 10478164980977407000588) (lf 8265096191712208519192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 110514274869385) (lf 1153056753664835592) (lf 110514274869385) (lf 110514274869385)) (node (lf 24696963180) (lf 9076861034940148318264) (lf 24696963180) (lf 24696963180)) (lf 878287699444989976))) (node (node (node (lf 872488965) (lf 864783498371137576) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 117659824472116) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804116164759) (lf 9002839851673342902292) (lf 135804116164759) (lf 135804116164759)) (lf 17248821441)) (node (node (lf 1006739467) (lf 10200743952) (lf 1006739467) (lf 1006739467)) (node (lf 101167352037526) (lf 9298167914032467279916) (lf 101167352037526) (lf 101167352037526)) (node (lf 193520556802080) (lf 127555160834080) (lf 193520556802080) (lf 193520556802080)) (lf 3211577)) (node (node (lf 7822230220957683957892) (lf 9297861658262689251352) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 17248559289) (lf 96766150311944) (lf 17248559289) (lf 17248559289)) (node (lf 16040911015) (lf 1062963872275464228) (lf 16040911015) (lf 16040911015)) (lf 3277173)) (node (node (lf 1368227) (lf 138548935098396) (lf 1368227) (lf 1368227)) (node (lf 876619) (lf 1062946278478807052) (lf 876619) (lf 876619)) (node (lf 13724904574675183108148) (lf 1153056757691367492) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 963859940656201752))) (node (node (node (lf 13221601413) (lf 1135001675037114412) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852390) (lf 138551351017536) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1008923978503880856) (lf 114359275880470) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3383707)) (node (node (lf 112710479093899) (lf 11543085072) (lf 112710479093899) (lf 112710479093899)) (node (lf 11511025036863824265240) (lf 7822284278442500816950) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1925349) (lf 114362363183136) (lf 1925349) (lf 1925349)) (lf 3342661)) (node (node (lf 963870386017198214) (lf 6715371531134182948888) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 97926681115941660810297348) (lf 1153011673687425032) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389501035) (lf 1153049059096592422) (lf 8389501035) (lf 8389501035)) (lf 3359103)) (node (node (lf 88859811084653856798556166) (lf 7527136358968959959068) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886822541) (lf 1062927584633028622) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114783975) (lf 1108013065641574504) (lf 17114783975) (lf 17114783975)) (lf 864780749122306076))) (node (node (node (lf 11208302727) (lf 864791194952532022) (lf 11208302727) (lf 11208302727)) (node (lf 106114751766697) (lf 123159664394326) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510321693) (lf 936857584211116054) (lf 6510321693) (lf 6510321693)) (lf 3293463)) (node (node (lf 11678113926) (lf 810742494416699408) (lf 11678113926) (lf 11678113926)) (node (lf 12416524441) (lf 135248185573408) (lf 12416524441) (lf 12416524441)) (node (lf 7047258181) (lf 17181573152) (lf 7047258181) (lf 7047258181)) (lf 3424597)) (node (node (lf 101715094462613) (lf 7896017195049270280216) (lf 101715094462613) (lf 101715094462613)) (node (lf 963880284776317062) (lf 9002893888271801679880) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1135037413527748780) (lf 1099008063262589036) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 98966985670672)) (node (node (lf 57727112241161) (lf 98967321215016) (lf 57727112241161) (lf 57727112241161)) (node (lf 15034097864) (lf 1153051256509267982) (lf 15034097864) (lf 15034097864)) (lf 17248985273) (lf 12080021539)))) (node (node (node (node (lf 1597573) (lf 15033720928) (lf 1597573) (lf 1597573)) (node (lf 101716705222793) (lf 109962840309806) (lf 101716705222793) (lf 101716705222793)) (node (lf 1761367) (lf 792723704303091732) (lf 1761367) (lf 1761367)) (lf 1153061708850118878)) (node (node (lf 79791760605869320014209030) (lf 1135019269370642508) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 134702322458773) (lf 7527082324569524437036) (lf 134702322458773) (lf 134702322458773)) (node (lf 778327) (lf 882796790993436704) (lf 778327) (lf 778327)) (lf 3375405)) (node (node (lf 46731190509573) (lf 1144030862041055248) (lf 46731190509573) (lf 46731190509573)) (node (lf 8523358271) (lf 9076464691784659927048) (lf 8523358271) (lf 8523358271)) (node (lf 7047274567) (lf 891809494249029668) (lf 7047274567) (lf 7047274567)) (lf 3309923)) (node (node (lf 35736342732825) (lf 9371909843336049639448) (lf 35736342732825) (lf 35736342732825)) (node (lf 15638012103) (lf 738667307118886924) (lf 15638012103) (lf 15638012103)) (node (lf 16577880275) (lf 8781541999571487998020) (lf 16577880275) (lf 16577880275)) (lf 756694357796782104))) (node (node (node (lf 1409392645) (lf 1008898686447255592) (lf 1409392645) (lf 1409392645)) (node (lf 11879686309) (lf 105565330604086) (lf 11879686309) (lf 11879686309)) (node (lf 1843415) (lf 9076680871163843870740) (lf 1843415) (lf 1843415)) (lf 3195139)) (node (node (lf 1155085) (lf 819738698689216528) (lf 1155085) (lf 1155085)) (node (lf 135252212498582) (lf 7896026217641687826484) (lf 135252212498582) (lf 135252212498582)) (node (lf 15101305041) (lf 135251742343200) (lf 15101305041) (lf 15101305041)) (lf 3522875)) (node (node (lf 47832446984211) (lf 95667712540696) (lf 47832446984211) (lf 47832446984211)) (node (lf 1597507) (lf 114358336356360) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 140751448342564) (lf 1908841) (lf 1908841)) (lf 3309943)) (node (node (lf 88255274414891845003001860) (lf 8264898035527627112476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679437) (lf 140751448145932) (lf 1679437) (lf 1679437)) (node (lf 16980549845) (lf 1098992671576195142) (lf 16980549845) (lf 16980549845)) (lf 1135014318682636312))) (node (node (node (lf 1105927) (lf 819754099167117364) (lf 1105927) (lf 1105927)) (node (lf 97318524477583) (lf 123158724870216) (lf 97318524477583) (lf 97318524477583)) (node (lf 778323) (lf 1107967979624333334) (lf 778323) (lf 778323)) (lf 3293449)) (node (node (lf 918820095354028164) (lf 12885426192) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101717107974297) (lf 7822338327135587500096) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925351) (lf 140750642249760) (lf 1925351) (lf 1925351)) (lf 3293511)) (node (node (lf 13745439023113) (lf 6715389545532692463640) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412670172896167502018) (lf 1153012773199069192) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8389500973) (lf 1062950678941237304) (lf 8389500973) (lf 8389500973)) (lf 3539327)) (node (node (lf 127005875364007) (lf 9371810766343270563868) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898132620) (lf 792723703900438542) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577650871) (lf 140753327751276) (lf 16577650871) (lf 16577650871)) (lf 918841536836894748))) (node (node (node (lf 13355835527) (lf 1144014371850010678) (lf 13355835527) (lf 13355835527)) (node (lf 105564995961000) (lf 139653010145376) (lf 105564995961000) (lf 105564995961000)) (node (lf 8389369933) (lf 140751448227862) (lf 8389369933) (lf 8389369933)) (lf 3391773)) (node (node (lf 18143082831881) (lf 1135001672419213328) (lf 18143082831881) (lf 18143082831881)) (node (lf 516123) (lf 134152230699035) (lf 516123) (lf 516123)) (node (lf 7852564549) (lf 1071986461069115424) (lf 7852564549) (lf 7852564549)) (lf 3473751)) (node (node (lf 12416393367) (lf 7379517368183718068248) (lf 12416393367) (lf 12416393367)) (node (lf 1646665) (lf 1044949471886901256) (lf 1646665) (lf 1646665)) (node (lf 1040495) (lf 140753864360052) (lf 1040495) (lf 1040495)) (lf 107215269134352)) (node (node (lf 57728185999369) (lf 117659019165736) (lf 57728185999369) (lf 57728185999369)) (node (lf 1744981) (lf 8707538824106122330132) (lf 1744981) (lf 1744981)) (lf 17248886969) (lf 12215148598)))) (node (node (node (node (lf 1597575) (lf 16912449603) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123428) (lf 123156980039726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12617996332616565440534) (lf 9002758786880050085908) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 17249067261)) (node (node (lf 110512261243017) (lf 1135023665269669972) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339772698647) (lf 7896026213243641315372) (lf 31339772698647) (lf 31339772698647)) (node (lf 17114587351) (lf 1062940778772611104) (lf 17114587351) (lf 17114587351)) (lf 3522861)) (node (node (lf 99516071190675) (lf 6198808653873847435288) (lf 99516071190675) (lf 99516071190675)) (node (lf 1581121) (lf 7305586267904576503816) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 1107982276363206692) (lf 7986798663) (lf 7986798663)) (lf 3309929)) (node (node (lf 53330676293661) (lf 98966515908636) (lf 53330676293661) (lf 53330676293661)) (node (lf 15638012101) (lf 891789696731185164) (lf 15638012101) (lf 15638012101)) (node (lf 68727329415221) (lf 1098992671441977412) (lf 68727329415221) (lf 68727329415221)) (lf 810737553325326360))) (node (node (node (lf 4630683653) (lf 819749701120606252) (lf 4630683653) (lf 4630683653)) (node (lf 15906250925) (lf 117659958689846) (lf 15906250925) (lf 15906250925)) (node (lf 1843413) (lf 1062963871201722388) (lf 1843413) (lf 1843413)) (lf 3293443)) (node (node (lf 24740152582149) (lf 1143997876691730448) (lf 24740152582149) (lf 24740152582149)) (node (lf 31339772813337) (lf 9298023803242437673012) (lf 31339772813337) (lf 31339772813337)) (node (lf 1153045214564942032) (lf 114361557778464) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473729)) (node (node (lf 10256777044238889312262) (lf 109961363914776) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 680003) (lf 1098953083653980168) (lf 680003) (lf 680003)) (node (lf 15638241449) (lf 1044931881714122790) (lf 15638241449) (lf 15638241449)) (lf 3219847)) (node (node (lf 6641602578041397330052) (lf 7379508363183486566428) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 130306155323595) (lf 666610812324053006) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023543) (lf 1153049061244076102) (lf 2023543) (lf 2023543)) (lf 13087506460))) (node (node (node (lf 4764803079) (lf 954862087988478004) (lf 4764803079) (lf 4764803079)) (node (lf 96768768655502) (lf 117661435084876) (lf 96768768655502) (lf 96768768655502)) (node (lf 1810635) (lf 792724803948953622) (lf 1810635) (lf 1810635)) (lf 3457297)) (node (node (lf 918828892453707908) (lf 14362001424) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416639145) (lf 9371954901322555981888) (lf 12416639145) (lf 12416639145)) (node (lf 1990891) (lf 1071965570347876384) (lf 1990891) (lf 1990891)) (lf 3457357)) (node (node (lf 31337759301641) (lf 7895981166252251250712) (lf 31337759301641) (lf 31337759301641)) (node (lf 8412670172895966150788) (lf 7305739390291907379208) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127639757) (lf 114362498285638) (lf 139104127639757) (lf 139104127639757)) (lf 89620666875920)) (node (node (lf 8486322021408760414342) (lf 9371864809538799108124) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7449862215) (lf 936849887092736014) (lf 7449862215) (lf 7449862215)) (node (lf 2023669) (lf 9076897092324469669996) (lf 2023669) (lf 2023669)) (lf 1008895937198424092))) (node (node (node (lf 1122313) (lf 1008913531800387648) (lf 1122313) (lf 1122313)) (node (lf 31339638579237) (lf 7084360464600666636328) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101305037) (lf 96768029392928) (lf 15101305037) (lf 15101305037)) (lf 3522845)) (node (node (lf 1204243) (lf 1144009971319816208) (lf 1204243) (lf 1204243)) (node (lf 1581229) (lf 5460875831733246869512) (lf 1581229) (lf 1581229)) (node (lf 15638241477) (lf 1108016358136594464) (lf 15638241477) (lf 15638241477)) (lf 3473755)) (node (node (lf 12416393353) (lf 7822284261949826400280) (lf 12416393353) (lf 12416393353)) (node (lf 57729259970569) (lf 1107999866670202888) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773485231) (lf 9076680890955053170744) (lf 140203773485231) (lf 140203773485231)) (lf 116559171977232)) (node (node (lf 92919941079177) (lf 98967589650476) (lf 92919941079177) (lf 92919941079177)) (node (lf 64327135043605) (lf 738671705165398036) (lf 64327135043605) (lf 64327135043605)) (lf 1024123) (lf 13087801408))))) (node (node (node (node (node (lf 286727) (lf 14228414548) (lf 286727) (lf 286727)) (node (lf 128104447402121) (lf 116559775957036) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832804037) (lf 114359141662740) (lf 14832804037) (lf 14832804037)) (lf 1711436586065756252)) (node (node (lf 40133852274697) (lf 1135017068199903304) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325255864341) (lf 9298113868637915480104) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832803997) (lf 1044925280483049504) (lf 14832803997) (lf 14832803997)) (lf 3326245)) (node (node (lf 1220629) (lf 1135006070465789968) (lf 1220629) (lf 1220629)) (node (lf 2072757) (lf 7231790284410349322248) (lf 2072757) (lf 2072757)) (node (lf 16443547845) (lf 792724804888477732) (lf 16443547845) (lf 16443547845)) (lf 3440993)) (node (node (lf 10477894764999764770828) (lf 7822338305145354944536) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 114912455614661) (lf 9076861008551869251592) (lf 114912455614661) (lf 114912455614661)) (node (lf 139654017663150) (lf 1062963873617641528) (lf 139654017663150) (lf 139654017663150)) (lf 138549404860432))) (node (node (node (lf 1597587) (lf 774711505823563816) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 109963242962996) (lf 3154485291) (lf 3154485291)) (node (lf 16577650887) (lf 936849887495389204) (lf 16577650887) (lf 16577650887)) (lf 141304358772929)) (node (node (lf 900812294652502150) (lf 1135030262339436640) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 135802102669479) (lf 8265060173910305767468) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585320401457348640) (lf 107763951239200) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522863)) (node (node (lf 7822122132367603810436) (lf 7822122132363240767512) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1441187619047669792) (lf 1153003977105915912) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15638257831) (lf 936856485638996004) (lf 15638257831) (lf 15638257831)) (lf 3457393)) (node (node (lf 303139) (lf 116558702215196) (lf 303139) (lf 303139)) (node (lf 15638012041) (lf 140746883858444) (lf 15638012041) (lf 15638012041)) (node (lf 13724936101522781798484) (lf 9076861041537218084932) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 918823944382414872))) (node (node (node (lf 13221568645) (lf 954870334929666092) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 116561118134336) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101141145) (lf 96767089836054) (lf 15101141145) (lf 15101141145)) (lf 3482023)) (node (node (lf 80999653353768227677749252) (lf 954848888546885648) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737953542169) (lf 9371909858729212428340) (lf 35737953542169) (lf 35737953542169)) (node (lf 942147) (lf 1107986671322202144) (lf 942147) (lf 942147)) (lf 3195205)) (node (node (lf 963853893275631750) (lf 138548666662936) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1613893) (lf 6789140484234552836104) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 1153022670817132582) (lf 16040943819) (lf 16040943819)) (lf 3473789)) (node (node (lf 1368103) (lf 7822239228152575868956) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 828740400520101902) (lf 114912724033677) (lf 114912724033677)) (node (lf 13798700558169410289718) (lf 1062977069367787624) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 819744752848519196))) (node (node (node (lf 4765048839) (lf 1135006073083625524) (lf 4765048839) (lf 4765048839)) (node (lf 97318524526761) (lf 123159530176596) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510321749) (lf 8781478923887937257494) (lf 6510321749) (lf 6510321749)) (lf 3162391)) (node (node (lf 9597698182) (lf 900812289282998288) (lf 9597698182) (lf 9597698182)) (node (lf 106115288604825) (lf 81366008160276) (lf 106115288604825) (lf 106115288604825)) (node (lf 1876069) (lf 129756331606048) (lf 1876069) (lf 1876069)) (lf 3539279)) (node (node (lf 10330428900450345598984) (lf 7084360455804573614104) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 6912794631) (lf 1153022668803866632) (lf 6912794631) (lf 6912794631)) (node (lf 1067481769849749676) (lf 17181573296) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 92369915805712)) (node (node (lf 57727112241189) (lf 9371954881531346681884) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709085556937) (lf 140751448162318) (lf 123709085556937) (lf 123709085556937)) (lf 2023609) (lf 11544059948)))) (node (node (node (node (lf 1138821) (lf 14362001475) (lf 1138821) (lf 1138821)) (node (lf 101716168319113) (lf 139649520484396) (lf 101716168319113) (lf 101716168319113)) (node (lf 16443416725) (lf 1098959680723746836) (lf 16443416725) (lf 16443416725)) (lf 14093884496544902529118)) (node (node (lf 79791760533807327459983364) (lf 1008918477656555596) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416622757) (lf 6715425585324827770924) (lf 12416622757) (lf 12416622757)) (node (lf 6510338135) (lf 140748494503968) (lf 6510338135) (lf 6510338135)) (lf 3309863)) (node (node (lf 46731190542357) (lf 954868679756480528) (lf 46731190542357) (lf 46731190542357)) (node (lf 1135012671294636188) (lf 8707529810309797806088) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 1892455) (lf 1153012775078117412) (lf 1892455) (lf 1892455)) (lf 3539297)) (node (node (lf 10537312397) (lf 9298113859841822457880) (lf 10537312397) (lf 10537312397)) (node (lf 14027399367) (lf 666609712812425228) (lf 14027399367) (lf 14027399367)) (node (lf 24696963176) (lf 1153051259327840312) (lf 24696963176) (lf 24696963176)) (lf 10939990040))) (node (node (node (lf 1409359877) (lf 900812295390167080) (lf 1409359877) (lf 1409359877)) (node (lf 1351139264859291684) (lf 123157382692916) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 135804116066455) (lf 7305793440084505690132) (lf 135804116066455) (lf 135804116066455)) (lf 1157564759124213952)) (node (node (lf 5033271307) (lf 756688302966505488) (lf 5033271307) (lf 5033271307)) (node (lf 135252279746726) (lf 9371909855430677545006) (lf 135252279746726) (lf 135252279746726)) (node (lf 15101321425) (lf 129754184122400) (lf 15101321425) (lf 15101321425)) (lf 3277113)) (node (node (lf 7822230220957885309060) (lf 9371648634557661675544) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 17248559281) (lf 828737101985218568) (lf 17248559281) (lf 17248559281)) (node (lf 16577781959) (lf 1071971071530221604) (lf 16577781959) (lf 16577781959)) (lf 3309941)) (node (node (lf 29140078370853) (lf 139648446742556) (lf 29140078370853) (lf 29140078370853)) (node (lf 15772262603) (lf 140749300662284) (lf 15772262603) (lf 15772262603)) (node (lf 13724936101521842143284) (lf 1044949476047650886) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 1008895936929988632))) (node (node (node (lf 11074183301) (lf 1135014320024813612) (lf 11074183301) (lf 11074183301)) (node (lf 11142328842320922066958) (lf 139650862661696) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 778333) (lf 1044917583901622294) (lf 778333) (lf 778333)) (lf 3178761)) (node (node (lf 112710479093893) (lf 11677319184) (lf 112710479093893) (lf 112710479093893)) (node (lf 11511056563710617518104) (lf 8265006136212335362102) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1990885) (lf 1044942872669356064) (lf 1990885) (lf 1990885)) (lf 3162439)) (node (node (lf 963870385950048390) (lf 7084306412609045069848) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681115943859833552900) (lf 792724803009429512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8389501029) (lf 9076861025044543668262) (lf 8389501029) (lf 8389501029)) (lf 3383707)) (node (node (lf 88859811120682653817520134) (lf 7822284264148849655836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898132676) (lf 1071934784021987342) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114783959) (lf 140753059315816) (lf 17114783959) (lf 17114783959)) (lf 900809546141335580))) (node (node (node (lf 13355786375) (lf 954863187500105782) (lf 13355786375) (lf 13355786375)) (node (lf 864788446912544936) (lf 138552827412566) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6241820749) (lf 1153030366324899862) (lf 6241820749) (lf 6241820749)) (lf 3326231)) (node (node (lf 95667109314694) (lf 864785690750451728) (lf 95667109314694) (lf 95667109314694)) (node (lf 7084382990303170461848) (lf 114360215437339) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 7047258149) (lf 1062977062656868384) (lf 7047258149) (lf 7047258149)) (lf 3473749)) (node (node (lf 10268893333) (lf 9297969744653746339864) (lf 10268893333) (lf 10268893333)) (node (lf 1035937878814244998) (lf 1153029265873731592) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 1108015262517346412) (lf 1957999) (lf 1957999)) (lf 107214463729680)) (node (node (lf 31338833158153) (lf 105564391079976) (lf 31338833158153) (lf 31338833158153)) (node (lf 123159329734856) (lf 675621310113693716) (lf 123159329734856) (lf 123159329734856)) (lf 2007273) (lf 12080930868)))) (node (node (node (node (lf 1138823) (lf 15033172035) (lf 1138823) (lf 1138823)) (node (lf 128104984289417) (lf 112161863598126) (lf 128104984289417) (lf 128104984289417)) (node (lf 65426781003847) (lf 936838892378947604) (lf 65426781003847) (lf 65426781003847)) (lf 140754603131118)) (node (node (lf 79791760605869320014209028) (lf 963886879429279828) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1098979476296204436) (lf 7822230229749414133804) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8523604055) (lf 891803990382395424) (lf 8523604055) (lf 8523604055)) (lf 3391789)) (node (node (lf 46732801187861) (lf 1135030259721961488) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309039) (lf 1153002877594271752) (lf 4228309039) (lf 4228309039)) (node (lf 7047274535) (lf 114361021792292) (lf 7047274535) (lf 7047274535)) (lf 3178857)) (node (node (lf 53328528777241) (lf 9371954879332323426328) (lf 53328528777241) (lf 53328528777241)) (node (lf 13490512009) (lf 747674506507845644) (lf 13490512009) (lf 13490512009)) (node (lf 135256306770130) (lf 1153030369411907652) (lf 135256306770130) (lf 135256306770130)) (lf 774708756306296856))) (node (node (node (lf 2483134469) (lf 1134999476013858856) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 109963377180726) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101255833) (lf 936857584076898324) (lf 15101255833) (lf 15101255833)) (lf 3219847)) (node (node (lf 15944059559947) (lf 864774695634010128) (lf 15944059559947) (lf 15944059559947)) (node (lf 1515577) (lf 8264961099116549947444) (lf 1515577) (lf 1515577)) (node (lf 17248821469) (lf 17181311008) (lf 17248821469) (lf 17248821469)) (lf 3350935)) (node (node (lf 10256632912558071889926) (lf 98966247473176) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 565315) (lf 1044909887320227848) (lf 565315) (lf 565315)) (node (lf 7047028777) (lf 9076861023945032040484) (lf 7047028777) (lf 7047028777)) (lf 3342711)) (node (node (lf 88255274414894044026257412) (lf 9297915703657241051164) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 59928551661581) (lf 8707908114877520871436) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443416757) (lf 1107999870830952518) (lf 16443416757) (lf 16443416757)) (lf 1144003925751349272))) (node (node (node (lf 1006706695) (lf 864790095440904244) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221927) (lf 138551887888456) (lf 131403519221927) (lf 131403519221927)) (node (lf 778315) (lf 140747554947094) (lf 778315) (lf 778315)) (lf 3326217)) (node (node (lf 918828891447050372) (lf 13422362640) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416639157) (lf 9298113881832055013440) (lf 12416639157) (lf 12416639157)) (node (lf 1990887) (lf 114362497417248) (lf 1990887) (lf 1990887)) (lf 3342663)) (node (node (lf 31337759301653) (lf 7084324427007554584600) (lf 31337759301653) (lf 31337759301653)) (node (lf 7822338331541218279556) (lf 1044931879700856840) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315497005) (lf 1107986675215024184) (lf 7315497005) (lf 7315497005)) (lf 116561319460899)) (node (node (lf 6715398561535624495238) (lf 7822338307344378200092) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8707854107422429315212) (lf 936838891976294414) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140204310192311) (lf 140753461969006) (lf 140204310192311) (lf 140204310192311)) (lf 954852741669879836))) (node (node (node (lf 11208417415) (lf 918839888039215168) (lf 11208417415) (lf 11208417415)) (node (lf 105564995944616) (lf 139654889193596) (lf 105564995944616) (lf 105564995944616)) (node (lf 6241755165) (lf 8707908120375079010326) (lf 6241755165) (lf 6241755165)) (lf 3440925)) (node (node (lf 18143082815497) (lf 1144008871808172048) (lf 18143082815497) (lf 18143082815497)) (node (lf 1007679) (lf 1108015258624950299) (lf 1007679) (lf 1007679)) (node (lf 7852564517) (lf 1099008059235991584) (lf 7852564517) (lf 7852564517)) (lf 3359067)) (node (node (lf 101715094446217) (lf 7822239225953552613400) (lf 101715094446217) (lf 101715094446217)) (node (lf 57729259987013) (lf 1062963870396416008) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523735087) (lf 140753998577782) (lf 8523735087) (lf 8523735087)) (lf 109962102112272)) (node (node (lf 10920940896786378440712) (lf 123156577386536) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 46734814781461) (lf 8781325800401094754324) (lf 46734814781461) (lf 46734814781461)) (lf 2105529) (lf 12214362166)))) (node (node (node (node (lf 1204363) (lf 16913031292) (lf 1204363) (lf 1204363)) (node (lf 8560081976655523119240) (lf 138550143057966) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12618104422856248672278) (lf 1044931880506163220) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141304359002337)) (node (node (lf 756688309476966532) (lf 1135023667417153620) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 65424767508519) (lf 7527136367765052981292) (lf 65424767508519) (lf 65424767508519)) (node (lf 139653010940118) (lf 1071947978161569824) (lf 139653010940118) (lf 139653010940118)) (lf 3359023)) (node (node (lf 86321931657349) (lf 6346382606463792283672) (lf 86321931657349) (lf 86321931657349)) (node (lf 1441187619047669792) (lf 936831194992132104) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7986798631) (lf 140749300858916) (lf 7986798631) (lf 7986798631)) (lf 3342697)) (node (node (lf 35736342700049) (lf 100066027552796) (lf 35736342700049) (lf 35736342700049)) (node (lf 13490495625) (lf 114358604791820) (lf 13490495625) (lf 13490495625)) (node (lf 64329148440629) (lf 1107999870696734788) (lf 64329148440629) (lf 64329148440629)) (lf 878300893584719896))) (node (node (node (lf 4630814725) (lf 864785697394393132) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 123157516910646) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101239449) (lf 9076861015148939018260) (lf 15101239449) (lf 15101239449)) (lf 3318163)) (node (node (lf 24740957921293) (lf 10469212176) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737953558569) (lf 9371810779537410097204) (lf 35737953558569) (lf 35737953558569)) (node (lf 843877) (lf 1044936275599491104) (lf 843877) (lf 843877)) (lf 3506497)) (node (node (lf 100615582834835) (lf 112160387203096) (lf 100615582834835) (lf 100615582834835)) (node (lf 1614019) (lf 1107960283042938888) (lf 1614019) (lf 1614019)) (node (lf 15638012073) (lf 1098975077242667046) (lf 15638012073) (lf 15638012073)) (lf 3375485)) (node (node (lf 8412526040113757855906) (lf 8264952078723155656732) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912724082829) (lf 675618011578810382) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826975162455) (lf 9076861042636729712710) (lf 69826975162455) (lf 69826975162455)) (lf 756694358065217564))) (node (node (node (lf 1543626759) (lf 954870335466537012) (lf 1543626759) (lf 1543626759)) (node (lf 130853696299174) (lf 123158993305676) (lf 130853696299174) (lf 130853696299174)) (node (lf 1827027) (lf 828759098526203926) (lf 1827027) (lf 1827027)) (lf 3490065)) (node (node (lf 1171471) (lf 15033171984) (lf 1171471) (lf 1171471)) (node (lf 12416639129) (lf 9372081002112122585152) (lf 12416639129) (lf 12416639129)) (node (lf 1925315) (lf 1098987168514752544) (lf 1925315) (lf 1925315)) (lf 3490125)) (node (node (lf 18143619751945) (lf 9297933715856727310360) (lf 18143619751945) (lf 18143619751945)) (node (lf 5839069255) (lf 936849886690082824) (lf 5839069255) (lf 5839069255)) (node (lf 139104127590605) (lf 140750777352262) (lf 139104127590605) (lf 139104127590605)) (lf 107212852920336)) (node (node (lf 8486322024707295297670) (lf 9298113862040845713436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449665551) (lf 1153030365788028942) (lf 7449665551) (lf 7449665551)) (node (lf 17249001705) (lf 1153055660864077932) (lf 17249001705) (lf 17249001705)) (lf 1134996726765027356))) (node (node (node (lf 13745036271623) (lf 1135012670153392192) (lf 13745036271623) (lf 13745036271623)) (node (lf 64325255864371) (lf 7822230227550390878248) (lf 64325255864371) (lf 64325255864371)) (node (lf 16980386013) (lf 828752495148040224) (lf 16980386013) (lf 16980386013)) (lf 3178789)) (node (node (lf 1543675923) (lf 864790088797028368) (lf 1543675923) (lf 1543675923)) (node (lf 1581213) (lf 5534689829625983565832) (lf 1581213) (lf 1581213)) (node (lf 15638241445) (lf 140753461166112) (lf 15638241445) (lf 15638241445)) (lf 3539291)) (node (node (lf 828746454143238280) (lf 8265006119719660945432) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1477237857281687620) (lf 140751448113160) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 140203773452463) (lf 1153029269094957112) (lf 140203773452463) (lf 140203773452463)) (lf 116561319460880)) (node (node (lf 101716705222823) (lf 100067101294636) (lf 101716705222823) (lf 101716705222823)) (node (lf 12544200348022960848916) (lf 96766955618324) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1040507) (lf 13422362691))))) (node (node (node (node (node (lf 548871) (lf 14227767363) (lf 548871) (lf 548871)) (node (lf 101716705222821) (lf 117659287601196) (lf 101716705222821) (lf 101716705222821)) (node (lf 14832803989) (lf 1044916484389994516) (lf 14832803989) (lf 14832803989)) (lf 1711436586065690716)) (node (node (lf 40134926016521) (lf 1135017070347386952) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987297813) (lf 9371954888128416448552) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353229) (lf 1062939679260966944) (lf 16980353229) (lf 16980353229)) (lf 3162407)) (node (node (lf 29139004465171) (lf 1144013269854748688) (lf 29139004465171) (lf 29139004465171)) (node (lf 1417373) (lf 7305577260705321746440) (lf 1417373) (lf 1417373)) (node (lf 16443547813) (lf 6789149506826970382372) (lf 16443547813) (lf 16443547813)) (lf 3473761)) (node (node (lf 10478164982626875818004) (lf 7896125281440327368728) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13490512069) (lf 1153051256106614792) (lf 13490512069) (lf 13490512069)) (node (lf 139654017630382) (lf 140751448506424) (lf 139654017630382) (lf 139654017630382)) (lf 138551552344080))) (node (node (node (lf 7158066364012550996100) (lf 810740302842593320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 112162266251316) (lf 1417261) (lf 1417261)) (node (lf 14430036119) (lf 8707691946493453205524) (lf 14430036119) (lf 14430036119)) (lf 17249050849)) (node (node (lf 900812294652502148) (lf 1144037461594194016) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 135802102669463) (lf 9371900847131911159852) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401457348640) (lf 108863462883360) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3424565)) (node (node (lf 7822230220957885309074) (lf 7895909108658213191704) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 175926222979104) (lf 738665108095631368) (lf 175926222979104) (lf 175926222979104)) (node (lf 16577847527) (lf 936857585150640164) (lf 16577847527) (lf 16577847527)) (lf 3482023)) (node (node (lf 319523) (lf 117658213859356) (lf 319523) (lf 319523)) (node (lf 8560226109437932765320) (lf 792723703766220812) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13724936101522781798452) (lf 1153051260133146692) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 954852741401444376))) (node (node (node (lf 10000375941) (lf 963864889196724268) (lf 10000375941) (lf 10000375941)) (node (lf 34637770711055) (lf 117660629778496) (lf 34637770711055) (lf 34637770711055)) (node (lf 1843353) (lf 828744798566613014) (lf 1843353) (lf 1843353)) (lf 3514795)) (node (node (lf 81000833945388945089052676) (lf 1144000075715018768) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638497305) (lf 9371954894725486215220) (lf 31339638497305) (lf 31339638497305)) (node (lf 106994141370981130044981282) (lf 140749836845088) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260741)) (node (node (lf 963870386017198226) (lf 139648178307096) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 46734412161093) (lf 936838891573641224) (lf 46734412161093) (lf 46734412161093)) (node (lf 130857723322570) (lf 936857585284857894) (lf 130857723322570) (lf 130857723322570)) (lf 3506557)) (node (node (lf 88858040197222780681601030) (lf 7896026204447548293148) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323533) (lf 891790796242812942) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114783987) (lf 1071984268622545000) (lf 17114783987) (lf 17114783987)) (lf 878301993364799516))) (node (node (node (lf 9597689991) (lf 1144013269854748707) (lf 9597689991) (lf 9597689991)) (node (lf 106114751783085) (lf 138552693194836) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510321741) (lf 936856484699471894) (lf 6510321741) (lf 6510321741)) (lf 3211543)) (node (node (lf 95667109314694) (lf 954855485616750608) (lf 95667109314694) (lf 95667109314694)) (node (lf 12953526441) (lf 129749620097051) (lf 12953526441) (lf 12953526441)) (node (lf 7315726437) (lf 134154378182688) (lf 7315726437) (lf 7315726437)) (lf 3375445)) (node (node (lf 10330428900450345582600) (lf 7379508360984463310872) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 98531217821732469624815622) (lf 936856483759947784) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1135037413930401964) (lf 1099005864239333480) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 94568939094032)) (node (node (lf 31338833174537) (lf 9372080982320913285148) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027423944) (lf 8707908115977032499214) (lf 14027423944) (lf 14027423944)) (lf 17248985321) (lf 13087637548)))) (node (node (node (node (lf 1204357) (lf 14362894422) (lf 1204357) (lf 1204357)) (node (lf 128105521160357) (lf 98967723868206) (lf 128105521160357) (lf 128105521160357)) (node (lf 134704470204565) (lf 1107966880112705556) (lf 134704470204565) (lf 134704470204565)) (lf 14093884496544902398014)) (node (node (lf 79791760605864921497911300) (lf 1008918479804039244) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716973625493) (lf 7084360466799689891884) (lf 101716973625493) (lf 101716973625493)) (node (lf 794719) (lf 96768163627040) (lf 794719) (lf 794719)) (lf 3326247)) (node (node (lf 46732801155093) (lf 1144019866924613648) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362592311) (lf 8781316786604770230280) (lf 4362592311) (lf 4362592311)) (node (lf 7449944167) (lf 828759099465728036) (lf 7449944167) (lf 7449944167)) (lf 3162467)) (node (node (lf 120956816359564) (lf 9371900836136794882072) (lf 120956816359564) (lf 120956816359564)) (node (lf 128107132035271) (lf 7231790286609372577804) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986913395) (lf 1153052358839484472) (lf 7986913395) (lf 7986913395)) (lf 10201096216))) (node (node (node (lf 2483101701) (lf 954855490918711336) (lf 2483101701) (lf 2483101701)) (node (lf 1351139264859291660) (lf 138550545711156) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 15101255893) (lf 936856484565254164) (lf 15101255893) (lf 15101255893)) (lf 3162371)) (node (node (lf 9597722763) (lf 774702701744422928) (lf 9597722763) (lf 9597722763)) (node (lf 135252279746710) (lf 9372080992216517935150) (lf 135252279746710) (lf 135252279746710)) (node (lf 17248821471) (lf 130853695766560) (lf 17248821471) (lf 17248821471)) (lf 3359035)) (node (node (lf 1237015) (lf 92369177608216) (lf 1237015) (lf 1237015)) (node (lf 141300197695665) (lf 882780298318970888) (lf 141300197695665) (lf 141300197695665)) (node (lf 16577781927) (lf 1098992669294493732) (lf 16577781927) (lf 16577781927)) (lf 3211639)) (node (node (lf 88253503491431971867082756) (lf 6641584557038233780252) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758980235) (lf 1153022669072302092) (lf 13758980235) (lf 13758980235)) (node (lf 16980549875) (lf 1062963874557165638) (lf 16980549875) (lf 16980549875)) (lf 1008913529116033048))) (node (node (node (lf 13221666949) (lf 1144008874291871788) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 116561655005256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 761931) (lf 1062931982679539734) (lf 761931) (lf 761931)) (lf 3211529)) (node (node (lf 112711552966797) (lf 12080021520) (lf 112711552966797) (lf 112711552966797)) (node (lf 11511056563710483300376) (lf 9298113876334496874550) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1876163) (lf 1062957271447273504) (lf 1876163) (lf 1876163)) (lf 3211591)) (node (node (lf 1253401) (lf 7895963151853741735960) (lf 1253401) (lf 1253401)) (node (lf 117111747322053) (lf 6789149491433807593480) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693613) (lf 1153051258119880742) (lf 7315693613) (lf 7315693613)) (lf 3473791)) (node (node (lf 100617059377319) (lf 8265006121918684200988) (lf 100617059377319) (lf 100617059377319)) (node (lf 8117504253868195217548) (lf 1107963581577822222) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114783927) (lf 1099008065410072684) (lf 17114783927) (lf 17114783927)) (lf 900827138327379996))) (node (node (node (lf 10134610055) (lf 1008906383028650038) (lf 10134610055) (lf 10134610055)) (node (lf 97318457409704) (lf 139652339056726) (lf 97318457409704) (lf 97318457409704)) (node (lf 8389369941) (lf 1044949472826425366) (lf 8389369941) (lf 8389369941)) (lf 3424537)) (node (node (lf 9346855575561) (lf 918828887084204048) (lf 9346855575561) (lf 9346855575561)) (node (lf 516147) (lf 114360216150052) (lf 516147) (lf 516147)) (node (lf 7315693637) (lf 1108013059601661984) (lf 7315693637) (lf 7315693637)) (lf 3359063)) (node (node (lf 101715094462601) (lf 9371756720948718764056) (lf 101715094462601) (lf 101715094462601)) (node (lf 8486466154191170060422) (lf 936857583271591944) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909419) (lf 140753327489132) (lf 909419) (lf 909419)) (lf 100066497314832)) (node (node (lf 57728185999397) (lf 109962437656616) (lf 57728185999397) (lf 57728185999397)) (node (lf 5839167571) (lf 6789077440436839301140) (lf 5839167571) (lf 5839167571)) (lf 2007225) (lf 12080144436)))) (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (node (lf 128105521160329) (lf 116559910174766) (lf 128105521160329) (lf 128105521160329)) (node (lf 65426780905495) (lf 9002749779680795328532) (lf 65426780905495) (lf 65426780905495)) (lf 140754603131102)) (node (node (lf 92919001325703) (lf 1008922875703066708) (lf 92919001325703) (lf 92919001325703)) (node (lf 1499191) (lf 8264952087519248678956) (lf 1499191) (lf 1499191)) (node (lf 1040479) (lf 114360349671456) (lf 1040479) (lf 1040479)) (lf 3457325)) (node (node (lf 83417800140907063963435012) (lf 1144052852273938448) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8523341879) (lf 675614713043927048) (lf 8523341879) (lf 8523341879)) (node (lf 7986864231) (lf 1044931881579905060) (lf 7986864231) (lf 7986864231)) (lf 3211625)) (node (node (lf 35736342732817) (lf 94568469331996) (lf 35736342732817) (lf 35736342732817)) (node (lf 128106595147913) (lf 96766418747404) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007157) (lf 1044949475913433156) (lf 2007157) (lf 2007157)) (lf 878296495538143256))) (node (node (node (lf 4630618117) (lf 810742501865848876) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 112162400469046) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761481) (lf 1153030366190682132) (lf 1761481) (lf 1761481)) (lf 3260675)) (node (node (lf 42332338626571) (lf 954846689523597328) (lf 42332338626571) (lf 42332338626571)) (node (lf 35737953558581) (lf 7822284277342989189172) (lf 35737953558581) (lf 35737953558581)) (node (lf 141302345474257) (lf 882806686598234144) (lf 141302345474257) (lf 141302345474257)) (lf 3375425)) (node (node (lf 10256777027746147745798) (lf 100065759117336) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 581699) (lf 1062924286098145288) (lf 581699) (lf 581699)) (node (lf 13282128667113555558440) (lf 1153051257985663012) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3449251)) (node (node (lf 99517413531813) (lf 8264916049926136627228) (lf 99517413531813) (lf 99517413531813)) (node (lf 12249124504285601153036) (lf 9076861010750892507148) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104664330421) (lf 140751448621126) (lf 139104664330421) (lf 139104664330421)) (lf 10940022812))) (node (node (node (lf 1543577607) (lf 900818892459933748) (lf 1543577607) (lf 1543577607)) (node (lf 131403519221903) (lf 139651399532616) (lf 131403519221903) (lf 131403519221903)) (node (lf 104576584825608356753915930) (lf 792723704437309462) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3178765)) (node (node (lf 918828892453707914) (lf 13690830864) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 106115288719529) (lf 9371900858127027437632) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892547) (lf 1044943972181000224) (lf 1892547) (lf 1892547)) (lf 3457353)) (node (node (lf 18143619768329) (lf 7527046284777389129752) (lf 18143619768329) (lf 18143619768329)) (node (lf 8412634141899923931268) (lf 140749300629512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68726792429613) (lf 140749837828152) (lf 68726792429613) (lf 68726792429613)) (lf 89620398407696)) (node (node (lf 8486322024707362447522) (lf 8265060165114212745244) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8707854109071898083468) (lf 936839991487938574) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9372058511608756486326) (lf 9076861061328427384936) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 954870333855924252))) (node (node (node (lf 13355901063) (lf 954868685058244672) (lf 13355901063) (lf 13355901063)) (node (lf 3691421747) (lf 6641602578033813061672) (lf 3691421747) (lf 3691421747)) (node (lf 8389369885) (lf 9076861016248450646038) (lf 8389369885) (lf 8389369885)) (lf 3473693)) (node (node (lf 1224996691971784712) (lf 918829986595848208) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11585104751532353863706) (lf 1108015258960576620) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 6778560549) (lf 1108015258624950304) (lf 6778560549) (lf 6778560549)) (lf 3391835)) (node (node (lf 10268876937) (lf 7896026202248525037592) (lf 10268876937) (lf 10268876937)) (node (lf 40136939708425) (lf 1071971069651173384) (lf 40136939708425) (lf 40136939708425)) (node (lf 909359) (lf 7305793459875714990136) (lf 909359) (lf 909359)) (lf 109964249595920)) (node (node (lf 97318121824421) (lf 138549740404776) (lf 97318121824421) (lf 97318121824421)) (node (lf 64327135158293) (lf 9002686729286012026900) (lf 64327135158293) (lf 64327135158293)) (lf 1908921) (lf 12886237248)))) (node (node (node (node (lf 1335435) (lf 17046986878) (lf 1335435) (lf 1335435)) (node (lf 8560118005452542083208) (lf 139649654702126) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14430134471) (lf 140749300727828) (lf 14430134471) (lf 14430134471)) (lf 141304359002305)) (node (node (lf 900803497552822404) (lf 1144030864524427348) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 65424767508503) (lf 7822284272944942678060) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843297) (lf 1107976775717404704) (lf 1843297) (lf 1843297)) (lf 3408175)) (node (node (lf 117108525703317) (lf 6641530511643681980440) (lf 117108525703317) (lf 117108525703317)) (node (lf 175926223028280) (lf 8707538817509052563464) (lf 175926223028280) (lf 175926223028280)) (node (lf 6912794663) (lf 936849888569131044) (lf 6912794663) (lf 6912794663)) (lf 3285391)) (node (node (lf 53328528744465) (lf 105563585773596) (lf 53328528744465) (lf 53328528744465)) (node (lf 15638077641) (lf 1044912086343483404) (lf 15638077641) (lf 15638077641)) (node (lf 68727329300533) (lf 140751448604740) (lf 68727329300533) (lf 68727329300533)) (lf 864780748853870616))) (node (node (node (lf 9463472261) (lf 900827139401121836) (lf 9463472261) (lf 9463472261)) (node (lf 11611185293) (lf 138550679928886) (lf 11611185293) (lf 11611185293)) (node (lf 1745097) (lf 1153051256911921172) (lf 1745097) (lf 1745097)) (lf 3326211)) (node (node (lf 42333143965709) (lf 810733698323546128) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737953558553) (lf 9371846808334429126708) (lf 35737953558553) (lf 35737953558553)) (node (lf 942181) (lf 1062950674377408544) (lf 942181) (lf 942181)) (lf 3522881)) (node (node (lf 100615582834823) (lf 116558433779736) (lf 100615582834823) (lf 100615582834823)) (node (lf 1630403) (lf 140746615422984) (lf 1630403) (lf 1630403)) (node (lf 1049465172316979368) (lf 1107982276497424422) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391869)) (node (node (lf 8412490009117514285188) (lf 9297969746852769595420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713566560397) (lf 738668406630514702) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826975031351) (lf 1153051260267364422) (lf 69826975031351) (lf 69826975031351)) (lf 774708756574732316))) (node (node (node (lf 2617368583) (lf 963869287243235380) (lf 2617368583) (lf 2617368583)) (node (lf 130853696299150) (lf 138552156323916) (lf 130853696299150) (lf 130853696299150)) (node (lf 1827019) (lf 1107982275423682582) (lf 1827019) (lf 1827019)) (lf 3522833)) (node (node (lf 1140973575) (lf 16912449552) (lf 1140973575) (lf 1140973575)) (node (lf 12953526453) (lf 9371900864724097204300) (lf 12953526453) (lf 12953526453)) (node (lf 1925283) (lf 1107994367903711264) (lf 1925283) (lf 1925283)) (lf 3539277)) (node (node (lf 31338296188949) (lf 9371720692151699734552) (lf 31338296188949) (lf 31338296188949)) (node (lf 47833655336967) (lf 8560117987306438590472) (lf 47833655336967) (lf 47833655336967)) (node (lf 130307497500845) (lf 127557308907624) (lf 130307497500845) (lf 130307497500845)) (lf 1335312)) (node (node (lf 1384489) (lf 9371900838335818137628) (lf 1384489) (lf 1384489)) (node (lf 1504262754990112838) (lf 1044949472289554446) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 2105591) (lf 1153056760375722092) (lf 2105591) (lf 2105591)) (lf 1135014318951071772))) (node (node (node (lf 22541129293831) (lf 1144019869408149568) (lf 22541129293831) (lf 22541129293831)) (node (lf 64324987412517) (lf 7084369471799921393704) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101304989) (lf 882795691481792544) (lf 15101304989) (lf 15101304989)) (lf 3195173)) (node (node (lf 10134659219) (lf 900818886352863248) (lf 10134659219) (lf 10134659219)) (node (lf 2072769) (lf 666607513789169672) (lf 2072769) (lf 2072769)) (node (lf 16443613413) (lf 1108019656671526944) (lf 16443613413) (lf 16443613413)) (lf 3318163)) (node (node (lf 237595) (lf 9298023787849274884120) (lf 237595) (lf 237595)) (node (lf 1477220814650114056) (lf 8707908112678497615880) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 139654017663206) (lf 936857586492817464) (lf 139654017663206) (lf 139654017663206)) (lf 117658683621392)) (node (node (lf 97318121824393) (lf 105564659515436) (lf 97318121824393) (lf 97318121824393)) (node (lf 12544308438262509879316) (lf 828743699054985236) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2072701) (lf 13423370312))))))
set_option maxRecDepth 524288 in
private def p23961 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f5411c818d1d293b5e03c8e2c8da3146c36881389dab347c769c15919053b4628284091cb91c3e19e870e9d9f015c09c800301213b360ab8c829d970a8475b4ec986e60e1c29b84eb1a493b1e017802b17511b4675786d08a37146c20b83669d8b3a6c02d8ec38e360244760c6ff0ca53afe0b8806901453af6296806d06dd04de02e81369ca306947284eb7834e3ada75dc42706dd3ae600581449ccb069c0f381cb1cca024275bc51500c2073275ac33f06d13ace0d380fd02aa0a6c0e681391d631a2c757c71f0cd1085e10b83a501493ab6039836c9c3b01e470e414b884a0da20a3c14b002e051a755c5cf0c293aa66808c8d050e3042753caff16760a1c5934ea5835201240dd4ea3858e0ae416189708ad700740658df88acf15ac26585669d4317ec23980c1192a15641178e9f8e8a1a5e39386969d3b063c07f8df88d371b0434d4e9b8a2614da74cc225049d3a5e28481c28c8715cc3214e95815e0342749c0c117613a463c6819d0fed37c62fe85731be13a3e07f81449d1b1c5439c8e8b8d0e03840e546a1849e17f435049d78182275a744c5011c1d351e28985151a8d06c60d28035045606c2743c0ff02513a1605780e29d0702bc06a4e819ac2358c6afc5891abd077629781dc825b04b474046b385ee1b043594e81928606444d44e7f9cfe3a040d189389d03250c73fc19f033a292273ece7d033a065c48c4e7d927206444cf4127825a049a73dc0af01a51ca639d87289cf302bc0724e77853a073273ac2430b0539ce00c84e29ce30cf41ab800d076139be19b806506cd1cae38f872a9cdb05c43564e6b809e0492734c1ab0a56138a733c1cd1ccb161c3264421820610841f8467f8cfe1cec3274e638b0e1c52730c7430dd71cdc3754e5f8bf637c272ec33d073a01141ac4e5b8e06129272cc3350691395e39c86cc9cab31ec65581e5191d394e0d281b08c0717ec3014bef82ba055c0b18bee8c0317ec3004e51850213b401c81b29c9f0b2c34387390d51036e07f812481af035c00680da9c93171c3118616993b0c441914c958ab2181a5e6c48d178f068c5e0c4a712fb0c8c494c7090e161af238cc4990c4a1862096c19f03322462093c1271252065c4be4127832206744e740a7824e003c09640a5814e002c05246ad80d20292342c04f06a918d600e801701c918ce00486350c6502c605883bd01a9075603b81d48cdf171c30b845d0b29198e25386110c7b37b438046398e6e19ba0eac33f085a14b41b8408189f60d4a002c05900b6015407a8005178e329c64a8053010103ae27681b0800b03d402b805900aa014c0028bbd18863114040c25301d501fe19f8684800b03d402c805500a600147248ca9179203ac03f8bc104ae327203fc25504a62f32002c1d501ea01fc03e808100b201540298005000239246548bc9192e094c0d585311c9a388c0ec8ce3054607dc2878cbb190613b429b87170e3218d431c867f0d5a06c41668227063609c208bc683022e18f43314e4d8356149410081d89c97171425f85369c8f013c09446ab9c761aaa721c7390e2938ae113827099b703fc0a446418e3e1ab20eac0f500ae016402a8053052e07547238bbd188631141298e2283ab0a5c07a807f0102016402d805500a600140008cd5178e329c64a8253035607740ea84c909a61434295852503ee336c66b8c8109da190429b8e2b0e2e18d433f81b1044e08ac7218cd89c93014c71b4e479c8e016407a8053192e38de19f8e369c8f0a5c07a805500a6388c7238ca904a62f22723c53100a60e347184e45867a06a402880269c870f0c2b24e419c8214da396c63d0e59390671d87169c7f142402883569c7b1bfc3644e3b8e7619fa71cc2b7129138de213838d06d538d61c78e138a4638c2342c427071a0dba320c50f09d600140008e130a6e030438e81b10c821a12719c33f06d538c619f836c9c5b0cfc7164df5803a0532371cdf50dc538be2a1857e9c5b14c41b64e2b9992388c6494e29867e0dc2713ce17094d389629883709c4706ac29881dc9c27143c70946e18e9a1b82363c1190d8e198638f86609c4311ec1e74e1f8e761b1270ec53103b5386e38086ef8e9a1bba70cc65d0e05191632286e28d2b1d0434a4e179bde1c0a70ac6c90dfe1a0a709c007000213ac1a48e118a6e1b1439d87169c1f150c2b147218e42162a706c6a70e6e1d0a705c4d509b615fa704c4c9099615fa703c6790e8d1d2e2c687218e961d343904e059bd6154c3a2858b0e4b1914392460d8bfa125c2b9860c9bd317f42b98de8875f0ebc2314df78bf637da701c1e5191519ce35c865d8e8219ca18fc64b063d191e323865c9c030d041a184629bff0fbc1ff4dfd80ee0db26fdc553045d37ae23b85530c0d1cfe0bf8477030d192e6f786b88c8717ec2a9858b0e421c8c32586430dc21cfc303844d1bd537e60c78303025137de23b86048e1f14141ac46bf8cfa161e39c86868b0b1614269858681d303a400a80ea8c93192435f46a58c921a92318c6310e1e131a350c6a10c2137d6393874e8d431d3c39386a08d3b1d3434e4df381fe009a6f8c58b0c0e1c8c6f7c7410e7d37b63a6874a9bd7113c1f04de98626125c3088de7864637963a5874d0d6d19e632386789bc7123c25344ab82fe11ac0cd8186895312ac22684a89bc30afc192c30f0649) (q (ReplayFast.packedGroup 6 0xcf41b5414b867a14b40a543cb8d0e1ce4326808b1a8e03bc2808ef91751000e5a38d29012a0dec692833d06f2349c1b983cb0816013c1ac84c91bfa2d1c694809506f6349419e83cb08160dcc02783590a0a34bc26483791a4e347c0018413084a34c414f851d06da3422001cb471a3e056c694809506f6349419e83cb08160dcc02783590a02132427283791a4e0dbc03c8d471a12145477e86870e72320c326808b00063ac21e5c09506e62d1c694837b1a4a0de4693833d0796109c79843cb9a3e2d1c60a8161012a34a41bc8d2718b203f41e58413084a34c4288829f027219b435a87350b8a163c79543cb812a0dcc6948b4706f2349c68f8c1502c20dec6928c591e5e0cf4299836f0a5a14c469882b1043e0a7c0be894a854f1c0c3a086e8854b07f479641738ce60c7204acd15168e34a474a8095082610942138d3118b20a9468f837102e61ad432a866d054d0dc614b82a11a1207f478742a79d9a3b3a152c29f02b605cc35a8f3482e7144472540959d2a34545a38371012a016437c81fd1a1102561b88e95168e34a42738c5902e60a946988511012a01dc694816b052e0a8c68481a71c3a0732152c1731d2a139c62c807706e22d1c29682a71cee0f2a0b9ce9509ce316403b837102e60cfc69486550ca60a9435a86ff1a121c7434681a70a2a073414b8149001e14dc76484e509d213ac6978ec31a493b1e1fd8e25866a0d2a273c3711a523894684851509ce34c47658e1d8d1e1ad438e853709d23cf2273cb4709ce3a542968e1c9c4b2d1c2738e950a62387676683ca89cf0dc469486530dfe1a341528d091d96179469842a58caa1ad438e83711d2a0cfc68a8d29035601e429881fd06de38741528f2686e33a5419f8b471c4a34a468f84e71a62144474a83710a623424049868f1a661ad438e853709d217a469744e79a2a2d1c273805900ae01546848c5917aa094c0ee44e79d2a14b41b8c371168e3bac1e5ce95067e34545a38d2900020244018802d1d8e349460a838708161a141b783cb09ce351a1b8ce95067e34545a38d290caa0dc435a805300b2015c02a871d1a1231645ea853104a60dbc0ee8f2686e33a5419f8d151a52195432986b50dfe1c74346837100ee3cec698851101263b24684853106dd3cee694852d085a3b2428785151a5a3cec6844f3f834e07321b8c6530dfe1a3432a86b50e3a3a5419f8d2918b23bf468480790a620dc41b78f279e4e34c277ec1a70a2a3bf21b8c3711d2b349c76c8e949e7b17bc6974f3b84aa077273bc16b1ced3ca677a81d89d2b347c5a38f290d6a19547758e949e7303bc0474e9580b63a52794cd290e3a3ca479541dd80ea06ac15481dc9deb094c12a8ef49e6f176c6974e4b8e3a1cd47254f358caa19b47674f2d83563cb274ac0011d2a02421b8c52d067e0dc2712c05300b238946844f339a62177c6994f3180ee0daa797cd2900f23b746848ee51a5d1be602c8f2f035634221b8c07906e11bc637887370df13cbe02c80571a123164796c2a31c393cae69785e91a653ca62748e9a812b3054016809501213c9e2888ec89e2f05d478b4f2586e638c277fc0771dfd100e20184629bfb37f462c4f0d80e639e2216c33f00ee10b41b74eb380c23aca28ec1e700b21474786436d867e01e41b64f238a4214fa790c2150a7d3c7e27983fb0b553c7614e8e4f01253c6e00e80ec9e3305dc78bc04101453bbe27d8eee9df7019477d4eef88163bba357c74d0d5e0bda206c40d1cba3492368c417053e1b4278ac29b1de53c4e0bb8041013d3c4629e809e9e1f06ac70e4f0d8126163c2e2872d0d1d259e60a8d1f1a5e0a5414289669e170cf41ac4f09982a3c1e0af8c829df73bcc04982971df634c2782c485031d3c0e26585828ccb1ce43324efd8536073277cc33d00963bf2206c40b081a3be46924093834e024a780c0fd02713bfe291833f07263aea726c2531c993b8612180e68a370cdc150851b1de63b843694efd87960d5a1e4c3c9077e118a77dc42902913be62798d2e9def171c271472d8d6a1cd20edc1ab03b51b2639686c89cef305404ac15d1905024e28e8e768003024c000809499b7150c2c1416b82d6336a777c33d1ddd3bc60d3851d05420732694cef11a513bd669683dd17a93bbe0278eee9de7069c28f81cc9de317c46994eef87360d62733c1a702b60a6c73380929dd7058c6414e8d84aa3932745c25503b1351e7468c831a8e0dcc7458b4700d6342468a8eed1a3e07a47688d2f00d634240348c590016005c14d81591dca3adc60a868702ee102c39c81290d5209e41654e8b81e60de45ea80731a4d351e74680531dd62d1c036806b00ce34246a38bd51d16077c0f48d1f02f60e740524e8b9d161ce438a85369ddb05ec10980a49dd7320c69580f317aa34542c48d2d1dd3095c0744e8b834e3a2a773c71b0a6d3b9614d82851c9e3ada76ec00b00361414761c40906b13a360298d251d1a2d1c018837b190603cc5ea807100e601bc6848d471a4e31640f58edd02ae3b0a771ce1f0d9d3ac60d38159053607a409a8eb103993b8637f868c9d1b014c692806d1a4e01ac6a38d0900ce2f5474681e91dbf3b6468f4e8d834e3a3476ec3750a6d139e005801509ce34ac275823d1a4a0f2c06a4edb9cae1c5276cc5f51a653a56641802d182a3b1c01480f31a2a) (ReplayFast.packedGroup 6 0x103c387494f80da38ca3a6c06d0e21002675780088e8313e429f473b8e62003c0348171028914ee29d85e30bda165427147398a4214fc3108e088e6f18ac198473588fe063a398c06902e2027a396cd1703d23412393c2550e3f14ac0ec471d8be23472389c53106dd1c46291836e8e1711ac252470980b2399237fc3791d891bf60f38e668df717ec7024349866a0d22031c33d00c51be603886868def019478a40eb834a03aa37ac5fb1929061e0bf8186836b06940da41af834a06ba0d9c1a5036506260bf8188831705fc0c5418582fe06121a6c3350699071e0d381c686cf0cdc1b341cb834e072a0e4c1a70391183e2fe860e8d8317ec6f546058bf61812303c5fb0c0d18462fe86108cf71b0433d465f8d82197a36ec70b0e111ad638586dc8ce31c2c338463f8d6a18fa32ac6b50ca918ee37f863a8da71bfc369466b8dfe19aa36dc7270db51b5e39386d68d231c9c348465b8e4e196a353c7370d4d18de3a0863685ef1d0417b46d98e821b62358c74d0d611bc638f87308cb31cec32c462f8e7218ba263c713098d1ba638884c688af1bf422b46d18df6115a358c6f508ad18de37b845685ef1ac417b40098c6e0022317c62f001118ee31d80088c7f18fc00446cd89b6158a362c5291d69085e0bd82168d5b019477946a9867e3ab2278c1a91d2d06c627881b088430d0c210468f83de3942342c33d0d0910b603b8e3681030cf4040407f80ee01fa0ecc1ab03b1075e0d581d687630d041d841c38352070a0e0c1a9038106f60d481bc837f06a40df4355867a0d521adc33d06b50dbe19f836e87e30d0c1f841bb835206ea1abc33d06ad0d4e19e8352879714b4216436b80e239321a5c0791c450a8e19e8e3e80c70f141ab40038696000c03182a303be1a3c21b86ac8697000c03180690546077c347809d001e0512151c6a9086e0dac693834b0006320c1e5868f00ca342403180690d8a051c1518d1f02be3a3c60a46c586c6253a354c3cb0d1e000c356806287970dac693834b00ca0f2c684468f800605c4031468783fe02821b5c687067e000c0318069084e0daa343c395000519b60348e8e839b14540d3852f0399024e03581ab03fe094c0ec40638d0e000c049806b18b2018c3368d268d0f000c049806b069619b629883951c61024e62c8d090126018468a800306960e54776409398b23424030809306e63b546848d1f1a52000c030834b03d201b469985e91e2634bc7728c148cd3048c206c01d01a1024e62c840d0125198e03685c58a5238c2206c00302f60d2c2068d31072a198c69485c50cd2077c05246698a2214bc76545c580060d2c1ca806d0b89024e6948003069610346988511072a198c0368d1f012617167168d08881b0e5419f84251d790d6628983591c863a6a1b8c5011df10d2e76c834b1a3e10341b98f090006347c0a783710cd910362e28d1f0696349c2068f088b8b34243348003182a0104035834b029e1712336ced318b119a676c834b1e0e347a331c0031a5213a42758d2f1da23492329c6b50d1d0fd60f48efc86b3069c19b86870d9a07341b38297082605221a5c34b1a4e3b7c69485130ca60dcc1ba8d250816000c7688d2f06b234240bb837118b201040f4829b1dfa1a1c39c86a9059609e469981290bbe03ec1fa8d3086e301041b84359800605dc02083588ca7194c6848edf081b103400181771a52144c0f485370e2a1ce43438efd18b201a407f8efa8ca7000c03581770082171668a856b83fe02721a4c03701820d22206c0031a521394275840c89cf01141ce8ebe86973b641a5441d8a4e150c27143698922198a1a5cd1f182a34a4693851300060d2c1ba8d251da234bc1b4817118b203f41fa8f3287f307a477243f58b1e0a7c20b81390b8a1cb43364369982a347c0018d291a4e0dd46928ed11a5e01141b983691a1207a47728c5906e301a404f436980060dcc6948d2706ea3494022835980d60da4051434b9a3e30546948d270a26000c5778aed06b231640b883711a4a13ac2738d0903d2024c74d803b066e1c5c38a873b0e721b14366834906960d9c1fc83f509260ea422b86f10839024e0f480930a5f398c29b44e780060d6462c817100d2349c1e58d150a5e139c5ea452f800601a4129851d813a146e00680e689cf06ac77a83dd03b214ac69643cb86d2000a1b8c0031da20e744b343599a3e3054693800301fa139c69883591a1201ac1b883cb1a290d6669481e906b10f2e693852f0795139e19b86d0879706ac7944371982a347c693800303be0d64684836983fe34521accd290a363b9479b8d308297094c07440039a522d1c00181f31dbd0256244856a80072d1c694809506e60dec1bc8d251a4e0cf4001805300b2015c6848c590a623aea001cb471a5202541bd8d25067a0de469383731a2a000c0a5840b009e0d6426884c90a0214146958d2f06d2104c21284271a62316428883710b1e1714398871f0d163adc684858903fa01e47458d2c82972d1c694809506f634941bc8d2706e6052c213833d1e61052e5a38c15005a000c694809506f2349c1b98d1518b203f40a9814b082610946988371027219a438f868b1d6e3b5c684414b9a522d1c04a83791a4e0dec6928373029634c427380731dba01e45ea8d2f1a1213a41e58eca89cf34a45a3809506f2349c1b9837b1a4a))) (q (ReplayFast.packedGroup 6 0xeb42a3466183660b2e35582ca8233198408c4e978a32072a715ce2b035d398e0048b851c87058c67b4a81838a362c63b82b105362a021b5c4fb1b4902366ec8e431ada02346eb800b00122e141b58e629d2b057467b4e4b80122e141d2c0f519ed0dae1b58be907ba0e946de408d8052002c0068009170a07ac0f88d4d1ada34d4028804d0092369461e8bb7011a36f41ee8be904a6039a046c4eb00122e141bd81f11a6a35b40f98d8b03d635340ef8e4b1e5a2fa463b805501de054c119828d011a06f432785071c3e3a2e7638dda9c87390c6ec4e779ca2375a732c009170a056c0a98d8b051e30f2721c009170a077c7218dbd1cca375c0f981f11b1635b469a8e6784660a340dd4e6580122e147328d3503c6353403c83a49ccb148c0ef84fd1ba20e3c29f4e639a9a079c728cd8b1c9b17cc6ef4e4b80e6077c0048b8503d635346b682530a620762721c1df00122e141ee8be91c86375c0f581f303e235346c58d6d1a6a01c412981d90992391e14681c09c87077c0048b851ada0dac6a681e31a6a13f471fc233037d38de0798cf69c6b00245c28e2d82ae33da6f5c3dd17d102de14680b6814701ac0514d298a36027a693c5f71bad25ce2168dbc921317b46ed46f980760a040d9466780c20a6c79f4009801235b228ec03d06ea14740d9409981321c5a2b5cdeb0141147671d87171d350e9671a8dd0822f13ac6d240b7847e06ea049c3c51ba100d60e08301037d002608b8d4d15de37640498be9001202da019c509037d002608b8d4d03fe01ac0048bb7007e34a40504009822e35340ff8f0f052e01ac01a8c3d01262fa405580331ba20e4438980a1014a104c0228043029e05046d28d3518ee0cd40d2805d01fa002409c41179a4e045c0e28eed1b160e94052817118ee0ac414d8a34874b3bb46c58117006a30f40ef82150412375c69a851502971a3c2768e40822f024c5f4805f006a30f41b98dd11dda362c08b8da50076052c69a84f703c20a040d9867d0b0e0e9405282151bae14541fa8375039631dc6de824900fe14a46ec43a5829634d408b8da509ee0dcc7768d8b03c200d461e803b050206cc33e866501262fa402f817118ee0a6c09a414b806a30f408b8da500760cd41b98eed1b16024c5f4805f034e010c10480a11d7e01b463b8dbd01fa0a6c1ba81351bae199c27e8633037e02ac11a8bb6822f0dcc6e88eed1b16071401a8c3d01262fa408b8d350546082428483c509ce39745db8c7705623c1467b829b01e2060c4604117806a30f41b98dd11dda362c7688ddb050a01140498be900be00e427a81e1036619f42c3814b1bae085427d811700c62eda0a5c6f907ea01a463b40b787ba36f2054c5f11bbd00d601a8dbd00da0e54789403582ee01040548d4d1a4e3c4c0528eed00d2077c10a82091b160ac463b8dd71a6a1bdc27686891c7602dc1ba8dd11b4a259c2058ddb06aa0a0c1e281b3006a2eda05bc29b12e6056467b40a980d615aa04cce3b0365024e04981df00ce02a46c5809902f6027204cc0b71a9a026404980431a6a07946eb83a31ba102de0548d8b0126077c033825302f61472054c0930152375c0f4814b1a9902a61d2809980ce024c0ef80a1008634d405280a91bae0dac6a681e1013102a60f7809982f6362a049c067016e08540ff82131bae35346c580931212369404c80a906ea37446de8f13187a38cc21684131d6631da054c0991212369405b82091a6a08546eb8e2d176e00d427682131b1602a40208dd1187a1a3c3418e3d1cb238761d983e6813324246d280b706e602640544909816e082469a82151bae13b404982131b1607fc6a6806712120dcc04d838b1b7a387403281cd0e2a0a6c2038c77003a0d62484c0b70426362c10a8dd700ce07fc6a686f9808a027c0a78ed11e2605c471b40b780ce02dc6d28045073a028205bc0b70052010c020803f1a6a30f45db84f71a4e045e0528eed029e05c46c58cf718ee0a040c180fd022e06ca330c6610d0102de03380a106e602a603380a91bae08541d280a0815302a419a8e2d09d62edc01b817702f605c461e8d8b18ee03f437c8d4d0562069c03083f50d12387c3198e59016e349c48446f99a4e1be2049c50d0a2a024c6a640a980ce027404f821503fe375c6a680a90a2a007470e8715080e36f4694c3911ba1349e1d08dd0815337447168bb703fe084c1048d35006a13b46a68d8b00ce349c1c8809b1b7a019469480a906b231da693c4ed0a2a027c6938c3d1c821a3a693c16918ee018414d8d269c6f31dc61e83f91bb534a62758d289c5b019c73c4e2384ae039a70ec2091a6a349627685368e3f35b412b8e8487af14540f581ca87a30f4422d83d68267161c20386ad003a3492054c51f00ca069c19b85871cae101c3568367015204cc31744078a3e01942c38ee10395096612c871e8807101c201413581fa055409a4e05894a18dc3814dfd81fe391a6a3c1771a8d37ae224809c9a8f0fcc0924d338486089c1374d319c16175a697c06107e934b627585369a5711ec1e64d298e2a3a6a693c4eb0399349614b81489a3f13a429b4d15842a0292684c4f31c49325652881311469320e2058f0a98b3117c25d4c15853e24da5eac5f106611cb63968d0e975312240c74b479dc60d9a577c1ff00d61c9a484c29b12112bb62208f0a92cf) (q (ReplayFast.packedGroup 6 0x35b461e86f909ca00245c2807f1b1601d46a681e7005a2fa4029837310f6375c290838f0a7e193c326820b1c76161c69a81c70502090c715487b86e6139427584ed09d2369469a887b1bb51be661e8009170a01fc6c5816100ea35340f3802d17d2015437c8e3701151be603a8d4d0df2375c28a8c3d00122e1403f8d8b02c2079c0168be900aa193476085870e360fd463b89730dfe36f24b9c0530a5201dc79285368df337446b68c3d00122e1403f8d8b00ea35340f3802d17d20e3c327864d1c76161c37c8243038d0e3e0048b8500aa38dc75941c780ea35340048b8503ce2fa402a81cb038e147c14d8dbd18ee0e3c75846f984e609c410582271ca634d203fc07f18790db61ad8be880ff00245c28be91c6e39346eb8d6d00ea353428a8009170a07ac0168be900aa01fc0478ec10e3634b46d2836b8a6e139427684e91a6a376c0288972826f142437c407f80122e14016805500a60dcc1bc8dd11b7a14a403f8eb518ee104c07e815301161934332813686b7002471b8b84806b14240288034859b139428485071d1636920ecc04d0a0e0a4c0e041d780960d5208bc387190501d603a8d6c816f1424028835a80eb01d402982550a563c0c02982550a56077c0ec800b00122e1405b8dd703e607c46c58e471a6902de0ef8009170a39346c581ed1c7e34d203ac05304aa14ac5f481171bae3a34100807900ea075c6de836b016e19443208e51052e31dc0048b8502b60b3418d827286d700245c2837306ee0dac29f411780a614ac5f48009170a045c05b837306f20db46de40b780122e1402a8e71176e02dc69a802f1bd502de02982550a5600245c281f7046a01240ec81bf016e01d42848d8b18ee36940ad86558062024208bc05304aa14ac08b8d3503ee07640058583099638fa08bc0530a5613b40468dbd00f2045a1ecc46302020fc208bce29086e38c2046cec10e3600245c283791d35014e32a811718ee00245c28ddf00122e140468053176e0f6438d8ec11d0919566ec808d07b202a46eb86551a6a13b428785369d0b00ac1d24e8384a609ba738c02b00aa3ce232ac3d91bb202a46eb850f011a1954760871b1ce234b46d24e719bb202a46eb8dd10caa3b0438d83d90a1e0234284805107323c2c2048d1f1bb5195608b8c7700122e1432a8ddf80b2016c6a68dbd1bbe3742725c427070e1c4a6efc53100fd19561ec8009170a014c5db802b011a0e961d2808e822f0f640048b8500a62edc015808d00ae195408b8dd092e7081c14881c090f7102437cc0511e15045e3278e1f022e12e46ef41178152375c1f586f90732045a37cc3d900122e140298bb700560fa41f583b3073239646d246559c5a02421ecc0a91bae1be463b83d91a6a13b432a43d980122e1437c8c7700ae014c5db83730152375c6e883791b7a0dec6d28e4b0056023428482a300a20ee41e08f0b0232102c61e8153011638cc326858707b11be60548dd700122e146e8837912e519560298bb700122e14725802b011a015c32a86d19c5a022a32ac009170a02a46eb837b1b4a0de46de8dd106e6014c5db802b011a193c3268e3b0b0e06cc1ec86550da204641dc8e310992134c73846d1878210141a986850a0a30f41438dda87b302a46eb8dd900122e1403c807307b119560048b850152375c1bc8dbd06e638ca1eccd4d10f62fa208cc423083e118a029c0a91bae02340048b8500a60dcc1bc837b1ba236f46d2804b078a1b44151835509ca13242828d3507e6102c03f8ddb005e30f463b828702a603f408c81b280a735b40048b8507b201545f480591a9a014c1298e8487b30f640548dd70caa34d427686f91bb2143c0468009170a0244216cec11dcd0f666e883d91b7a00245c28cf702ae10b463b4e7b80123a545c2465587b236f432a8f0d17d119566b68009170a015437c808d0caa37ae71b808e8cab00245c28055009202a46eb8dd90c9a3b042c3871b0caa353443dc24907ad1be61ec8dbd00122e140188da5005e34d42848dd10da30e1403143d987b200a40258049008e369469a8c3d011a00245c2805b0da23b0474a80908da302a46eb8ddf1ada13ac0468009170a1a3434186f901d6362c113832f04ea09c40fe824307ae35321eccdd907b237aa32acdd90152375c287808d046a07dc0df84e50a6d0f660048b851ba23b0c6ec8009170a016c0548dd70a1e33dc32a83db07b20d9c6e880b3011a2bd457b887b187a0574048864f1c3e1b446d283c51cf60c1c741487b9bb202a46eb850f00122e1402d8cf70caa0d9c1ed83d91ba202cc0468af515ee21ec7638da509d638443684ec78732259a368c4eb0da121ee6ec8009170a016c0548dd70a1e33dc32a83db07b20d9c0548dd71bb613a46e880b315ea2bdc43d87171c3e1b446d283c507323b16205868490f702a46eb8ddb09d23764287808d0a6d19566e880af00122e1402d808d0daa1954762808f0122058c0ab815d033a067c6b68d8b18ee30f403780ff1bbe12e4197887910f6009a762c009170a3b0e01780311a6a369475fc5090732018a75ec2071cc6362a75dc04f12cd018e02580628da3389472c846d07de0edc36d86d0841f083c27e8eb7851e0702355c2830d553ace0048b85011e022c0ad816118ee30f477f8eef1b7a0ddc6d24eb180ee384a756c4f71cb11aae27a81b28a8f) (ReplayFast.packedGroup 6 0xbc327864d1c76161c07581b307ae0894062400580ea01bc71a8c76800300245c28dd701da36f41bc851300b600bc03f8075000a2edc0468d4d018e19f434185871cae3b0435683670002104c0a78131026631da046c009170a01fc1bc8d6d005e022c0fe8d8b011a390c000408d89da01fc046400580ea1c7c02940018122001400040ed80ea014c03980ec818f375c0048b85005e01fc075822909da06cc029807501ba15b457a8af700b203143468ec10749031628a805907ae3cfc13b8315048d022e02980750116031c1c68dd08117083c0048b85018a34d4017807f011619f4729822700a606dc03a408b9b7a014c03a808b1a9a147c0048b8500b201fc0d3424785ee1a7c12741a78b0e069a107c0c51a6a13b46eb84f51211071e24c8616836f35b412b826e818f01cc2e240c580a600245c280c5018e0dcc2e28dbd06f2375c29084fd0a7d031e0628053018e36f4076c5290b8a10dc71440c7818e03b469340c780122e140db8c3d005a014c03a808b1a9a147c0628d8b02c21c241218f1b00a601d40458d4d0a3e00245c28059036e30f4016807f1b160584048864d1cae0d9c20985870d5a0a5c3278e1f018e03b46eb80c50292071c6d281d91211071e27e8051038d07661fd8d08838f0e6c57641b781da375c02980c500122e1403a808b1a9a016403f804d041e362c06380ff036e19347318247012106de07f805300ea022c6a6851f00122e1402c807f0b0e395c3568367052e104c0a640ed80122e1403f81c701da096461e804d03b20a3c6ed81c109d206da12cc0ed038e014c03a808b1a9a147c0048b8500b201fc01680910c9e19342c381cb048609641488ddb09d21bfa12cc009170a00b470f82cd018a01d428d81c081db071c02980750116353428f80c500122e1402c807f1b16031c12c8c3d005a0244384864d0486161c72b86ad06ce0a5c2098df501da01d212cc0c500fe01d40048b8503b203fc6ed84e90dfe091e018802b1b4a2edc0578e44838f00245c281c7048b390c6c541c780122e140e3828f1d2a30f20e3c14f1c6a31dc0e3820b9cf630f20e3c0c500122e1402980750116353402c807f009a03fc0e084e506b103160048b8500ea01bc63b8e2d018a37420dbc5091b4a00c437f40c580a601d40458d4d00e636f428f8009170a016403f80c51bae0de409d868d034f072c12180e8827701fc0048b851d820244018802b1b4a3afc5db40c780a601d40458d4d18ee00245c2805900fe362c54086f702b61a347608091006236941cc8dd0818b014c03a808b1a9a01cc6de806f18ee002c03f84fd038209e473285f71b161bdc14d8e4e80ff01d402981df011601fc6a6408b80e2096203fc009170a079c0f58e7680eb00245c280751a9a01fc04581e3018e013469a40938a2a14da045c0c500122e145f4805501263694018836d011e3b0438d813b011634b46eb408b8bee022a09dc08b00ea353428a8d26811703140048b8517d201540498da500620db4047864d0b0e01d46a6813b052e0ac479f86ad011504ee0d38d8b018a00245c28be900aa024c6d2803106da023c32686650b0e01d46a68c770dee0a6c37e83f51b7a14346eb813b1b1601d46a68c77053600245c2815b126d069e0db8d8b018a00245c28be900aa024c6d2803106da023c32686650b0e01d46a681a718ee1bdc14d86fd07ea36f42868dd70277053c09d839308263ad20dbc07f01fe03140048b8517d201540498da500620db4047864d1cae01d46a68143028e01dc2098dbd0a3e0d9a0d3c16d00fd03165f48009170a38dc0298009170a024c6d2837b1bae14841bb8dbd06e63ad42098eff18ee01d46a68be900aa0314326866519ee055c09d829b1ca103160498da500122e141bb8dbd06f6375c77f8c7700622fa402a86d0812701fc03a8d4d00122e145f4805515ea2bdc02780c5176e031c777840b1bae069c69a802f036e0d6c047837301261a120dbc4ed005e145402a864f0c9a38ec2c380eb03660f5c79f8277048a091c0d7c6af0d2608ba0d3c07f081603145db8093016d031e03f80751a9a00245c281e303ce07ac69a8d8b041e375a062c0c51bae01fc02781a712ce376c27480751a9a14540048b8503d62fa407780ab00aa014c2058f0b06aa13242658509076634d406386891cea072a063c009170a00ac32c8e3b018e1aac0d981811b1609e40bc80a6834f01d46a68009170a03146eb851517d207ac1b98e710c9a161c02a8f3f1d821c6c0d781a71b1506be03a8d4d0a2a00245c281eb00fe013c14d8c770a6e03fc27284ed09d234d46ed8293081e070c183812a834f01d46a68009170a2fa40628dd70a2a07ac7388d6d1d821c6c1b540c59dde01fa045c5151b7a3bfc6eb407f80122e145f48e371ada30f40d380c5063600245c2807f1b16058403a8d4d03ce00b45f480550116194476086410e3606dc69a81af1b4a0b3c13c82851bb6141c0de820b1bae14541bd8d2c835f01440d784f0836f19443208009170a058414082ce835f09e416741a785f603166e886f9098212f461e8009170a01fc6c5816100ea35340f3802d034e2fa402a8af515ee35b40e380910e12193c3268243048a091c32c8e3b0b0e09cc1388f3f044e0a640d78d35046a06dc5db80ab01de03143198183020e1abc47e86b7064506be14081ae838f)))) (q (q (ReplayFast.packedGroup 6 0x5541fc413b862e04ea6ecc03d1d5914961008524800b0194002436b88de0daa0ecc03b03b1045e02781169baf081c733405180ee392a019c05100651c4e03c871289e30144278441d8c32107430b46fd88ce129a23ac4750df9374623a83210ce61bf26dec46f1b4b04340c3413b892a04ea6cbc71712cd362e23886da9a6b11d469a4d6d89221292385c48d0e1518f60d084a88c1f129431e860e9a9b11dc0c44d35817e0622698c5cb1ded1a1e0358686849f010c104824e9a5b00f427b8e249a4f0a1c0d94a138a02284a684c22701d533de14d81cc987b13dc61e4c83813e02840bd821a987b00f461e4c77803639ca61ece591c2a394a5f4cbe91162043445f4be9822a043c4544bb78cfa199409c490989d639621c2c38512112e1671386068d931b2478f4af79cfa22aa293c5270b05093e11b824e8cff19fc3474af5888a10d475a4aed88ee181a540c1930f19293e52787fa8e83133c26e85648a4b14943a04a4f83261e42352c10f0d4916562d78594946b24a46f14a1387320f0c204835293df150c73449098a0224224b9c4d30ac9259e288853692130f0c1ab48d585060a74429487b871a17123a6c413052e0e2e02b81531e010e261c583890439023e216808e8da3068c36846fd81860622067c4670186062406786fc8e8706ac12d472188d605e238fc19b034222a2384c4910bfa05fc23586368dfb119c1fa46a1844a038435046f388d6066436d46458c8a1bca350c3190af21a8237cc48f0def11ac0cc86db1c32129a37ac65f0e191b6e05e81888da7124452646d18332267a35ac7cb03321dc2357c3eb07a11a9e6cb8b7306ee36b2352c46f0b4218047308dfe8d3f13fc2b184db0b71141e28381c28d27173424d86168d1b047c782465988ce096437a4651839e0ac20a0c5d5028109760e7825c8c9b154c1eb46338932188430c452d88fa126430e84ba8a37379430744fd844a3a821d8c3b10e8505060a082ae849f140c0df40ed849e03b41f044c188e6181a0d7c225035d0db62c983f085131abc349822c849734746b7820b8a0606f20fcc5cf0c2d06de1b68a01098229541058a41036e092c15a82d905ce0ba451a89ef127609dc0d684fd05121a9c3a181f889fb042c28d424b85be28920fcc6c10a3506de1058a41098229541b68a0105fa0be44d08a250d821cf46f684fd14ae06dc4f781ad0c6607e20dbc4fd14ae082c520836d1402130452a82fd13421b0439e869d1bda14b451a81b7055a16ec30641b7838a073c50981b7044a092a296c4fd14ae082c520836d1402130452a82fd13421b0439e8ded062e0a4a27ec20b148213f4311833089fb130452a84fd13de0db4500820b14822354296864185f22892319c2f1052514b60d6850d0a370bf44d0450d8aa60ffe36080bd07fd13f61058a4104d2284c46a820b14820db450084c114aa154c17e89a10d8202f4272c7450d2e0e3a260c20b05fe2902125c575049512f62aa83f4871f0894117420b871e082a207c4730de90ffe74f823087eb0ea41db43d7862609162b9849704890e4e21d8a4e86db0db41c9820a87631bac1ff43a583a20aaa1cdc63b098d0e5e189860e87270db41c7c8d50346111c5294293892e0a4a1b6c2fb1481091e123875086d71684302423f848a162c22a823f0e450d9e6f6829286b7117c1e942cf8a023c2a166c31f0c090b2e325860682d705ac302429983c634ea149c5730c210a46392858c851f15d4122428b85d20cc212cc747048f1b7425042458e42184211fc6d9076d083e2938d30841724ec0ce88d483f3154c3608e9f045906de18c8a12834f14b475a418b8af218420bcc10b030d05ae706828a829b184437183e0827716fc3074133822a062a08dce091e4503b635286e4819f1b6c33b40c78d6a1d1a062c507037902a61d88462811b1d1436d83b6811701340dd407f839e096a03ac4fd037901be03b8e3280a70e5c3a6402b8d560a0c165400181520002004c06f1be5001628f81ca8003022c0048b85000234d400280590119001600280ed1b7900166eb8009170a144c1bc8053005200c4016802b1b4a30f45db800500ea05e403f40059bae144c0048b8506f2014c01480311b4a00b461e802b176e03141b380011a6a1c5438d8587000a046a03fc0011a6a14240048b851bae0de4289807508160a3c03f40c5800234d40048b851bae0de4289808b0da61c6c063807480ff033c05b4075800234d42848dd7011601fc03a80091a3e376c149840f038602dc11a80cf044201c406240cf8386033c053411b82763742062c0af0a120cf40d48027023608fc0e14053800234d40458053011b02346a640539bae00245c28379000234d4029864d018a161c045807f0dee362c063c2071ad9031603a8dd70a2600245c28379000234d4029864d1cae0d9c2098c7700fe161c0628d4d0d5a0a5c1eb824300de3c6c0a640c5800234d4045808d83ee35b2002c413000234d40458009170a02340628c77000a07e41224005800234d40048005011601fc6a682210d5a0a5c0b5820a818b022c03f8009170a056c0988d8b0d5a07e46a6408d80fe01d4038806f1a9a31dc09886ac80a701fc0048b85012235b4002cebd011500066eb807f00ea0374029856d00122e1457a8af7005e03b46de805b06f200040388d4d011a0014048408d89da) (q (ReplayFast.packedGroup 6 0xb941988269143608942a98477017a3b342d082f788822992128c12d1ce628b4096801d03be39cc1288aab13c606b47064251825a282400e8a831351044653981110616094417482f6826711c4099425185fe0446538825105ee044418382e88223094452483130222282208ec489023a37d2174ca49032e26a2128c2fb156a0ba45388a0905f228b417e825113ea06b428689a884a3154c198826914360c6412884510e462d3255ac2f70a870bf4096425184a2150c6c642f785ee29ca541c1ad15690bde56382fb15060bdc18d8e3495072a0c3344aa1821a3042541c2f71ce62eb417e8a8304ea2a840d6824b0aa60c2c56c46b384520a0c13d86b2975b0bdc739801d1ca209d45508ee5035a2eb2728ca0905ee0bfc00e81ad1ce63234706820b1bb6278a706cba51d4a32322e9c5d302890bde0ef82f714e537d6066818e85ef37a417b4ae18d6e2b466f68ee08b03043c6ff42f794920bf400e427f8d2a0bdc13f822c88a3154c6f78ad108a2181a2a1ce0f0a861602568c2250bf61a5417b827b1cc926564ca8ae10aaa2aaa4cac5511ca1007600e89f493170b147238178803b0074568899513162d441328a49147a19a415b8ca30bea262c6fa801c8e87007c00c874296a3073c2e7818495b70fac6b2498b93ea26a47398a2d132a007456d898b0d920c2417583230d7229c46f7865d1d422b34651823318f92b6e1848a490d9229c423b817312852b36566873e8a4f0eb429340e3803e00640714ad194e62654563cde914912a1e132825c93cb0fac67549cf9e2208620b5c5a108de043c0b5499585f600724c5c01d05f62922339cab91c0e0daa0b9c2c502e605e231fcea11c1916b60d481ab043516062648580803b282477585ad003a2d4430d863f139d16b600e8b510c363bac2d68a831bd22a1a2d6c01d1dd62d44339861b1492392c19186b90cba26542d64673803a262c339861b16a119ce05e82db0cd219cc539831306461ae432e8995888239ea339c673058a250a339ce730ce627924c5ceeb149100764fa801d1351061616d82ac803b00747758a491c9628f433482b7063a1ae432e8ee308820612334ce731459061605e82b7030a0c722d6c98b017a39cc5688ac715b6265418785ad0cd1262e7398a49145a02f476381858d7219740c286738216250a334c10b063a19cc0c2455d890e1572131c115171900767398a2d003a2d42024c56d04c5007605e8e7305b619a45d28cc7003a0a141408d01191a16c4024401d974a304402380d1003a11040954669817a39cc5d28cc70cd2304408a810b050a262c2d98d00809301240e14eeb85fe2d422aec55d0b621822773c5b30c11363e51682b7147927965cc8bff0cd3011c334463f9bd22792088c5530489041e08381110c7d1ace35987490c052eb65d68ea51a392ad62a98ab484a315d46c7424d84a20bc41264ea18cba37bc39f82851bed2b361438df6957311c408a8186956b02f4750850a85730ae455a82c315990ae615c82bd15713b0e7618cbc9dcb2a8405e89ce8b5b0afc4a145a9821a2bfa25fc5ad097e16a2771ce7b13513b8618982929c2b15ec70a4edf8016049276ec0150016035276cc02100260342338c48107aa118420841658ce205925a9c1e916a53b560988a6a9da713fc2b14ecf8aa637ec594ce9f0c051d0e0728742954b134c2b149d7966a2ca40f28b26936f035c5cb89d7136e02fc55249d7817a275a447c65d0db52236446888f004d197e32f80f89d9b08bc74f86009d9339841174ec786260c8a734c64b064534ee0f78d3a96a339a45384b4f863229ca4f1caab017a278a5a0cb4f168207bc5a84ea18cee1a5c1184b559d422cb464881eb19792d362ba858a87db0fb4675423f863215d411f4299969a345c14c8b54969b2d340f581f11a09053624b814c9b4b11c46d24ec383ca324212dc06700d6096a1d2c13f07492d365a181e516993afe26b84dd0afd3af6009802502492c8e2df813116453ace650829d198d2dbe1ba8b6e8a3b07bc28e403f807e027a756cead03da079c63c4ead965207845934ea19d4207a40f38b349d4332640f98b289a1b35145a981ed1a193a56034814883b701ac0ed4e8d84d60cc2745c0410529260e041808713053a160528b3e9c8b03a47228bd09cf728246c58a649cef16d409082949ce70c1453883031ce539d60e782ac9ce70c04734ca091bd626a21adc45906b5191e32380f69ccf019c0504e658aa608941164e6386ba33521fac4771cc6061a063c40f018e0fd2731ce071bed398634b86769caf19cc19143f588e615641fa46c98622286a2afc4c91e050d462af835083b31b240ec46ff805a05840f986fe9ca7205c27146718ce21af2728c5531549393e1ea839907a5191e32386bc9c9b338c00181e5192d392e1878a3c9c8f19cc1934c7798ee138c01080e69c8b038450d4e438aa233e271bc271196938d613a8cb49c5b0fa46754e2b9bde130270ac57d09c50fd606083f49c1b19241904df584ca32d26f9c649064513062a884c08a1711dc36d435186a2142a6f5c6c108ee381c36d4ddf85920c9a0e9c4e30ba2074c1564ddb8aa633e22e8c5c90ba2138a147c319051d0da62fe83688a3b13dc28e4095801a02520c5c3190315259e27489669a4f13d46934721832a1c82350c4970d411c7e0d1871e87f3) (ReplayFast.packedGroup 6 0x152436186cb0ce21d543be8deb0a9602d424780df0b362174180884481bf13cc0ec8631020e15c406f836507c51e76258879d0e0619746f78d4d076a2bb23cec4771bc512de25484b10ffe1c0c783888a89631ffc2588477089210fc45084a90f521df43818deb0cba21140bc830110b912c625887ff08ee19cc431848f094e1c0c32e8dbd08921e743ac8deb06021e5a258cf151dfe12c425b8e009e2b0cf466548a1886e110c224843f11421ebc44c83ef1e2912d625a84af1c013c566d2810d0cea1bac1fe488b887e222a788c3130641218e3c18e7310c53c267038aec9e0f19746f7873f07f637da781c4991c013c0625684b31c013bfe19e8cd294fb0fec1a64973899225ca4d7c10f021626c24a4ca7d135e04344a44efd80d63c5a771c55308d2181a277c4ef1dc5389601e8e24862f0c5c1b44ac787222b1a771c0371dc5386e70d84a2805b016c016816101213bee0cf84a29df3110c1d983e89d6f05ec052404d809a3ada096c12d1792237277bc6691cfe237277ac07910f53b8e1da8e588cab0dec32a4edb9db63b8a779c40b026d3bae54182e911b93ba609389431492064c4d44ee7884e01ba05bc13707ca02da0fdc06b008607ec050412b85f204aa772c5511c9924462aa855312213b8e27583751d353b7e4eb81f103d631e276ac1971a6915d62ba83689da7154c7264d0d821a065439f8e190e1506d601c84f50369232646489f4969734340f381e1169520a6414882b056e209a761c1e11a81019e033809e9cdf0e8c790451f8a3e39ba0edc29703b5324663e8c9103c62cb2752c22b166d395e255819b1cad39ee32e8e798e06378a73bc313092a146e28d8ec69a9f363469b81e11a9d37fe00b8ede854f11942468dff054e128a70bc4770942385c6fb4e698aa60b2e16583229ccb15cc6f18e538b161c943834e51925212a2727c5231d69151e2ad854687630dac2d083b09a4f1924193453b8072349a1acc02f0005019603283588a7314e429d4e4d88d22e12722c7bb032a1e4271ac2e31ced3836248848d14dd37d624888e09b1f01dc1b74d43802a002c0684d298ab22ec2690c4911a170c4c5e04d07895232fe4948326973b0ed45ce4c77820204925f2c1950eb92d565aa892e913b11a4232889c8cf319e44654be389f63c2a5edc46908ca2b525ebc31313052756235846708ca27525e4c49f025a22ac5d7c1951179183e248860e975b06a40d5821e969b2d344654219835208625a6c8bd08ea235a5a4c0bf132d2766234846b08ce27625a2cec318f92d06234846b08ca277210cc1ab04312b6e63e822b197d2b665e48b9d01de2cca563c06d0086028255ac0c1017a268a38fc71f158e2ad40f281f116812b1e38f81f303d22d0255acb4503d6341a38fc71f156a07840f68b40956b350c0f18b5e8e3f348468581e71691049e24f871f024e230c0ca88b4955713541f84a838da2234c0cd88bc93db078463d49e388d2119c52f49958c960c9a4c1ce690c0923264f681a311911a6640187e7081e207233cc40f11bd19a624f8e7f1156068446946478dba12a2286c08506fd141e323832684a3123420c424b9cae11d208ec4831dcd025e04b830304a1025e34c80970a0e0944185850d1cfe27d45168a09035a025c283827504a2347412581bb023a265209fc13f03a20ac2286c507012e38d227fca2d141206b44fa44518aa61a921e3c4f909fe17e21a8c4511479095e0718c768387019c694409784a2025c17e81c31cfe112456d41c3812e32d2088c5030385025e12881110a0e19e428682650cd239fc17580970c2a185c12a82570af6116422f8303061628f44f1811d06a214f410a83eb130603cc5be435185d617e42248ed306a20fac76883cc812f39fc175811104ca094418585e313c60c0c04b8a8301e228245248a711b1e154c6c38baf078e3632541c44907d62f92129c44907d5025e24482651dd2094c04b845f0c31278e4ca83e90ace374a04bc449023a0c0c17583eb13c6025c10f49e389e2070c28183cc812f025c7898e79031d26de2a9858a93070fac4c1466982221a4c283867904a20c2c51e89b71492392c19186b91bde19a4538836b05ed26de0a3845118a9260e5f18bdb053a2f5a34cc30704a119e608885cf1d56143412a81848a1b141c128830704e1141e17e825088a33b544a143518a0e17b410f4251803a094417442e58fb6065c43c425185f6094215cc5a1022a2c4200ec01d196908ce006800b01c90076128823304a20c2417282b9003a0ad434c8a48803b007408886790c2e117c22c82b904a20b742288351046a08dc7278e2c86a3044400e81df05ca09cc34982b90cf2185412a82dd130615f42bd850d0cde0d424c1c023003205141594351803a09442fb83508a1b17bc15c445183be02944c183eb16650d46228850d06a2394a34cce4b063a1ae432e8def0cd229c44d48acd191919e62f282b88a1b0fac726445187d2393215cc111003a077c17282731ce6114430a8255055a0ae2228c111003a0b9473985cf05730ae466342e584a2099c722425185ca0ba4172801d03be09d44db8e7304a215740de8c7b141206b451642e585fe094612882e504ea0ba465a42e584a2077c174801c84a30be45168a7114120b9412889f50aa606b44d480bd04621a6433c813305ed0b9650482511352))) (q (ReplayFast.packedGroup 6 0x2274247812a869b121470082ff069a08f440b848b0fce3b4c40e434d866608f444688168683223c381433f8e5a1a640f08d3a867b2e6c640822b19b10cce2248013047a0faa0dfc88b0eb9008612c8ee280371f7c0ca87b28027004c17e83408027006c26b84cf0042004c29f40d996ea0ddc0db8ce4802703643a08021002608546b04013867a03643a08d99067e36bc00d8b7506ee004a010c4dd099e159406c801b067e0cf46d78d991b8a0dd4009c881107e004c01080d51d261dda06cc2ff0699006e26e84cf067e004c19e856508220e9c06c8003037e08246b08d5f0036358a06cc4dd099e159419980d90c520cce19e833f082213742678565069a0f3c6d78d991b8a17d42f48d8506ca373a06cc013067a00841858dd301b20ed41998bb2879f13742678565079d10462f884dd099e159417f83cf869a374a0a6c3190af203840a6436585061472199c22b108108f6315823d08f611f426e84cf088e0f3c1b282e706621584135834d066633e21b2c44309ae133c29f8364879f12cc23f847b0ed21f4a1b2c23d09660f3a11ec2ff04790cce3c881910ec508f6223844306660bf43bc823d0822120211ec2fd0ef2110c26e84d7099e14fc2fb833104d608f42b183650ad112060db84808ef312b4700477388de0fbc08783b08ed30cfc19e8443086610ec3e787d90fae0d1c1ae8d908d3334e40f28d508ad31d74010801301a61e1c3bc84dd099e1da42b480c31a51037e3ac80df0f1519ee0ca84b18d8e1c82012c6210975006e75f801b101e009433d412b89421c0c6f78698804b12c43e3401b9012200c3b98ebf05fe006c33d84dd099e158c24c8e0108f612cc1a68ce480370094009812b0422205c24c8e0109ba133c2b18ed90036008423d84b3069a2ec461d80e503062f84078875c869b0d3442685551125202675f82110876205a401c8031d7d1dce75f8773100712c433d47c7888e293c3dd47738ee61d7475f833f004a006c0098899102e126431081f90d26111c22187c70fb21e2c0a487cf013e0214098835d16351dce75f867b10c6137426788a10ac23afc010801301a60bec3b98f030966200c0cb87fa90070cf440488028ee71dcc4508787003a066c0c98817088e1d62450cebf114211f433d48a19d7e226478188169133084475f48638ec63afc4078199102e11ec781480f9d7e08440ec88169013332c5ce8ce48fff394c25443cf8036004c2238443013e10440db81d8819f1554067434189ba133c1a0833d1db20f3c1e884870ac51fc60cf8be48cf7084440b4651858a32fc31e434385b61942108c483111a1fc43fd83430422186c40e848f1da60c1c3f3421189061e44012801b19d608443ff8437074212a40a28b3f0e1a31540ad8d268687120c3c887bb003a19ec40e83431d7a2a8440447f189061e443118693101e123417e87bb08d6218c17c87f0911b1e440cf876284230cf41088cd2911700743c3467b8c36007440e4411867e0cf420886a706ea16ce1bc8b66890710e440784830892127c1f5833f0ff61d8c3ff835d0cf6066466a44838892127c1f58439067e222c4078e630ffd104619f833d1b22041c6d64343804a004c19e8343090616cc208488b83461d8a443c9290641218e0ca84a31c321c8242ec4891c011046182812308211ebe0d68d0e8f531684606479d87d233923c1c19313151d562f685ef16bd16de19e83430b6e120c208474999722cb41bc8cbc8d970c7c1b543b59b3e0ed45d94211867e3384108837519e11b1e70c84a88d7f3ab4648467b85fa1eea11ec4dd099e0d0419e83cd079e08f42b145ab8e0637bc1b544f385860c9a1cbc491072d12de0cc84a2896b06743fd44b188fe3c0a240c887003a1f3a1b2c01b0042039440e80130042034c0ec83650aa2200a1b2cbb901e22faa1a6c5510aa6210206fc199003900de5a38908803b076406f8373067e006c009833d042200746648ccd06f22cbc050833d003a0cfc66480df0422333401b84a90e06197439f8379165e0dcc6f78df7066605ec65b817118920fe464981ff19490cce00d8013013d00de431801d067a0cfc66480df042233341bc8b2f030209e43398899066600dc6004333804a004c0bb8122806f042c22087ae803b037c108837300360ccc1bb8375166a0d9465e801d01663534789865d0cf6301c3818749095237dc1428862803b037c199837504220dcc1bb8b3506ca32f42ff80250036004c0108b9f006e12047898731013e301c626814f01fa0d3438184a910c61e0c4468673003a22621a6cf071d421b1c6f78f071bee13cc1a6448189ba133c1d983b50ac233b21b2c01b002605ec04f433381be0dcc19f821119ae33841bd8b31067e006c00985df0bea17a466f8cb919ba02842c784eb03020cfc0ef8333190208246534333867e0094009803d05061aac340872b1e3e16ac6a38c0284230cfc10885f119c10846199837309ae133c1bb85f1167e178c2f685f71a06340429f8cc703be08441028c8d19423acc01e86ad0d7e1aaa199c33d0be2334a083c37b16dd00760c081070bd20072083c341067a0d0c240841107aa04142a48f090e7d037e06f81d9020e2264339886283b33c0425a8cea820f10fc3ff40df88ee378c3ce84b709620ccc19e87010e061b8432e8def1e0e1cfc6a68df715da041405984ef0b2e) (q (ReplayFast.packedGroup 6 0x2ec22180110032027c07184d908660dbc2688f0b025206a407781e10f361d5c3c48115042e09b41bb8c0101ea2e3a136cc0301ea2e420f0c1a903c2043c10b80850eb61d941368c0302c6064c61182e70ee109b61bc8377180230c40b185f71841085e5838b0516020dd458585f70bda2c0c1418b1083c31dac3e1808503c103be223802308760c2c22180110032027c07184d908660dbc2688f0b025203bc04481d50ed61f0c0f0c1910b510756044810f058e2c1c5828b0306ea17dc58540ef888e008c21d830b0176110c0088019013e038c094879b0eae1e24043811515f20c243bb40e38876201205dc011003e0c24068409b81c6026c0d582ad08520aaa04dc0ef0176078404d8019004605140ea41e181de004439881d581c606ac15540ef81c602ec0d481ab0f2d038e16d80bb8fc2038c05d8011003e03bc06881d505fa09d20eac78b194503be0d581a917262e540f08b9881c702ec07182d904ea2e5a071c011003e03440c6830301c6209c0d485ef0bea3aa2071c2d904ea085a05dc4df09a206a41d187e503aa02ec3bc830b05fa09b42b183da817707543f4833d017607543f280bd0182038c07782d701c21df2077c0b30356006401182ad05562f142ea80ef028a2cb43db878710010cf60ea833d0fc90f2e0778b3e867b1fa4350881e83ab1d0c3f280bd01760e8c26f84d10352075419e80ef04ea1edc185856315b6084c3d9433d8fca0cf405e84df09a2158c18587b6867b00640d4801f01ca2efc1158bca83ab09a417e877881771f9415a83a303560a5c34682ad05561f040d487a1017602f4059801100321eec0ea809f07960cf4203822b164e122404284dc8913154c3d84407856a06ac0d48c8719362cdc35686891c761aac67a85ed175a33b41bc882c83ab06a40ea83db995a08ac63d41d586e602f406080b3035600640d4801f0f761e941ed830305fa12241a781d5067a1f1c1158c79177e31fc20387cf0aae1b0c1a447cf8f622194162887c8f8f06ac00c81a9003e321c5e58c9b199e101c3618dd887b700640d4801f0fba154c5e58ce51c460f9467981d50fb60cf41ed8e4c8913004401184891bf11e963e887a506060bf442c82c510e91f0634680bd09be13443dd85628f673a9459347a1817a03bc26f84d10f76158c008801903521ecc1158b270f42000a3ddc30506160bfc3e18777058a1f2a3d9c01100322cdc67287a18742027a3bec27117851a3605e87b701820ad41d180b3035606a4185877d0d1a20d444887870f2f087c2f181848d1b02cc3468303056a053c05d80c1003206a400f829700561e5c3c38b2701de03945df479790b21684444478783562ea40b482aa8efb02cc18184d109c20c2c34685b909be06a4644822b0ac633d21d1c3a30efa085c651477d8efa0ca43c3479185fa1dda3c3c1df04e9085e0d58c8f035231ec0d58e5503c6085c59543a383be004400c81a903563ab4050878703be004400c81a903563ab405081e103de32641d18c968f1706ac0d489ed191d1e1e63c81e9190a0e8c001477d83be06ac008801903522d1464880a1074632ea3bcc825017a1ef23bbc789017a1e523b6c91111de154447947698ed22c74631816117e11da63b48b0902b630923b4c15502a62d7237ac0f70dea129a3b1c5fb08de18da3aec49306ba0f8a012c49900491d6637a80f68e831234108472d9d2a003c39846258932189430b4699820a197439f41738626064c23b81728c1f0c4c3074613853e0a6c69f40af98be0a7462d4047812e1e02004c0af008e00222e8c85702161f320e9c4d305aa135426481d280670a5401986708b6f391c36d40738b9e071a009c0731c65002600980088a73004c70a452f802634c2271c01313dd074e00981d2885b004c2e8441d802610720f6c0130a71026600984e2804f004c01340918a2a016427681ed005e14bc79f842d01220aec04c8092885b13b4216452f8a2a13b40f6852e80ef05b421380771d1d07de0fb80348af308245634575881605b46fe456988d212445c243b188de0ec22b2c04506a91586134862c8a3b0adc19244dd8aa6221225ac04f0969135e2bb85731559133e01e8e1f1c7638942d081b2896b102c094449d808201a40b4809e890b01ac0ff8f18890706b411844818902311c596815317fd12065f78b0302a22c6223ec9af12910e6e4d78bfb181a0a0c5ff4319801e3ae20ecc997032a24c2009c1d9102e120c009421188ca129a0d2c1a509ee00f41cd41d9888e004e108881703b21d8c0098319096a1e8218cc19d0f2108464468319047a0844411423d862608f2208c31309220f3e2348bc0847b124411e84a8876b11ac1b3cd6d12523c421b2c46b17810d36162832086671264309431980261fea11ec3670e0106fe04180f681bf12440c5401d863215d200dcc9f19f609245e7401385f6006c00987ba803708f440b833300260074722801b08d6037c381865d0e4206fc3b681871b4a04142db877c837f08f440b83330026007423580df0e061974722801b0db61c8441c846b1b4a21142db8105030d037e11e88170666004c72284a8803b1e5c3c586f90eb1006e0098333047a205c00d80df003a1f04095c48f1da5037e0df87df0df2213200dc7f101be006a009c2ff0256004c11e885d07d6205c1088437093904ae11e8817069a) (ReplayFast.packedGroup 6 0x17646a08d1d1aae35d46ac829d09ee00f433040af80ca0bac2d685e302e6035403282eb0b5a08640d580e302d20ac4057876f10de068c1fa40e380ca0bac2d6821903be07840a7817104c50196032817303aa03540a18cb503aa048c07141e18bea0ae2071c17300ca03540a180e31961048e2f385eb0b59038e032817301aa050c011801102462ff407183f3035231ec0ef82870a761a0439584bf0bfe0c320a1c1430f12066c3d641d585c216b42f884df09a20c142b18173035600640118d571ade075415585d3055907560ea81e1057e1222032c30303be06ac0088019004606a414d827705ae09b465a8c8f196231ec2f085f309ea32cc10e8cab013e0dcc4b387170e2a133c2c38ca51d960e246228065194d0bbe2348a3484db09b413b83f305360b5c0ef81ab002200640d48cb5196231ec2f085f309ea32cc10e8cab0b1e027c2d283730e52365a13bc17301aa1e340d0881284db05cc06a82d7056a0b6c2fa827682d709b4177816a84ef32d4185845103422184452889710de09dc0b544518eae068c3d642b98be216b20c2c1ab03090a6e2f785ed0b590a2e234860485030c3c3f940ef8dba378a071c0e301de1e9a071c0e30baa216a131cd57035606a46308d411a3a307c030829b050200e478e802b1aea17646b941d5907a1e5415f883a815f075413180af18b9098e15086131a7107566aa861318bd06b60d581a91a3a3b0c6ab417385fe05cc17c82fd0656098c0d581a905ce02ec0ea85f7035a3952131c17306560a2a0b9c2f905fa05cc425883706621efc0d4862b0c462124427826303321d9a131c49108ee101c72d417382e6154c40c41e18aa621c20eac0230022048c3de88270f2620cc0858bfd0f7a06543c941ad835a098c3e141ad83aa008c0088123035206b42e881950b521ef20eac5dd0f7d05ce17c82fd02e6075419581e1057211443df80bb0516177642481950f2911460088023035202ec145812308a206b641987ad0fb606b40858c1288a317440ca84510f7917463c98451835a0bb60d48d1c85730cac17e82f90f8602ec145826390c206543cd41e185ce07560d581a917aa16b419f87e082e7137c2688563195903be077879a8287050c0d081950f95050e3ed819310f103be08a87888177111c06a84d109c202ec21d85b902860044011812901de1e6c3d887a70b4211bc0b9879305ce0864134826b0eae1e643ca822509121e4476641738f6216840d581a905fa1e2415c8115182e078c60d414380220064221809e81df004422380190886027c22380ef0876004401181290866050c2fb845f17de12040ac814982be2bf20a1c0d502860b9c5d641438032136422380d501de134421d8011004604a42218f0b08660dbc0d581a9028605240db87e101121c7c2f2862502e6075442988691646217a0b9c86d113e2c8c44a41438176035421d8433035606a416c871f05f620d441788271062114441240ef81de035422380bb09a2004400c802309c20bf4091843b088616e404f81731e1607840a180850ba21e120a1c011003e034401181230f361d5c3c4877704c61e9a077c2fb01ab111c05d82ed01aa10ec3cf887d10aa1344008802309c216e409480ef10ed03560088023088e10ec09484d109c202ec2dc85dd05da03543ab877b021e050a2eec0d50ed5175608587d48ba31dac3ad877b02161ea222fc01900460512176c0d501760bb422f881908760c1c21985d1106e210c3b988468ba3154c3b5877b0d4a1dfa22fc2ed0f6e064c3fb43cd90fa064c3ee42ed888e1e320f0c1a9165e2bfc7538b3b07f6216a0b9c011004604a426884e10b721e8c4428857110603be08787a881ab034c2238e91088e13640d580110032008c0d485f50866110c2ef85f1028a027c1b782b10aae2eb441688290e91034e21d80d301de11fc00f845f088e02ec26f84d10022008c6fc83070ac6035425683cd08863c2a077c47f0866111c008802309c210ec25d8df907e20c1c058846281a7034c2238e7d0ba2008c2238011024602ec26c84d10032138421d8433088616e4077836f1032027c785817301c6078460685a110ad05ce43b817310b5034e2238e7d0022006400f849905da12ec221847b013e034c0728ad881df111c07787a685db111c2e88e7d00e6126421d84d109c202ec2dc82ed002200641cd83e5013e185c2f285e317590e6e22183e685db008c008812303521e4c41382ed0735174626c84d103be1744221853e8ba3111c008801903be02740d581a91cfa155a1edc3db0fed16a626f84d10ac606a43e1833d0f7e06b469b45579dbe275c64c81e31909137626c84d1035606a46468ca103ca078c6788cb51cde2cfa10bcc8d198e0a0410b4429832e37a2203c65d1bde3a845668c7c87eb06ac0d4809b196a328c6478c7b0bce177465888d519650f6e0cb87b6874720642a987e4867b1f742a987be85af06ac00880190352273c2d6417391361f540b9889e828720642d08143103e0c4c13641438356306c0a780190046188403981430fe62fdc09882a110161734620426d86d6192c1a6421785060fd2077c0bb0f361ec4339878881c7043408787c2817710ec268801108863c2c0118447025200640d4809f061602ec07187a30ba21dd43e6819118022e3457f8bfb017e02f40418c3c81c7111c011843b0616))))) (q (q (q (ReplayFast.packedGroup 6 0x17c00d40638b4a33bc0f2800d19a200f471d80eb1c3e155448440598b4a33bc026c00d19a213ac049402d801a33442d28cef03ca3b6c28f84130b4a33bc65981e5001a33440168213198a00f402686891c3e24241d983e719d101362d28cef0d5a34bc14b8c53007305c4396402d99660034668803d0b4a33bc0f2807b15d22bac67488e50072147c0268689000a090c137802d1a110136249803d09d6387c71d89091a5a03ac1d4846d07de0d2432f8456807300f40f286cf0daa38ec32980eb1a66001200dcc9f19f6006c74b402d8d0638f470e8dd8801b00340168eef19dd00b6202802c805f077c3938cb2805b00340278ebb19fe13a40168039009a016459e8063191600bc3558e3b0e2e01dc16780010b1233ec0488e9b19be01e42e2409186f2337c77a8ce880ef102c00640639de6003202cc04d001a1214659404d801a3aec67f803909d2327c2058137191601641f9809118a62cf40b4804c80b3003420581371916327c01c802d1d7633fc02c8b3d06f200bc66f86ab00ee19f462985871a5d016664f800d081600e40bb804d18a634bc3448e3b00b101360278f0b09a203fc034804d004d0166006840b026e322c02782cf00021a1401681b106de2e8a026c04f0d0a025406d4039998a00d62fa8d02805b00340ef802d198a00d464581f103ca2cf41018c9e806b1424026402d83be003402781f303de07a459e8c8b193e133c284813702420702006c5a519de32cc0068cc5005a077c0f981ef167a322c02285091c7d00b601c8cdf006a01646298063001a331465985a519de303c0168cff0dfe0fe459e8c9f008a1a1a016c0350072337c0068cc50b4a33bc6078ed108122cf409b8379005a19fc64540358072337c01a800d198a16946778c0f06e60e7459e81f3005a3b0438d8d1f19fe17a4681405980b2018e2d28cef09da13a464585a919fd01660068cc50b4a33bc607803919be1bfc59e80450e6100e60068cc5196616946778c0f070e00e464581f7026e327c2048cff07f201467738c5280730e1c0068cc5196616946778c0f007207bc0288b3d008a3b4467f873118a60fe40aa8c9f005614c40ff81da80a300d40068cc50b4a33bc0288c9f00c60242028c3871dad00d60068cc5196616946778c0f0a2614542878cdf193e33ec1c381f700a21c4c57782551916314c2098b3d06961a3c02b815301fa0a5c5db400d99661694677800d0a26174466f400d9966003401a8c8a801b32cc0068c9f03fa028c59e85a519de07c402c40a3808a0e740bd80a280b301642f78cfe80b332cc0068c9f03fa16946778c0f0a7619f433280590162174c59e40b186e607f41bc8cdf054a3c3c389874d18a50166607853b1c761c5c2d28d2519dd00362d28cef181e081c64581e5016208ac59e8059070a0034005804b174617bc67f853b0cfa1a0c2c38ec1039639c412180e7179d0e161038c8b01620e1467f850508123c2c202c39919d10e162d28cef03ca13b46078e410a750dbe1e28ce8845732cc1ce8eec8163081c6458cb300c62cf410985d280c70dcc2d28cef03ca071402c837919be33a4031800d0016012c43d8ba3016219f42c381cb0486039c00d40b1981e14ec0d88cff14260002031c3850002108c113822b1746018c1e284c903ae3b74058840502320dba211c3850002169467781e5181e00e4075867d0b0e072c121851b0a52160c75a84cb084613d2103ccb3006b081c01a45d386e63ada2e8c5150a1e327c67d807903fa1c9a0a5c1ef029516b676b8c9e8b53102409b45a58be2340a2abc3a119d114f6577851b8b1233ea27bc00b1c6513d61ab8f0b07820ee4200c40108c5133e02180a2897f26ac1b589a489371c8470c845e8913126c2e6861b0c2d0fce03083f288bf0654385403b807629f20c2c5cf030911460c98da48407080c77e41b5850e06d2039c62100e50e461c8866287eb08ac35943f383d233da174c6d105d10f863118692879b0c44226844f07c237cc3724389910e12920eac1d504c50c8612184df09b20c7e2c1857719f90c362488ee485db06ac1768d4103ca35a2175c2fb02e5011e023875e85af380c64f40478616011a14dc46b053609de187848f1781011e3db804705fe09dc168846b05ae0b9673d818885af02f418487e4808f09dc17f82d1008e21e46f4861b114d0b4617281a30d690ae615b8dd0853b204c0cc87b685371f1405e883a81530fc40544277860a02ea122c24510fd09b60088019013a050c3c942638fee08663af81a31025075601187f6828706ac0d485570be61afa092c4691cae0a1c4c1412385020ad4190844108621ae435e865d0dba1c8438587aa81ab1edc06a88190fda066c339880481ab008c3db88a510c2225c33981970f01008e2198022815f26543604023815e0c6c06a86210932185c00880230352111c21d81250bca176c14a40e385a239d2057c31b01aa048c22380e30286228c3d88495079a0afc43880af0b760c4c28d414381c60c6c06a8123056a111c3db81a9150211dc5eb8ec70b2e1ae434c829481c7048c15a84470356006401187b5057e038c439412390321edc18d80d5103e0c4c18087e5063e1b02071c145055502be0d582d508be0ac2032c1df09a2004400c81a900ca053c17585ad043214f405782791c6a3c2c0718f130529038e0d581a90bce) (q (ReplayFast.packedGroup 6 0x206c3b080eb08d203442fd833b0672050c386864906460bcc0b3c48f1c09034606881a31029053619b833907bd05060a087b8829719ac39985c28287068c25441418616206c17e80eb091a1d843fc84690bf60cec19c81a31c0a0bcc5e041258c52025a091c3131ca20d32090c33b06720e2417982f51c0903f6316809681e3067c3b040eb902a034607880eb01a2208438c80fd0c4903ae06880eb066a0cec078812302fe11c409086e707fa045417c87ee8247034417e87b881fb15b42dd80fc82430cec19c85fd092a1ac207ec33b066e0ce424983df0c8a1062078c433101903ae21d880681a31fe43b080d10886111c41084990c4207e421987f5028e03ac0ce878e81d71ff43c7880d010a0afc0988b17188a3bb462340e79d6a38cc264800b06ad036e27b835481ab1304568873c81a30c4c14986e301a1034e169814081a3125c19b83390ae60f7a05dc4730aa20b2a058c55115d9028e04182c702cd028607083110346123c1e68bc0813b36245c181e71a95026e25f899a81330074227814c80c7018c04ace191a69024e2398d6c81230dac1d8874708a61b74108407984ca01fa03bc49114d101963638dbc80c7119c6b640618c461852008c62106650026008800880bf00440e9405d802214e202cc0110a5d0136008842c808f004420e403d802207b2013c0110131007e0088026803301847784011808e01642f9804d0022006401e81df035206ac00f809d0531016600f81ab007a06a402c404d807a007c0d481ab009a016619f85f1008d0136171805f008e17cc02c8855008e17ac02e803d003e06ac0d48299009a05bc03182870bc20b746828c571a360a844354063807a007c0d581a91a3234f40f28d6680bf007c175405d808e00f400f81ab035205d42f9829880b3011c2f980bb035200f400f81ab04323952026c03d003e06ac0d48c131832079460e4047807a007c17685f7035900f600f803d060e1f8402380650fed011e00f830702e500f63f0803d003e078400f8cb4807b011c3f081d505ce075400f83310c560a743af40358aa611a472f402f9696351469181e316c9008e234825906d5007e00f80471031007e023802f003e00f4011862d060202ea011c04d007a007c017802304ca00d44158011003215ac0a140358046007c01a804d007a011c3db847704ca0c043f680d50f0611041364023806a013400f802f00b209cc0c280470f6e008c0d4828106461ae418087ed01aa101c091881280b300bc3fb40518842118a026c02f0ebe00d41ed40438e46162a01ec01f005e1d7c0238035007a008c1ed84df09b233ac26e882b04ca0c7c428403d812e0b443fb8ceb09ba06a464681ab19421edc1908239060208ec5d287ed19f206c410b81250cfa0ad41878587064e072435d85150a320a4201ac307003f00bc3af801f006a00f418180d2807b00d4017804709a2137c2b1875f012e010c0d1809b19f2154c01e4043907a154c1318cf8806b007c017827504e2011c26884df0ac600d42b087f7030a1d7c01e855300860c3c43781a3091e3932021c5530606098c2fd81a9190e2b9c19182cb0d7211a46f788610c0609fc1438229181206345d0403d909220ec23481a304ed00d600f83030175007e0178271008e09d43af8011003e034401a803d004620f43e58553017a1b043a286971bf60bc43108244807b15841688185007a20f46f587ca807b1edc23b8deb109209dc41d4035807a008c01a403d89a2137c2b1883d0f96154c05e8bb8806b134426f8563012e0b4404d8cf9174a154c19e829b107900be02384d109be0bec2b18011003e0bf4068832d06521d7c0d581a9005e09a41d18d4f0ef22ee2017c4d109be158c008801f01a21364270825707462fac5dc80f119f100b65e883cb1749006e29a80870705003607e805d0c5d00160068cd10b4a33bc002837306ea0dec66f8ce9167a006c6598ed70af20b5a00dc5a519de0034668800506f62cf4674837519be006c64585791965006e01a8cc5000a0dcc0068cd10b4a33bc1ba8cdf00360dec59e806d1dae327c7898c0f0d1e19f42c3866700a10016674800d19a200b42d28cef09d600f466f85131c2200bc59e800d19a200c42d28cef000a3be4484403d871a0012016c02d000200f40178b3c807b077c2d28cef03e607c46598cc5007a322a017c557000900b665980050b4a33bc0168c9f03d6155c59e402d8b4a33bc0168c8b03e214f459e402d83be1694677802d0e4e146a016c5a519de002c0358b3d03e6375c6624005800a2cf401681df0b4a33bc65981f3198a07ac64f81f1191600f4000858919f600bc0058dd6807b140c11b828d037900b60168ce90b4a33bc0068cd1000a2cf401887171c3e3874484402d801a33442d28cef09d63a6c29b8cdf0037169467785150b59001665985a519de001464f801b19be07ec64581ff0a2601ac78c8c0f005a052c662402d800a327c0ff8eb6803716b4002c5a519de001465981e91dda3312002c01b19160014000824f1965001600d8c8b008600346688cb319d208242bc8e6719be23940508bcf000a387c2778ba3046a350c18181ba800b1a2407080048037169467781e500361c5c026401b805a337c0068cd1007a169467781e51c3e38ec48480eb0766089c02c87150b0e018c000897319d207141c886a9179e) (ReplayFast.packedGroup 6 0x7b423381eb03560a3411780c1011a15541f08e65155d0236233808c845f06ac0f681eb07c208ba146c1ab007607b40f58a8907c20c3454541ab83da07ac0d5828d07c20a4427e8a7485230f8401d8a0c851b06ac01d83e1122e23d46fa8ed2845f08bc47c428181822d22139c273128d09fe2608a7484ef15442aa8a0a83db07ac314843703d909ce4d6867b146109b650684751359098e24786fc84b315cc50f4211832a0842032c19500c9018e0cc806282d70b140b540f98bfe03e20e5c1a1039505ce01d817284af17242ca42518bf60fd2127c1970b6d092e0cd83b4848b053c23e423b88d612da11bc3110626287a11aca4b094e38ac38141eb807607aa117c8f7061a23ea046cee5081e156422a808c8457043455b41eb893e0fa41388669195107160e285f8835b026453a409d813a06b45b281eb1a8908a60ad8afe8433133426a853e80770bec01d412d825a33c2108c2111c3236f201bc031006d085e0708a10842716246784207893e2792101c49f1c5900ee180843708620c2401d41fd88d611944e641b588d611944d2412d86ea338201dc49f060e04b4113841307d633ac316860b0b9a00140fe83b3087217c42f480a719c6339c60284e90a22163c2e0872f1c3e38ec01d81b5199604dc00141fd893e0c1c09683eb19d618b42e680050c16089c20984390be217a42fa80a719c6339c65d8c050a22163c14285c10e5e38ec39481b51e3e000c1518cca83f72b5c55e8ab913a507de5648ae31572279a0f3c1e7122507be6e685891ba507b624f83ec83d3230c55c88fc83cf231c4838673122d07965f488c5116e042c48041e38aa2181a0f0c6bd0dba1bf20e5c313069906b60d6809c820f1a9c08385b31b2102460878090838b13242dc4049838a01220e0c2bf071106c6232846714b104b624f8307087204b20b8c00d05fe03c20a0c017001604a2078c0f10282236c523819d088e250208ec55b009903c652381b10396291c46d81c10282003430e830909320c142ae807302e2269c0f1831d03c204742ad80f083c728ac15b8a3a83c31ae432e8a071b16298a0e0ca470362296c0a0800d11b6291c0e5830900e60c140e081e1088e249c4b589770572256a0f0c07303c20c7435c865d1daa269a0e0c2f1061e271c54d8ed51cc207020f0c2bf058a2aca0edc1910e29075602c8614828329ac0e588db02e605044d341d38b8e01720e5c30b0019072623380c10aaa072c37e8455076e1b7c324869b0391072e381870d0d2a19240e4c1c105e20c8a0e0c0c10aaa08ba081c59302060fc20d5c467003905ce184800c82831be45034093833234d470c8092801b00345364135899a1b32006c00d088e050418d8134828329ac0b98a4711b6068c0a08173148e236c0d18469134e378c381870d0cba37bc324873f05160c9c1428301145505ce52388db03460c1c0b94135826a291c0d58a6a837b1b0474f8dfa83570bf446d8199134d04d609a8a468283281c6f589a6826b29ac17d81411c1a04d20c2c185035506b60f98b52801b0034536414d814a1c7a006c941001a03e446d814d035a06f20d8c1a9036106b6503819d035a1aec39284990c4218642b689b6835b0c8c0398170801b053407c800d035a06f646d81a9033a06c619186b71bda3b8453741ad91b60674310844300e6051c62a8cb5192a09940428e8483530c4c53740cd8de206a2006c00d01f20c6c13888db033a0534066858509ae32ba066c8db063609c40ce80cc801b03e40a68a1911b6067464e86b90cba0034228843b14c5003618389a6800f001c00641a5800e06920d5c007098d06a600386e88323001c3184185800e18ea07cc941030a03e4523418d881a051207cc9a701f205320a5c08501ed03e646d81910886052c6a686770cb603e20a5c8db017a052a07cca51010a03e20c2c2fd148d05d60eb86850e69050e77187470dba050a050c577014105be381870d1d42349a0b3c1911bd5020e0418b56829b29ac0a688db1cfe059c536816f1cfe291c4a08173091e11a45e084a7061e1c3451d83070c92173c4d383270f060b2451580e313e505ce247813482e30c3c51d416f91b6053473f8a6d1c1a11a45238d0b14dd059e5368a4714320bbc64e414d94d6236c0a6819f1281053646d8a6d029a0bf44d341418c4605020a6cdeb02970bec503414188d204d4503848b0aa618642b68e5e826b3b4c503412184961554075c0c308ea0bc476440d18626379c0c540cd8c4232d2030c3111781001e068814101d611ac0bf833b0672001c40680cd103617ec0b3400781a201843fc814d028203ac23584c5000e0cec2618337091a1c2c09087010e061bbc32e841b04a212ac14f814b026903362188141100e033418287ee82d3123c108406182d20c6c0a083e100c220320b4c821029b03ac068846b02820cec19c87091cf1050606880eb03321d82030c7f902820344075846b02d2128c2dd870100c21b840a6416981a203ac235833b066e386c1284141891e03aa078c0590c2d033607580d11572045433a86eb02dd032e74483d2803f032c066801e81a3050406880eb02d2203407884390f1d03c6406849101e211a425287070dae0cd419b87610a1a10dc3fe416f866a0cec23283fc82d31ee4185881a829b15b40a640d18f720504185882101a220341f087f881a3))) (q (ReplayFast.packedGroup 6 0x4cc455433f85f20cfa1a4cee314090d0677189fc867f0c0401b809d060a0c0c18a81270e061c346f78649193a27fc19ecee3149500de17c8036867706644d6433991be06644d543378aa6281219ac03514190cce4d688e11bd62832148c8df14160a444d54195928a06544d54321825625120f6c12b1bc607b4533431f9dc627da18ec0b1130d0c56234846b135506b60d688de806f03c417682f3006d0c364cb8ee3135500de1d9803685eb11a42328a66806f127c01d8271006e32a2179c30315050bb621c808c85b704ac525423b88d2008204eca0f05f20c141808a11119a28740a189f880ab06544cc403781d20fac5e1837307420e341cf83991656329c6558ca500aa144c01b4075847606540cf88be805f00bc03a809c85a71c0c3a040ef8aee1ffa076c315044a123c0708e9901da1a8c22780ee859703843ac8de285473b8c45740339bde19746a6873f0c0e02cc082854900650a6e09d897085231b1c379406188ca0182147c47512b50a260cd846b05110a36234846b137d0a26247806084ff105c670427b88d62f1a0e0c48d061e11a40e0413d8b9e0b7409e82ae84a311dc734422d844a154c2fd822d04f609440d7422d8bf60a2413e8b290459095e2648eb481ff03fc73541f983f2058c0ac8b2083f32d840ab8c6483ab15141ea405d8c3615740ea81f900ba151c01341f98c3616bc33741d589a615f40ea40bf8c3607e42e78eab05ba117422c857d0af6095c01385b1078e182205dc943017e02ea099c0e1126502fe49e843b05fe0bf449f894505f21544455891908da24d405f85a10c02381c09940df8ab2139420740bb8176092406f4273832e247a124c30715ed037e12480df1279092605d894506162bda123c9790b7e2642026c1cf05b60134156423384660af471c423392960b0c4b140678466019a05dc0bb05fe02ec1238248847f0a3c226823e849324e4124893c84db0adc490424984920484498424986162462123c30901750356491897b022a259205dc9430176251417d856701aa18ac6ed895681ab02ec17d8567128a18ac72140c38186030405f891c818722a406188ae817725144a180d5127224f403980bb126d03564a389451272035449e41ab826228da058c0b1060606aa058c0b1048e02c40d582fd144e194452141ab816206ac12483050162268c058808d08d609b20c2c36106c60612136ca5b024e1c0c32e82ca8493276405882491346049c52f87030cba37bc16586c10602280a124c0b1011a296a0f1c24918a106860988a32819f16842c040b1819e0684058860b08ce127c1f48ceb0c7a17d42f885e90bbe1c0c65d8ce319ce00146f782c5057e13a42c785110b861cbc39481e30b4d049e24684a4819f127c067819f0162049c11ac3e90c3633aa093c0cf024e08dc246819f08ce08d211bc08d02e1049e0cf80b1093e188c71640cf846e09cc093830b011a08dc067827304da291a139c2fd175d09b6246828c846f033c11b830b053508de0678467011a236c24681e1894a1c0c32e8b4c819f0bec46940b1819e0c0c05841a9846e0d32058c08d016209fc0d0846703521234252870d0c9206841488a3083532b140d4848f034207841a640cf811a02c413f82730342119c067848d094a1c0c32e826c85230b1419340cf834227840678aa884e70c04139427f854602c605882d31499076e0ed853682f323b423a88c281630b4c148808d016205c4233848d094a1c0c6f7830b04fd02c617c808d0162067c0bc89e1091a3b940f5c2ff13cd05e60588179033e119c36381ea82f302c42338173091a3bec180819f08ce05e44d640b1811a231c46d845f0e0637bc05882ff122d0a9e08782a685d704c446842d3811a0b4c0b842d781ba1bd20bcc7030cba05e451842d3891a119c25087010e0637b437082d18bfa0ea42b9860d05260f7c20a82f30c6d0236046893d05d60b44169808d05ad0bae168808d034237a453042d789120684181843114be29640b58a2685a702344d1808d0076235c37c8a0285a30b440468a4285a30b44046824685a30b441f0808d14c10b4601d808d0922280c76982ff14bd0b2e4d18179144d0ae61a084a881770c3c05d42a388ce0684690429b8ace127c3b6879c811b023414d8939007622ac33481c912610a6e1f0808d128e124401d88ab12621bdc48c829b0616251214dc08d0076037e49880c71155023604680df07c219a206fc08d0076127c24483e90ace09dc672408d8076119c046819f11c22f244658555061637c446f408d8076037c50688e1018202340e48a7505fe293206fc03b08ce037c24884a70e061b6415c82cb05461244253870d0c9227fc14d860f1bbe16ec4f48de101c627f2165c4670076399417f82768573119c24884a70e0637bc32e8b4d061619e2152c1cf043d0a8e06084bc85370a6c4ff429f917a030c465429d891e128214dc1cb13f50a36525865913fd07ae0bc84751531037e0f583e101bd00d62bb8034835724f40ca89a281bf06ac14680df14290a360d58a60848f235c0cf893c81bf07ac24880df0ea21b7417f89e3094106ae12381ab119a067c4994247851a06ac1238291833e2382146c947048f037c2338491048d08ee48f8199116108be70c823a83db38646d241ab83da06ac0f583e114c107b60d58a1503d6007417f89e28357) (q (ReplayFast.packedGroup 6 0x1d7407780ed037e03dc126858d0a9e01f40e6405585f608bc17e802303b2065401a8054845f008c1904033806622c20ccc199045e2ae2165c48d0922264a15cc08505950a766a1803e85231b6c55c8aa6851f10fc357423b81c2285a0e2ceb5034e13540e2405580aa24ca115c0d5045608de085810f1399085e0b489348337066c381870d039e19743248ab9070a2b3a0e7c7030c7e1c320e4c19f09510136266804c819f11bc06741b1833a377a0c8c1a31a0d05e60a7803282d309e41b040b1829e02c208fc39909e9044e46686f71331017e18a89ab1cf6061a011c44100be281401182fd00be001c4fd84650046265c1478ab90cba1c0c3a084a7140e12441f08a0c80bf008c17e81130046017c4d286f7091a01dc1f08a628227017c46c40ad83320ae202fc05f05fa008a02fc02300be044c08f83e102d205e405684910666279a0bcc673052105a619c81910475047e089805f001a047c0308290823f0034246823b0671017e0898439000e017a089c2ff0045017e515833b145d008e011805f13fd037e2468a4680bf10e40118a47091a008c02f82e50cb2292a02fc02300be290a011c02305ca282c02f8a0308ce13040bc8746817f068c0e440238872110402f80df000e008c05f80f1091a0b9477281c911bd02fe5138a5b14b2085c3a0870d0c92327428e80bf1429008e247805f0046044c1858a6d0cb2296a011c1a30226001c24688cf11b20c2c01140df8882037c02f8e0d023e06c411b411f8346072453040df9c1a03c414e80df00be235c0b488e081bf044c08f805f000e127c182830b1e0a0c8c46788df0cf202cc2ac873d0e8a037c6f68697119a04ec1cb88d10b760b7415681cf0906232214ece0d000e233c46c82e50047008c46f4217944e29640308a5e82d31bf4189897c80bf017c0b489fe819b03342e1416980be0a7416d81690746017c02e861b04e203a410b8bd88747017c4ff805f053a044c3698ed30616292a0b4c8d300bf110402f829d022605a43818def000e27ec502836b0616282a0b4c16914090c7e232828080c316ac3a0405f853a018402f848f1da60c7c19ac44114cd0c7e2208de9014229a402e8a1680bf001c14e82e5063a1194690848f094e2f04381870d00be0c440118def0c920b7450e8a7509e6173c73a831e863b04ac5174061891e37a476988e111be110402e88d900c2233214ec29d063a27fa14ec33505ca0a74525433583460b9446f829d9dc61d1c36e846905390b96185811284b315dc12c4289866a287a131cee314e908d656e8ad70ce62af20f0cad502562a7a0dac05d046905e636e829c824327241b589c482272a0c0898121091e267c23584a70e0619740bc86db1a6a2a72090c11315060484541846b036a123c0f041b583da0b92089c11304c6267c089c1b515060e8c2358007051227ec6f187030cba2ae408942898df204ac14488df00ba23321d1ca83117a265c24780a1015a01744cc41b5836a267c131c9ff0df2234a0dac441150606d4235800707460e7a0daca83000e06d41d4839e82430484235846713450486003812104c60e92186c2c30f5d02fe05f8a36824327ec51381211335098e4d1830d04c50ea66f18de9061a26b21d1c4a907461c0a186c7030e1a37bc324830d0a3a32744ce80bf13310e9669089ac8747197455c8d2114d10e7e6f48a308723267c55c8a44823b121c2ef85db0aba04743044389937623fc3798a90812b025425343878ce213c42034385833614721a0c9d30276270a19fc13b1bca147219ec44113490cee246823a8647290c0d188d6800f0c0c003431d8346232a003c2f91506001a182ca4d03462382171c8e10dee26b2147c9970332232a0c8c491067637d2003c007060a0c0c18a40d1933e03444d6411388822812003c30505f209e4003809d022600dc24684a50e061c346f78649193a0cf20bfc43f1401044e13c8007013a0be44ff8311006e12345e040c9815a265a003c0330882001a056ced31355001e181800680bf1c0c3868def0c920c8c1878341147d001e1828b4100be0a3c5028a0b091e265c0bf87e300663b946f187010e06393437086ef0cba37bc2a6854b030e0624302811302120fdc2cc84390ec6281c05681850192106c32b8007032215c41f1428f8256017c46f40d389220c4c13d405f80be0dbc4d5405f85f21be45a089ff00be034c5068281892208de1898bc681a700cc5a0831d13fa0c3c5e684390019017e4ff89e900be27f415e8d0680bf27fc5058411141a00cc17183a500be034c714800d04ea329c1ae8449140107b61408ab514050706567813b15c505e60bc890a80670c0401940e3828e3152019c305006608dc24680b1127a3b944a2403386060c141908279067e0be40f6848f060a0c541c28387051e281c4ff8997141a117c68681c10e0628144fe85b505aa173c0718032870f0c54248828f082227fa1c2c30504f20cfc53689ab1496123422f870d06ca1924189830f1bbe29d451f89f7063b173c07141ed83da10c418e836f8256265a18ec12b00ca28120f6c305062a26ac505843103d90a3e7138ee2811b023418e828f124d0c7e18f89e886430c844984207887e081a114c15504510d8e4a9813b12bd0a6e14d8980837306e47454361867e0c0c5e443578cd20d3617e8bc88697133426485d68267) (ReplayFast.packedGroup 6 0x348423281231249015602f8055093601f417f897a80ab01dc02f80a700f2015417f8413092217f403b849f03fa1f2449188c3139a129411b82a707de1c0c3828c1115ca168c2ce86370c72112c08e85f10756028c1b98005180e16f40ed408d80ee267a03cc07900ee00dc010809901ee05cc058808d0cba1c0c2528df50143251c50682c5049d026603c831b00ee008404c805f00c6028449640638042126c03140b1804226b203cc07902e60bfc04ac0770042274c48786f9154502360b980f700ee00dc0108721052222ea03cc077006e17fc010848d094a1c0c32e81fb017e017c496806380fa263a02fc3090045015603b801d05da275402f800d091a129438087031bda19746f780790276018c011805506260d9c1b482c30ada0234543819b02410236046807d039e2a12046c077136201844da405580be01dc4ea82ed001a123425287030cba01e4031802305f60152031c2ed001a02c403b80df00c2249445b806313090156176800d00f201dc02a80d100fa01844e8407980ee00840fb80610129017e03b89d500be1244252870d0c923b1c02f807713aa124425287030cba01e4058807701ee05cc046407980be0bfc03b89d509221294381865d0e021b846f6805501a201f416889ca80bf01dc058807901ee026403b89d5016201e407b848d094a1c0c32e802100be298203bc0ed02f201dc094812709223b4c18389fa825304a403b80ed02f200841cf412980ee03b40bc8a2f01da05e403b82ff1445049e0108a3080ef03b4093807715c2072a093c0ed00ee0b14010819111c103e61638c7c80ef0bf403b849102d101de09480ed0122053c09380f902e610c40108aa700ee3b4a093c4690bfe008409383070e0637bc1318021141904a6010830b14e903b618580ec8227008447040f782e6008a06fc92b15722632068cad300c6273205fc021093607aa050c0210936027606f89d2812b00842ff82ed001a12342348adf03ce02544ef40998042244c463807d81ee2ae203cc07900420bb4496898911760b2c04a4079804211ac23389da80770084470894714621c8432e8703039100de010846b08ca277a00ec03702e600ec2488079003a27e47698a1c803b008400e8469035901e601d8491006e05cc1858079022627e203cc4910042007423582ff01a100ee01b81730042283401d830b051229d201dc021091e0b8a01bc03b004201f401b8099013a24cc24d899909521c3432481a900f101f6010807d000e28c203ec021006e251c24d89ad09521c3432481a900f900de220803b017e05cc01180370922026404e8a1713f224cc089830b0122287201bc0bf02e6008c01b803b004229a45188a0d128e119404880ad014102fe003803b017e04a417a801d013a28740308a16825300ec05f8099142e119414082ff142102fe246802114d228c40308199014329d418589ac80fb0bf4526407985fa284202fcd35135900ee0108df5119a23840c586470ea1008602f803b00420bca01dc03b0042288c0d188ce80bf017c003c301000d017e01d80a100fa02fc01d80a102520a340b9848d00be01f4253870d0c921c0c32e899b119e28bc72684ab04f615342a58327061e0ad45108143126a377c0b0807913d5050e03e803b01420a3424684a70e0637bc517828b0cba266c25588cf1a9a02d405c87070dae1c0437785cf000a163c0a184411451050e08287eb091a0fbc08483fb030a106c097817d089201ec1bf8a248253028403e803b060e02fe46789fb028628ba050c05f00ba01f401d83090162008c4a888b1017e25a203ec03b0042288a02fc05f00760274050817900f9028601d805f013a085c0118173025202842468311079e237a03ec0a1119d017e01d802100be05e4511405f8076008403e8301144500ee02f814f0076008424f8ee900be12c402f8651004200ec4cf405f8076008424f8eeb00bd05be11d88d880bf017c2ff816f02e608ba0b7c05f02fe00ec246816f091a0454030803b067905be48c811588d205bc253405f807606544a289ab00be045419a407985ae01e20cac0210c36080c184805d1c6d05fe010817f02e6008c49c417f82fe01840108939088229120bfc02102fe292c24f81b482ff008452581298042186c094403b861600ec0108307004619a40bf822f058a0bbc193417f861600ec1838023128a237c06fc2c5032100ee010803b025619a201dc03b0862008406f816986160c1c5258ed313fd00ee010830b02d200ec5ed81e11bc61c0c6f7836b149505a6010830b01e20c1c0f08061149504ae183802282530c2471b40f78cba0b4a077c101025101d601189550dee248a02ac1e91219008617d8023000e0154010849f01de0c2c03a81b481df001c03e80ef033e233a077c007063a27ea064c8eb091e3b4c482407d8046001c49a405580aa0bec011834c80ab0154058807d05f60bf402a83e1001a123c24d80c880ab03bc185805481df0154076c307045d015624f80550c3e38b403ec05d0041015617d8035128a24644558deb126100d617d802280430bfc02a814f02d20084467819f145e04ac17d89fa80430bec02a83e1001a123403e84690ee600d40cf81270e0637bc010834913f2067c15c817e806b232c01a88cc80fb01541f0800d11be282c50e819f09521c1c392865b0e021b8434e80e10aee)))) (q (q (ReplayFast.packedGroup 6 0x3a8c4b2409d92fe25942d0897a8137313c59b8153181102360d58a5a8117116c62c40619d6a069c29480108043008401180d3003a02340458061003e02c2030c2f904ce018413380de8117022c0a785428117099c045809b017200ec03080f8811b034c046409b865e025601b801c81170ca4045832d006d022e133808b0136154c17f809481170be404e8267018a022c105832d1b1a30fc1428ddc81bf01e406f807d0aa600d206fc07d07fe00d2069c26900460bfc06982691439034e134826b13f209a417e80d30e3215b437d899881a7233422380d312c204cc32140d382ce2662068c4c91549032624080c902922c5a064c16117de2fb2063c2771406154c52f40c383f2330205dc1811dd6007405c86730075001e00380ba817f001c1a840b9800e39ca05ac007169d02c60038942815b001c53240a3800e2042050c007152d027600389028137001c4784099800e26f204bc0071365025600389148127001c52e409191c226b40cb8a4c80ff188403f81c6811b001c4fa407f83a618ca03ec007141101e600389a880ef001c1498a7280eb3b845344065878a075a030c00709fd017e0038a52803f0c0c2238007145a0bf400f4037800e025a00fc01f0036017c0038e4b147a0adc36582f6803f001c01b801b00be17fc032801d01fa0c1c09e82dd0b9e04fc00f8b511752022c030406580be007418380071412031c52e40639d6a148c0e24061800e282413a830d13e9017e003830b14e100de223803680ab001c5394037806e0c0c01dc007145900de22080370076111c003831b0bfe09e43648a651436168423782cd060e2824138822d0aa62bcc34f8af08077111c00382fd149100de1858447006b001c538403384b235c2011c007143500860038125003b001c46e401b9492001e00d8357000d006e003801b0636127c0958eea8037006c00e800703022f2200ec02305f6006c00381811505006e00d801d1792001a00ec2fd003619a4003401b806a001c24f812b05d2230a003c00700ca00dc02f802100c6024c248806100aa11a4019803b00ee00746f584a71c9a254454987030e0e152432e8def0cb61b5c39f8d4d1bee041405985970ce20d141a78389010a006c1c18a770b1209a40a5831701ba01fc546406585f60152031c055004217fc01d82fb0191018601a805580c200de01d8126804300ec51782ff006e00ec010849100aa1bdc032830900c501960698a8e80ab11ac01d8d2111f900862358021120e0154564406381a62aea01bc03b00ee26fc17f8077004200ec4e0823d137100ce02f803308d200dc248803b00ee1294381865d0e7e018c17d802303ca1bdc54a821112a100ce02f846b006e124401d84a50e0619740198065061211ac01b8491094a1c0c32e803b00ea1bdc6d28a9480eb369448040659b4a2b02019c06500be00dc01d896d0066034c17f896480cb00d4031c03700c3017c2358d210076288a02fc03b00ee266a01bc03b00ee008424f890710ce2b0c4e0803700be2b246f58065153225bc0b9848d0e160fbc72682fb1c2e1c0438187070a9a152c55e862d0b2e1664377865d0dae06440c4873f056a02e405a810907f6061420c85bb0bf214cc224837d157d017e010803b120e01dc01b89c100ab02b41848a988077015402f8061088200ec248807d08d6129438087031bda1974390806305f601e4010813b06c61bcc4594063892211ac25287030cba1c8438686490e0237b403b802100c60234750824b00ea0a6c0b9408d92fe25e415b824a80f310c4006406180be015403b807900c201f423582d90076124425287030cba37bc3908189030e02cc082808d05f615a46fb80c30a92165c04886f7070e255a048cdef0cba1c84151408d88d6124425287030cba1c8445c86f705f6257201dc061007601f603c807d05f601dc1b7407d80be01dc4d5407980be0154010849f0c5a081a031c8b50a3a22ca02fc2ff00c2017c2488077061201e423584a50e061974390806301a601d2031c46b09221294381865d0e42018a03cc05f047a0232031c70d0c923b1c45a405f80be018417f846b00420c2404a80a102250186220805480bf015417f802100ee1104496809d118d015603b802100aa2d04031805f0922129438087030e1a37b432e864900c2028c3908ab9027625d40e080231d423c4417d8aca80c701dc02a8b4100be124425287030e1a197432480610e42061c55c806301be0794750850b1e22256417d80d480c701dc02a8b4100be124425287030cba018455c801d004600d4031831306ce0da40e782c30ada2a1c542406380ee01545a0805f09221294381865d00c22ae456a8ea105ba008424f862d04a6361a030c05500ee2d0402f8491094a1c0c6f7809a80bf0154010805f00c203dc01a848d00fa08d408a8ae280c3015402f8063091e028a02fc0770042277c4f3809100c203dc496405580ee01e4248805500be03dc05180990162394478840b1858a09b202fc49100be0c4c1b2833f00ee230418f89c480bf017c24d807d0e161c046f6813b159600d44ba405f80ee008425487011bda0bfc1a0405580f2124403b805501ee028c02f8098814705cc07b807708d61294381865d0e42061c55c81e50dee256204cc07701320bfc0fe409980f20bfc24884a50e06197403b839080ab01e411e805480bf) (q (ReplayFast.packedGroup 6 0x3b3c39e82f11bda01da08cc0370c4615cc02a40a185fa01e2041ccd519960484671407596fa05b46db402f80ea00bc17e80450ae61bec48c407585fe2512017c02f1261018605e80a080bb13e4083402f805e251c24b82fb0492251c49c8573128e0c4c30887530c923b1a022c947005f02c40a184430c4200bc0b8806105f6092408b402f805e0bf404186330ada001c02e843b127224c403a89450aa611bc72f402f8106011431982430c42110c08c85e515ee0cc417c80d304aa0294017892e8233020c003805d00e6046404180450bc618cc12186210886179419880d304aa02945aa411992722514498893712320c3c1284083828605c4310844301d204cc0414117829a3382050c22503790266062809914fe0aec53d40999d4604f204bce091e15023e6ce8db502da2dea02dc22104461c4c09b803180622cbc59a81211661011631081c6806300c4666816d19ad00c60c081851991002602284490e3a345c022800307422d0c1cc8d11071a344c02d80970062144c004808e806300c42758655000e193c1d981648013011400183a1168631ec07a80f302ba055c5d3800917a5025e022800307422d0c38e8d1703e6061a022c003029e111c0b78d1102ce0f0c1e28241174e0f040a7871d1a2e01146898181168605ec0bb8ed11a1e304c0c78d19052a02841428098808b059c0b78d1107820ee408c804504ae045a022c16f1a22059c1dc83c102321c4c38e8045043a0a641e28c13174e31ec0c78183012d01160b78d1102ce0ee41e081190e261c74022806d190505be0a784390e3a345c0c28b43024203dc68941678e3a345c0b38b4302de34440908d13029e10e407b416f829e059c5a184410ac9059e0a7871d1a2e06040c28d131a22059c06dc43901b5059e220814f8e3a345c0b38b430302344c0bc81670e3a05bc10e82991a2e2d0c00181851a22053c1e28ba70316055c63d418b98f603d4456414f8e3a345c0b38b43030a34440038ec5029d05be38e8d1702ce2d0c0c0816e82cf059c0c3cd0f0bea34720bccee718ad059e15a871d02cd05be76b8d1282cf345c052821b00d63b5c04f8d13008a048468840a19a1e304c68c8295050a028405e801c82cb387c0c5414f82a6304a075c00b1e150026609800918ad030e0fc80c31672056c62840d796ee371c0c08db0815f10ec22182ce815b0c646a1818c810f033c024c075148a06a403a8a4500920b9c056862b010e3a345024087815a01d4522862b02f224fc46c816705fa269203ac199127e2364056807514d2110c042808680eb01d46f44087833224fc03a80ad00e6050c51c8a63057e0c940988164810701840a68bdc80eb23640cb819d134a007c49f404980ea28141838075140a068c52289a5009224fc1848a6708ee1e0c1808a28809323644f881a3148a26940c88083033629a40cf83270d761a44392850701ba05bc04381870b1a01240fa4087888602b2041c9f1015a2364222808680eb23644f881a3148a02b403a893f003e26940c8819b14d2067c0578a670106021c06b8a590aaa03aa041c2270346291413a8075127e007c4d28191033629a44f8819f1656068c00f89a5032205ec651407593e223640d18a4503621adc6f680ad0106188403a4083834623640a7822704ea27c40568083088602920d1c1a305fe299c17d83368347068c0d4c2ff14cd068e4f882fd134a068c17d8a0483472bb43a2869711b202f424182f91451067e05682bd00e628e20cdcde9063606420ccc447015906562948d8e81af0f9429640a981ae02a20c8c19111b1064e0908d9a8323065c522418b86e6396202fc38100bd06261c1805e830f14d402f418586f6017a043c08700bd06061bc805e82db0ddc02f412186ea017a08ec35f00bd0456090811c81ab045406a40e181c20ba2030c14300c103b60b680ec809b136c02641038856040a017c1df005d05ae16482c5057e29e2062c233018a2532020c47f0e6a01046fc4143886610c40c0801d028606141f081871dee00ec01a80b102d602b20c3c01d02860f8400f80bb806a01e405d80ac830b10cc1f08303025106061f0801a82530074174812882ff338c0becbdf01e62dca0bcc447012905ce21d84b3095a0f62042c08500bd02a62b380a9018e2e8209dce7d0276234a07fc0ff00bd04b602f812d19a5023e01884eb06f6023a0b4c5011cb905361ae805e829702e401d4115829e04520a4cc2b198605745b140898112017a083c3a7020e017a071c1430039033e1a3805f81c606dc067805f029605244d0893b05fe29546de8392819f19040a5893b00be19d437582ff14aa053452880cf07250536219805e8297111c02f414985fa038e520814901c6295a075c0eb1ba1038e02f81b7088e038c49d4149836e37a20a1c61b006d005675a84d509a60052054c1ed053e235a00ace33002a005c05440c9890203240ac8228827f300c5dd83dd181504f61608ab081c71884223807308663254071413b832622f2095c42f06a904a605c801c81c30bec03e402381c2008a060c0c10125049e4cb810b13f5049621d83548247055c586412182ba055c5fc411d962a05445924115845608dc4dc4113970e16245c4410983de375207fcd791afe0ddc5ae40fd83be053207cc54507a503de1ca894e81db102c07f40df9602058c5fd40c58466) (ReplayFast.packedGroup 6 0x32477381350062058c5858b0502422c1a04ec0b304f2043c05a407180e2039204bc319028e0aa438785f8804f00dc013408181ce30e2013c09d032a0374273802700e717d406c4027803a027406e8073004e012c04b402781ba139c00e80f3013a02c40658073026e026c0bd8e0b1c120204013894701fa22b448d84291299032e17f80990116026c17d80b901950276058809c81c3012c1df8f0b099a014204ec01d01ba038c0798137013a03bc18c870e813b03d400e80dd1dce03cc03984e701f217d404c85e901c204040008081128e03046e4809d027637a204dc0070103020404d4101815e037207cc0dd1dce139c06c40af863202ba07ac0dd01e60bf40bd830706e209d474040f381da0c0c2ba40ef85aa0a52073c1a9186901ce03980e280f301e46e540e3806e02c40a340dd9cda3b9c08340db963a31bc0c28c668087010c5ac40d99b9a36dc0c08b7c81af360c0cd81591d0e31ba04dcb5d033a2cca040c081184a058c602408182ba058465d4057967605240af8b108003026c000805701b2007404080b917c6012c1ad80dd017717c404dc05700022dd46e281811b5d015e00080cd006e02ec0b84019818a052c762804f08160f141dc811f08c6133400c810101de0fc200cc04f020237e463b40018136000400c805716fe033408980370d89015e773818519da015c07980f517ce3c345da4057830a046405888aa8033026c00080d71b89000602b800101b600640718dc48033006406dc0011b42026e01b8e4e80af000404d8da11c9e3ac402b409b81ce04ac0058e310992050c1a9405781de06bc003401989f6393c709800b02863c2a000c00116d200dc0c340018362000400c80e701c603ac2058c3b02a63b9c63840198002109c00c80e302510066762809a8003036c07180f9030e104c0a18425084e04dc0008c7100060d6476b805709da07c46a482a100321a243458e3b1d5e06cc1c5813904f230ec07d84b4830f0074075ce3301d63ad207cc0ef01f2061c71980eb899203aa06dc00701f2036a071c0c502960ee40718463083e06d67198eb5002e2aaa0d8cd99019a369a0d7cc69199e055c5b441ad873a15920d5c00702b22fc40668bf880f301e46da416d9b56370c0b68b8a80ff148427c8cdb00fe38ba0d4c1811611038e071814b0801068605380c8833f067c6dd8d95030a2dc20cfc19f024206045b6419f970605b46d1419d82be2c220cdcc3902be360a0cbc1971871042e5c0810b16d5064e6e481931b6506666da8dcb024236720cbcc35024230ba09dc13b15ed0246048814d1b8102462b98090823702e41d740098236002202ec05d001104360868008815f02bc0044041808200220b9c173001106467108008831f34ac004412b82560022092c1250011022e045800880ff01fc004417582ea0022008c011001100960128008831b071c004407380e600220c5c625001102de05b8008830f2bd400441838e6e00220bdc735001105e638c800882cf12bc004414b895a00220a1c42f001103e621e800881df10d400440e388f20022070c6270011037625d8008819b12e400440c58966002205fc47f001102e623d80088163111c0044027801214ac23d84e301f2009a051c57300890266315800880fb36745bd81851b9501e60c08b7a80ab110c004403b88c6100c07740378866002200dc01b020d00d61cd8008804706740d0402198ce31ac0908c6e803f0264062401d8876002200dc5f100e9002600e801b05f6008400d80370c52006c01b862300360bec01d801f01ba008c12f8e091c1e002200fc07d00f2006c17d801f006a015432180e080fb0bf400d401f80fa37ac01a401b803e006a01dc14b02ce0be401d401f8636059c00f8de900a901de03b8b32812b17dc5928b3f02b22d9203bc15916b9007e03b801d02ce02e400f80b1012a050c071801b014600d401d82c5064e1ae46f7830700fa154c301859b0b3e03340a380bf0bea311a066c3270d761c9430582970b9e00142c585170ade03320bbce091d0105be0b1815f02b22dc461b849d18d905ae6ff8f1282cf0074174801f1ded05966ae81211ab102866c080a11af9053e77085730e9502660b580988237046c39c85e3038d04f66d48dc102da2e2209acb03184605b4610407580ea367a099c3190e6103666cc80d91b5d04a66388ce502ae2dd2091cd7916ba06146c1411998ea055c676405d88860172086c4431d6901761e88e2101a204d41d68eb500ba009a037c1a700de0aca085c18516f1035e0c28b748183162406b40bd967e334c0b68ce0817705346df409b813602ec0ae8151163d02ee0918bf2816b277408580b3958204344df40a182da2d92049ccb9196e048465e407780ee038c22080ba80ef006c07180b1025201e401a84770f0600ea030cd831af204846bf404382422d6a010c07d05fa00dc010807900c218a401a4009806e0cac13c807d006e01dc17f80350bf6154c5788d53012635ac2d0828304fa0124004862309e20a3c03e80b3008602d40d7409380fa0bfc01a85530b2e180c3a28697012602cc1c78042812701f417f80350aa62eac05e80a080ef01f401b8093018215545d58043047e13f402a861f0069010e03e80b3006e18a408c8077006a154c1188695008501de010807d016600dc3148623006a154c6a982830c06))) (q (ReplayFast.packedGroup 6 0xec058801d077a00d421083f102e6005c01f80478192010e0228573027900d60a580b908c5002600d8027029602e429080350afe0eb4231801b017200ec02a802700fe148401a857f075a0f547058585001200dc72785e30a6600c407880cd0162007421083f102e60d0c00b803f019201140b685bf029e25c201ac0270bc603340c64027806e02c402a80271c9e17c401d80751a2a3592015c055006e1cea014c1411e25009e01d8055004e041c77380db0086015401b803b004e02c406d81070e26048c0d3807d05623052013c0b1006e015401d80f700c200d401080270cda011a013c03701ee00c401b80f100aa053402a80350076008401381df00d2018401b80b11b6e356c2f4809f007208240c98029052e00ac0014035809201b400d80550076018403580b1006a0114097803112720f5c2a4818f0116177c1588c15033101260588055007e00d400d803b0062015401b80b1003a064471980610116020c2f481931e26029404f8197175206e414280d504e6079201ac03b00aa00dc07b806102b2020a00dc03b00aa00dc0588007003601440248035018a013c07b80438246056c03b4035806a052c00d8055006e007400a40358036015401b81a7008601440248055006e006c38980b1000e00ec00e80350246056c158808d010e2d9a028c0551dce006a027c055006e006c38880530162007405f80c51bfe026a024c03700920154727801a8087010c00d4049803600ec02a8037003a00d406d814b018a005201ac01b006e03da00dc01b006a012402785f118e5012602785e3003602c40038055006e00740248051019e016a028c04f006a02c400380370bc6006c028805b855e0232028c03b0bc600dc01880f100b6041400e804907de14cc02a846d07fa1bb436b805100f6062202dc05b082e35dc0aa8c2c80b735ec0aa8c3280a303fc047815b082e017a027c035007601540418055007600d4030801b0162001c0ac8020803700d40588055006e04cc00d4047832e057c041401b80aa006c01dc0470062015401b80b1003a00ec0668065003203c40bd813b0096014402785e300b3001402bc27f18a9014600385650191013e01d80c50296033401b801d0772118c027800f07e20db42c885f8809f00ec0a580c50772118c00e80b1006e0154025801900ca05ec018813b01e20334785870f099a17e41f885bb002e027c06480451cee24e2025c0c502960c647858355099a0ee4028403b803a015402b804b1e1613341678be3017e00940ba8047006200dc05880f1009e177c0b3805b002e0c0c04f80bb00f200ec74e8059055e382431a8031006e03c402a80b1003a03040bf80d700bb01142df88b28077011c02a801d00962f8c03c80b1006e05d41818307061602fc1df80e100761da415780450b7e091c2a9895280b7012c05f8df907e20f22027c01d00aa015c0258f0b099613241678be3017e00942bf81088097012c027817a80af02c4018813b006e03c402a8047003a04dc02b85f10bbe059c2f4805901da0c640a380270e62020414a8f0b06aa0a9410f805b03ca133413884210472046c0388ad880b30014625841719a9015e0588031027600dc078804700aa045a023c037003a01540754043806e01547274031803a011c0218031016200bc3b482fd05f2029a023c183008e015405880a5008600c401b802f003a09a410a82f905fa02d407b8056808f02c404c804300aa011c0524057814e065c03081550041011e19881ff0555010e058803700aa04cc05882fd0062026401b801d01160be4053809b01720bfc17d80ad00ba02bc1e94031806202641988269008500c601b80470162051c18c82fb05fa007417c80a700aa04cc062814b005e06ec01882ad0bc6040c07e8463048a02cc1dc812480630bec02382f9006e02c418c81bb01320cc413782fd015a051c17f800d003a029c02a81331dce00bc1548e8303a21c9c0a280fb006217b45f185250002016409a80df00ae0224042816311ce23a43d488e280af2bec02b8b0f160e2be45898b050b1e145c2a0811d01560692018c047006e02c40a382a905fa007417c80a700aa02640998ee7006200ba021c0b1008e0bf400e82f9014e00dc02a809902663b9c198802f0126077410080318bf2025c02a80310166057c0ae80430ea9024e04c833104d602c402382fd003a0be4053803700aa04cc0178319028e0bfc15685e3043e02dc08880b30002016609385530139011e04c80b1005e015400e8047066209a417e80a505f20682023c05507ce0314058802f003a016402382fd05f205e42e580a719b6157c29382fb0192397414e83d4808f016417f803700aa069c2f18099066202c40178093014a07fc06982ab016a011a02cc099066202c401780550316024c05281ff05560162049c58504b2030a02cc18b00aa026419880b1006e00bc052821503fe03dc06980b505fe011e02c82fd01320cc402a80b1014a09ac10a801d02d6011a02cc58501d2016404981551886078c5de40598b0a057c0a8825918c9011e01b805501620a740e180c5029600bc05480f7016a011c0c5858500b1011e0638047041e016609f8259185205645fa4047813239240bc8059008e0752063c55f02f20d2a05ac099006e007472e8ed1099a13242af85f902f2175a054c567015206ac0638c268167) (q (ReplayFast.packedGroup 5 0xbc09d830b006e000400485f7020e015400280b1002e036c0ab80130e26179403e800d002a05f4037805c802f000400485f7020e015477340158012015400085f5030a367a008c00100aa00242fb80728017064c1438196800b000400485f519d5000600485f50bee015401b800501ee1b1400880010016084c67e400b800a015401b8e33003a02c40058017018a052c00480f7002a06d423183bd1bf237fc77385f5006604540174011803a00dc02a814b018a001400a81b50776118a002c0090bea179402a80b1000a004477680a5001e0b9c09d817b007e096c0c68585003d004600280110032015400e80650162002401b817b009604ec01785f50229006600485f50bee01540cf4011801217d42fb80550032067a007c00900aa02c400e80a505c200a2002c00f0012179400285f5006e015c0b8400f801200dc058814705b200dc0788055001217d408b400980aa00ec01380cd0012003c0968027003600dc02a800f006a0ef4008803101e20334058801d0e2603dc7738e330026069c6ff82b1000a0324016805c806b003c004801b004e052c06680b90076015401b801d08c606d40964011804e0334185800f001200ec02a8037003a0c0c031812c801f00c401b80f100aa053401a80b1006224e400d8027001e02c4022860b0b0a00dc24b856d003a015401880330012033401d8313033e1844052874f0e4a16340b28265027624c4185864d1289003e018803701e201540a6801d016200dc02a80310036009c0198009019a00ec0078011006b015401380cd003a02c401b8031003600cc0b78d80802302c4051400f8022003a019c14b017238cc75a813b002e002c26a8df907e20ef423140119b7206146c9400f9b8203dc5c44009801e178c0048011006e01540138e4f006203c4066803b0162007c00280bd0266015a00fc13b060e09c4019400f801200dc02a80b1001e08640268147003e014401a401f9a2a08140338260801f002401b8055004e393c066803b0162003c00f80bd1a2a029412e8038803f003c013801b016200dc02a80310bc6393c00480490022033405c801d003d00d6004803700aa009c72780cd007602c4021401f81e20c6474e8090801f009c00d80b1006e015401885e31c9e00240248047006a0eb400880f1019a00ec00e800f00b202440208303055e028401e801e801f02c402a800f002e027c0278051806e01540138e4f019a00ec04a80a102c602f2027c055004e003c0588017013e002401b8e4f019a00ec0214047801200dc02a80271c9e033401d80b1003a118421083f102e6003c00b809f008d0126004803700aa006c0138e4f019a) (ReplayFast.packedGroup 3 0x40018055006e007407580108003000c00080090bee015400e8eed02d239740d680b9004a05da001c005000200242f785f700aa00dc0588007001e029401582e1041a003407b8003001624d2006c0f7004205440cb4007800200242fb81070bea00140458037016200340178007031e0434124813b06160342006c0090bee17bc00080550026042c00b80db006e007400a82df05ce0b6417f800d0262068c51f85a11441005600485f70002015400b80db006e041c38980050012179401b80f10566008c1754013801217dc0008055002e036c00280b102ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23961 : (runProg 6 (evenMask 217) (s23961,get4 s23961 0) p23961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h24 h39 h40 h56 h64 h72 h79 h80 h94 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s23961 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4218 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1022,(R (R Z5212 u15 15) u79 79),Z1022,Z1022⟩,⟨(R u108 Z2164 108),(R Z7192 u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R Z3179 u64 64)⟩,⟨⟨Z148,Z4556,Z148,Z148⟩,⟨Z1321,Z5353,Z1321,Z1321⟩,⟨(R u109 Z2360 109),(R Z7402 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3493⟩,⟨⟨(R u65 Z441 65),(R Z4831 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R u93 Z1531 93) 94),Z6750,(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,⟨(R u113 Z2554 113),(R (R Z7487 u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3758⟩,⟨⟨Z671,Z5011,Z671,Z671⟩,⟨(R Z1842 u44 44),Z6871,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2835 u120 120),(R Z7704 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4251 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1040,(R (R Z5235 u15 15) u79 79),Z1040,Z1040⟩,⟨(R u108 Z2219 108),Z7238,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z190 u72 72),Z4676,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1380,Z5459,Z1380,Z1380⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R Z7422 u64 64) u80 80),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3540⟩,⟨⟨Z501,Z4909,Z501,Z501⟩,⟨(R (R Z1629 u30 30) u64 64),Z6775,(R (R Z1629 u30 30) u64 64),(R (R Z1629 u30 30) u64 64)⟩,⟨(R u113 Z2602 113),Z7516,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3826⟩,⟨⟨Z796,(R (R Z5063 u15 15) u79 79),Z796,Z796⟩,⟨(R u108 Z1862 108),(R Z6941 u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2965,Z7754,Z2965,Z2965⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4336,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1144 u85 85),(R (R Z5258 u15 15) u79 79),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z7290,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3328⟩,⟨⟨Z263,(R Z4756 u72 72),Z263,Z263⟩,⟨Z1421,Z5636,Z1421,Z1421⟩,⟨(R u49 Z2493 49),(R Z7440 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3620⟩,⟨⟨Z548,(R (R Z4931 u15 15) u79 79),Z548,Z548⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6793,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2682 49),(R (R Z7577 u24 24) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3875⟩,⟨⟨Z933,Z5126,Z933,Z933⟩,⟨Z1961,(R Z7069 u80 80),Z1961,Z1961⟩,⟨(R Z3020 u60 60),(R Z7793 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4450,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1199 u95 95),(R (R Z5284 u15 15) u79 79),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u109 Z2322 109),(R (R Z7342 u24 24) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3417⟩,⟨⟨(R u39 Z310 39),(R (R (R Z4783 u15 15) u72 72) u79 79),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u124 Z1454 124),Z5809,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2519 113),(R (R Z7460 u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3680⟩,⟨⟨Z579,Z4978,Z579,Z579⟩,⟨(R u39 Z1782 39),Z6835,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R Z2781 u120 120),(R (R Z7662 u24 24) u40 40),(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R (R (R Z3983 u15 15) u72 72) u79 79)⟩,⟨⟨Z991,Z5182,Z991,Z991⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z7147 u40 40),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,(R u124 Z3085 124),(R (R Z4190 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4228 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1027,(R (R Z5217 u15 15) u79 79),Z1027,Z1027⟩,⟨(R u108 Z2176 108),(R Z7197 u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R Z3205 u125 125)⟩,⟨⟨Z161,Z4594,Z161,Z161⟩,⟨(R Z1328 u30 30),Z5429,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 Z2364 109),(R Z7408 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3500⟩,⟨⟨Z466,(R Z4839 u72 72),Z466,Z466⟩,⟨(R u94 (R u93 Z1535 93) 94),(R Z6756 u40 40),(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,⟨(R u113 Z2558 113),(R Z7493 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3762⟩,⟨⟨(R Z695 u30 30),Z5028,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1847,(R Z6880 u64 64),Z1847,Z1847⟩,⟨(R u56 Z2841 56),(R Z7722 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z4050⟩⟩,⟨⟨⟨Z35,Z4266,Z35,Z35⟩,⟨Z1101,(R (R Z5240 u15 15) u79 79),Z1101,Z1101⟩,⟨(R u108 Z2225 108),Z7244,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u124 Z3303 124)⟩,⟨⟨Z194,(R Z4733 u72 72),Z194,Z194⟩,⟨Z1406,Z5498,Z1406,Z1406⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z7426 u24 24) u40 40) u80 80),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,Z3581⟩,⟨⟨Z509,Z4916,Z509,Z509⟩,⟨(R u94 Z1643 94),(R Z6780 u80 80),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u113 Z2613 113),(R Z7540 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3843⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5068 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6951 u40 40),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2969 u60 60),(R Z7765 u64 64),(R Z2969 u60 60),(R Z2969 u60 60)⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4350,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,(R (R Z5263 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z7297 u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3339⟩,⟨⟨Z270,(R (R (R Z4768 u15 15) u72 72) u79 79),Z270,Z270⟩,⟨Z1430,Z5652,Z1430,Z1430⟩,⟨(R u113 Z2506 113),(R Z7444 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3639⟩,⟨⟨Z562,Z4939,Z562,Z562⟩,⟨Z1735,Z6800,Z1735,Z1735⟩,⟨Z2734,(R Z7607 u40 40),Z2734,Z2734⟩,Z3879⟩,⟨⟨Z958,Z5136,Z958,Z958⟩,⟨Z1968,(R (R Z7074 u40 40) u80 80),Z1968,Z1968⟩,⟨(R u124 Z3029 124),(R Z7805 u40 40),(R u124 Z3029 124),(R u124 Z3029 124)⟩,Z4145⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4466,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1232,(R (R Z5297 u15 15) u79 79),Z1232,Z1232⟩,⟨(R u45 Z2332 45),Z7357,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3427⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z4797 u72 72),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u124 Z1458 124),(R Z6341 u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2524 49),(R (R Z7466 u40 40) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3708⟩,⟨⟨Z593,Z4982,Z593,Z593⟩,⟨(R Z1812 u103 103),Z6843,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2785,(R (R Z7677 u24 24) u64 64),Z2785,Z2785⟩,(R Z3992 u72 72)⟩,⟨⟨Z998,(R (R Z5193 u15 15) u79 79),Z998,Z998⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7165,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u124 (R u108 Z3090 108) 124),(R (R Z4198 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4233 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1031,(R (R Z5224 u15 15) u79 79),Z1031,Z1031⟩,⟨Z2187,(R (R Z7201 u64 64) u80 80),Z2187,Z2187⟩,(R Z3235 u64 64)⟩,⟨⟨Z165,Z4614,Z165,Z165⟩,⟨Z1348,Z5433,Z1348,Z1348⟩,⟨(R u45 Z2385 45),(R Z7412 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3512⟩,⟨⟨Z476,(R Z4874 u72 72),Z476,Z476⟩,⟨(R u29 Z1555 29),Z6761,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2577 49),(R Z7502 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3771⟩,⟨⟨Z788,Z5045,Z788,Z788⟩,⟨Z1851,Z6908,Z1851,Z1851⟩,⟨(R u113 Z2927 113),(R Z7733 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4056 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4290,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1121 u24 24) u30 30),(R (R Z5246 u15 15) u79 79),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z7251,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3318⟩,⟨⟨(R u65 Z227 65),(R Z4738 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1410 u89 89),Z5587,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2469,(R (R Z7431 u24 24) u80 80),Z2469,Z2469⟩,Z3591⟩,⟨⟨Z522,(R (R Z4922 u15 15) u79 79),Z522,Z522⟩,⟨(R (R Z1657 u80 80) u95 95),(R Z6784 u80 80),(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨(R u113 Z2617 113),(R Z7544 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3855⟩,⟨⟨Z906,Z5081,Z906,Z906⟩,⟨(R Z1920 u103 103),(R Z7011 u40 40),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z2983 124),(R Z7772 u40 40),(R u124 Z2983 124),(R u124 Z2983 124)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4378,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1173 u24 24),(R (R Z5271 u15 15) u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z2301 45),(R Z7303 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3355⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4772 u15 15) u72 72) u79 79),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1441,Z5701,Z1441,Z1441⟩,⟨(R u113 Z2510 113),(R Z7451 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3647⟩,⟨⟨Z566,Z4953,Z566,Z566⟩,⟨Z1750,Z6812,Z1750,Z1750⟩,⟨(R u56 Z2748 56),(R Z7637 u24 24),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3885⟩,⟨⟨Z979,Z5146,Z979,Z979⟩,⟨Z1973,(R (R Z7081 u64 64) u80 80),Z1973,Z1973⟩,⟨(R u124 Z3034 124),(R Z7810 u40 40),(R u124 Z3034 124),(R u124 Z3034 124)⟩,Z4154⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4506,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5305 u15 15) u79 79),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u45 Z2336 45),(R Z7372 u40 40),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3437⟩,⟨⟨Z355,(R Z4808 u72 72),Z355,Z355⟩,⟨(R u29 Z1474 29),(R Z6473 u24 24),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2529 49),(R (R Z7478 u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3719⟩,⟨⟨(R u108 Z600 108),Z4991,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1817 u103 103),(R Z6855 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z7684 u24 24) u64 64),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩,(R Z4006 u72 72)⟩,⟨⟨Z1005,(R (R Z5201 u15 15) u79 79),Z1005,Z1005⟩,⟨Z2133,(R Z7180 u40 40),Z2133,Z2133⟩,(R u124 (R u108 Z3095 108) 124),(R (R Z4204 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4246 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1036,(R (R Z5229 u15 15) u79 79),Z1036,Z1036⟩,⟨(R Z2210 u44 44),(R Z7215 u24 24),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R (R Z3261 u95 95) u125 125)⟩,⟨⟨Z183,Z4656,Z183,Z183⟩,⟨Z1362,Z5442,Z1362,Z1362⟩,⟨(R u109 Z2411 109),(R Z7417 u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3533⟩,⟨⟨Z483,(R (R Z4904 u15 15) u79 79),Z483,Z483⟩,⟨(R u29 Z1568 29),Z6768,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2588 49),(R Z7509 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3797⟩,⟨⟨Z792,(R (R Z5059 u15 15) u79 79),Z792,Z792⟩,⟨(R u108 Z1855 108),(R Z6935 u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2952,(R Z7743 u40 40),Z2952,Z2952⟩,Z4066⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4320,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 Z1135 94),(R (R Z5251 u15 15) u79 79),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z7266 u40 40),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3324⟩,⟨⟨Z258,(R Z4749 u72 72),Z258,Z258⟩,⟨Z1415,Z5603,Z1415,Z1415⟩,⟨(R u108 Z2478 108),(R Z7435 u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3615⟩,⟨⟨Z536,(R (R Z4926 u15 15) u79 79),Z536,Z536⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6789 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2663 124),(R Z7567 u24 24),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3866⟩,⟨⟨Z923,Z5116,Z923,Z923⟩,⟨Z1951,(R Z7030 u64 64),Z1951,Z1951⟩,⟨Z2997,Z7783,Z2997,Z2997⟩,(R (R Z4123 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4434,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,(R (R Z5278 u15 15) u79 79),Z1193,Z1193⟩,⟨(R u109 Z2313 109),(R Z7312 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3373⟩,⟨⟨Z298,(R (R (R Z4777 u15 15) u72 72) u79 79),Z298,Z298⟩,⟨(R u124 Z1446 124),Z5745,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2514 113),(R Z7456 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3672⟩,⟨⟨Z571,Z4959,Z571,Z571⟩,⟨Z1762,Z6829,Z1762,Z1762⟩,⟨Z2754,(R (R Z7651 u24 24) u64 64),Z2754,Z2754⟩,(R Z3976 u72 72)⟩,⟨⟨Z985,Z5163,Z985,Z985⟩,⟨(R u39 Z1989 39),(R (R Z7117 u24 24) u64 64),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z3080 124),Z7844,(R u124 Z3080 124),(R u124 Z3080 124)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4534,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,Z5340,Z1307,Z1307⟩,⟨(R u109 Z2356 109),(R Z7398 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3456⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4824 u72 72),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u94 (R u93 Z1527 93) 94),Z6714,(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,⟨(R u113 Z2549 113),(R (R Z7482 u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3737⟩,⟨⟨(R u108 Z607 108),Z5000,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1828,(R Z6860 u40 40),Z1828,Z1828⟩,⟨(R u39 Z2807 39),(R Z7689 u40 40),(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R Z4016 u72 72)⟩,⟨⟨Z1017,(R (R Z5208 u15 15) u79 79),Z1017,Z1017⟩,⟨Z2154,(R Z7187 u64 64),Z2154,Z2154⟩,(R u124 Z3100 124),(R (R Z4211 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4220 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R (R Z5213 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u108 Z2166 108),(R Z7193 u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z158,Z4562,Z158,Z158⟩,⟨Z1322,Z5368,Z1322,Z1322⟩,⟨(R u109 Z2361 109),(R (R Z7403 u40 40) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3495⟩,⟨⟨(R u65 Z447 65),(R Z4833 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R u93 Z1532 93) 94),Z6753,(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,⟨(R u113 Z2555 113),(R (R Z7488 u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3759⟩,⟨⟨Z682,Z5016,Z682,Z682⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6873 u64 64),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7706 u40 40),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4252 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1041,(R (R Z5236 u15 15) u79 79),Z1041,Z1041⟩,⟨(R u108 Z2220 108),Z7239,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u124 Z3297 124)⟩,⟨⟨Z191,Z4686,Z191,Z191⟩,⟨Z1394,Z5463,Z1394,Z1394⟩,⟨(R (R Z2457 u40 40) u44 44),(R (R Z7423 u24 24) u80 80),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,Z3542⟩,⟨⟨Z506,Z4910,Z506,Z506⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),Z6777,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2604 113),(R Z7521 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3827⟩,⟨⟨Z797,(R (R Z5064 u15 15) u79 79),Z797,Z797⟩,⟨Z1863,(R Z6944 u80 80),Z1863,Z1863⟩,⟨Z2966,(R Z7758 u64 64),Z2966,Z2966⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4342,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,(R (R Z5259 u15 15) u79 79),Z1148,Z1148⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z7294 u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3331⟩,⟨⟨Z267,(R Z4757 u72 72),Z267,Z267⟩,⟨Z1424,Z5637,Z1424,Z1424⟩,⟨(R u49 Z2497 49),(R Z7441 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3632⟩,⟨⟨(R Z559 u79 79),(R (R Z4932 u15 15) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6794 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2708 113),Z7582,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3876⟩,⟨⟨Z934,Z5127,Z934,Z934⟩,⟨Z1962,(R (R Z7070 u24 24) u80 80),Z1962,Z1962⟩,⟨(R Z3021 u60 60),(R Z7796 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4452,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1200 u85 85) u95 95),(R (R Z5292 u15 15) u79 79),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z7345 u40 40),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3418⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4786 u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u124 Z1455 124),Z5852,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2521 113),(R (R Z7462 u40 40) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3684⟩,⟨⟨Z582,Z4979,Z582,Z582⟩,⟨(R u39 Z1783 39),Z6836,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R Z2782 u120 120),(R (R Z7663 u24 24) u40 40),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R (R (R Z3984 u15 15) u72 72) u79 79)⟩,⟨⟨Z992,Z5185,Z992,Z992⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z7150 u40 40),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,(R u124 (R u108 Z3086 108) 124),(R (R Z4193 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4230 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1028,(R (R Z5220 u15 15) u79 79),Z1028,Z1028⟩,⟨(R u108 Z2177 108),(R Z7198 u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3211⟩,⟨⟨Z162,Z4596,Z162,Z162⟩,⟨(R Z1330 u30 30),Z5430,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2382,(R Z7409 u80 80),Z2382,Z2382⟩,Z3503⟩,⟨⟨Z471,(R Z4850 u72 72),Z471,Z471⟩,⟨(R u94 (R u93 Z1536 93) 94),Z6758,(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,⟨Z2574,Z7495,Z2574,Z2574⟩,Z3763⟩,⟨⟨(R Z696 u30 30),Z5037,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1848,(R Z6883 u64 64),Z1848,Z1848⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),Z7725,(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩,Z4052⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4270,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R (R Z5241 u15 15) u79 79),Z1114,Z1114⟩,⟨Z2231,Z7245,Z2231,Z2231⟩,(R u124 Z3309 124)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4734 u15 15) u72 72) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1407 u89 89) u95 95),Z5501,(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R Z7428 u24 24) u80 80),(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,Z3582⟩,⟨⟨Z510,Z4919,Z510,Z510⟩,⟨(R u94 Z1645 94),(R (R Z6781 u24 24) u80 80),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2614 113),(R Z7541 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5071 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6977 u24 24),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2970 u60 60),(R Z7768 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4362,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1170 u24 24),(R (R Z5266 u15 15) u79 79),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u108 Z2290 108),(R (R Z7299 u40 40) u80 80),(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3341⟩,⟨⟨Z282,(R (R (R Z4769 u15 15) u72 72) u79 79),Z282,Z282⟩,⟨(R Z1437 u60 60),Z5656,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u113 Z2507 113),(R (R Z7445 u40 40) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641⟩,⟨⟨(R Z563 u79 79),Z4940,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1736,(R Z6805 u64 64),Z1736,Z1736⟩,⟨(R u56 Z2736 56),(R Z7622 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3880⟩,⟨⟨Z959,Z5139,Z959,Z959⟩,⟨Z1969,(R Z7077 u80 80),Z1969,Z1969⟩,⟨(R u124 Z3030 124),(R Z7806 u40 40),(R u124 Z3030 124),(R u124 Z3030 124)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4470,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1238,(R (R Z5298 u15 15) u79 79),Z1238,Z1238⟩,⟨(R u45 Z2333 45),(R Z7362 u40 40),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3428⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z4800 u72 72),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u124 Z1459 124),(R Z6343 u80 80),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u49 Z2525 49),(R (R (R Z7467 u40 40) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3710⟩,⟨⟨Z594,Z4985,Z594,Z594⟩,⟨(R Z1813 u103 103),Z6845,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2786 u120 120),(R Z7679 u24 24),(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R Z3998 u72 72)⟩,⟨⟨Z999,(R (R Z5195 u15 15) u79 79),Z999,Z999⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z7166 u64 64),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u124 Z3091 124),(R (R Z4201 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4234 u15 15) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,(R (R Z5225 u15 15) u79 79),Z1032,Z1032⟩,⟨Z2189,(R Z7203 u24 24),Z2189,Z2189⟩,(R Z3258 u125 125)⟩,⟨⟨Z166,Z4616,Z166,Z166⟩,⟨Z1353,Z5434,Z1353,Z1353⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7413 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3527⟩,⟨⟨Z477,(R Z4888 u72 72),Z477,Z477⟩,⟨(R u29 Z1557 29),Z6762,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2578 49),(R Z7503 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3773⟩,⟨⟨Z789,Z5046,Z789,Z789⟩,⟨(R u108 Z1852 108),(R Z6932 u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2933 113),Z7737,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4058⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4294,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1132 94),(R (R Z5247 u15 15) u79 79),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z7255,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3319⟩,⟨⟨Z247,(R Z4739 u72 72),Z247,Z247⟩,⟨(R (R Z1412 u89 89) u95 95),Z5592,(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,⟨(R u108 Z2472 108),(R (R Z7432 u24 24) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3596⟩,⟨⟨Z528,(R (R Z4923 u15 15) u79 79),Z528,Z528⟩,⟨Z1659,(R (R Z6785 u40 40) u80 80),Z1659,Z1659⟩,⟨Z2628,(R (R Z7545 u40 40) u64 64),Z2628,Z2628⟩,Z3856⟩,⟨⟨Z907,Z5083,Z907,Z907⟩,⟨Z1924,(R (R Z7015 u40 40) u64 64),Z1924,Z1924⟩,⟨(R u124 Z2984 124),(R Z7773 u40 40),(R u124 Z2984 124),(R u124 Z2984 124)⟩,Z4116⟩⟩,⟨⟨⟨Z88,Z4422,Z88,Z88⟩,⟨Z1180,(R (R Z5272 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u45 Z2302 45),(R Z7305 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3357⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4773 u15 15) u72 72) u79 79),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1442,Z5718,Z1442,Z1442⟩,⟨(R u113 Z2511 113),(R (R Z7452 u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3649⟩,⟨⟨Z567,Z4954,Z567,Z567⟩,⟨Z1759,(R Z6817 u64 64),Z1759,Z1759⟩,⟨(R u56 Z2749 56),(R Z7638 u24 24),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3886⟩,⟨⟨Z980,Z5147,Z980,Z980⟩,⟨Z1974,(R Z7083 u24 24),Z1974,Z1974⟩,⟨(R u124 Z3035 124),(R (R Z7811 u40 40) u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4510,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z5306 u15 15) u79 79),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u45 Z2337 45),(R (R Z7376 u40 40) u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3452⟩,⟨⟨Z358,(R Z4811 u72 72),Z358,Z358⟩,⟨(R u29 Z1475 29),(R Z6481 u24 24),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2530 49),(R Z7479 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3721⟩,⟨⟨(R u108 Z601 108),Z4992,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1818,(R Z6857 u40 40),Z1818,Z1818⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7686 u24 24) u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,(R Z4008 u72 72)⟩,⟨⟨Z1009,(R (R Z5202 u15 15) u79 79),Z1009,Z1009⟩,⟨Z2136,Z7183,Z2136,Z2136⟩,(R u124 Z3096 124),(R (R Z4206 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4247 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1037,(R (R Z5230 u15 15) u79 79),Z1037,Z1037⟩,⟨(R Z2211 u44 44),Z7224,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u124 Z3291 124)⟩,⟨⟨Z187,Z4666,Z187,Z187⟩,⟨Z1368,Z5448,Z1368,Z1368⟩,⟨(R u109 Z2420 109),(R Z7418 u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3534⟩,⟨⟨Z488,Z4905,Z488,Z488⟩,⟨Z1606,Z6770,Z1606,Z1606⟩,⟨(R u49 Z2589 49),(R Z7510 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3799⟩,⟨⟨Z793,(R (R Z5060 u15 15) u79 79),Z793,Z793⟩,⟨(R u108 Z1858 108),(R Z6937 u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2953,(R Z7745 u40 40),Z2953,Z2953⟩,Z4070⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 Z1136 94),(R (R Z5252 u15 15) u79 79),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z7267 u40 40),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3325⟩,⟨⟨Z259,(R Z4750 u72 72),Z259,Z259⟩,⟨Z1416,Z5606,Z1416,Z1416⟩,⟨(R Z2485 u80 80),(R (R Z7436 u40 40) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3617⟩,⟨⟨(R Z537 u15 15),(R (R Z4927 u15 15) u79 79),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6790 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2669 124),(R Z7572 u24 24),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3868⟩,⟨⟨Z930,Z5117,Z930,Z930⟩,⟨Z1953,(R Z7038 u80 80),Z1953,Z1953⟩,⟨Z2999,(R Z7786 u64 64),Z2999,Z2999⟩,(R (R Z4124 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4442,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1195 u85 85) u95 95),(R (R Z5279 u15 15) u79 79),(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨(R u109 Z2315 109),(R Z7320 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3395⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4778 u15 15) u72 72) u79 79),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u124 Z1448 124),Z5746,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u113 Z2515 113),(R Z7457 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3675⟩,⟨⟨Z573,Z4960,Z573,Z573⟩,⟨Z1763,Z6830,Z1763,Z1763⟩,⟨Z2768,(R (R Z7652 u24 24) u40 40),Z2768,Z2768⟩,(R Z3978 u72 72)⟩,⟨⟨Z986,Z5164,Z986,Z986⟩,⟨(R u39 Z1994 39),(R Z7120 u40 40),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7846,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩,Z4170⟩⟩,⟨⟨⟨Z141,Z4536,Z141,Z141⟩,⟨Z1309,Z5341,Z1309,Z1309⟩,⟨(R u109 Z2357 109),(R (R Z7399 u24 24) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3458⟩,⟨⟨Z406,(R Z4825 u72 72),Z406,Z406⟩,⟨(R u94 (R u93 Z1528 93) 94),Z6731,(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,⟨(R u113 Z2551 113),(R Z7484 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3738⟩,⟨⟨(R u108 Z611 108),Z5005,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1834,(R Z6861 u40 40),Z1834,Z1834⟩,⟨Z2828,Z7695,Z2828,Z2828⟩,(R Z4022 u72 72)⟩,⟨⟨Z1018,(R (R Z5209 u15 15) u79 79),Z1018,Z1018⟩,⟨Z2156,(R Z7188 u80 80),Z2156,Z2156⟩,(R u45 (R u29 Z3115 29) 45),(R (R Z4212 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4226 u15 15) u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1025,(R (R Z5215 u15 15) u79 79),Z1025,Z1025⟩,⟨(R u108 Z2173 108),(R (R Z7194 u40 40) u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z159,Z4582,Z159,Z159⟩,⟨Z1323,Z5401,Z1323,Z1323⟩,⟨(R u109 Z2362 109),(R Z7405 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3496⟩,⟨⟨Z459,(R Z4836 u72 72),Z459,Z459⟩,⟨(R u94 (R u93 Z1533 93) 94),Z6754,(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,⟨(R u113 Z2556 113),(R Z7489 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3760⟩,⟨⟨(R Z692 u30 30),Z5022,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1845,Z6876,Z1845,Z1845⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7707 u40 40),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4254,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1044 29),(R (R Z5237 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z2223 108),(R Z7240 u40 40),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3300⟩,⟨⟨(R Z192 u72 72),Z4702,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1395,Z5476,Z1395,Z1395⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z7424 u24 24) u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3543⟩,⟨⟨Z507,Z4914,Z507,Z507⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z6778 u64 64),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2605 113),(R Z7523 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5066 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u108 Z1864 108),(R (R Z6945 u64 64) u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2967 u60 60),Z7761,(R Z2967 u60 60),(R Z2967 u60 60)⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4344,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1160,(R (R Z5261 u15 15) u79 79),Z1160,Z1160⟩,⟨(R u108 Z2286 108),(R (R Z7295 u24 24) u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3335⟩,⟨⟨Z268,(R Z4761 u72 72),Z268,Z268⟩,⟨Z1425,Z5642,Z1425,Z1425⟩,⟨(R u49 Z2502 49),(R Z7442 u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3633⟩,⟨⟨(R Z560 u79 79),(R (R Z4935 u15 15) u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1712,Z6795,Z1712,Z1712⟩,⟨(R u113 Z2719 113),(R Z7587 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3877⟩,⟨⟨Z936,Z5131,Z936,Z936⟩,⟨Z1963,(R Z7071 u80 80),Z1963,Z1963⟩,⟨(R Z3023 u60 60),(R Z7803 u40 40),(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4462,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1228,(R (R Z5293 u15 15) u79 79),Z1228,Z1228⟩,⟨(R u45 Z2330 45),Z7349,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3422⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4789 u72 72),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1456,(R Z6173 u80 80),Z1456,Z1456⟩,⟨Z2522,(R (R Z7463 u40 40) u80 80),Z2522,Z2522⟩,Z3688⟩,⟨⟨(R Z590 u44 44),Z4980,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u39 Z1784 39),(R Z6838 u64 64),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R Z2783 u120 120),(R (R (R Z7666 u24 24) u40 40) u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z3986 u72 72)⟩,⟨⟨Z993,Z5186,Z993,Z993⟩,⟨Z2067,(R (R Z7151 u40 40) u64 64),Z2067,Z2067⟩,(R u124 (R u108 Z3088 108) 124),(R (R Z4194 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4231 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1029,(R (R Z5221 u15 15) u79 79),Z1029,Z1029⟩,⟨(R u108 Z2178 108),(R Z7199 u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R Z3232 u64 64)⟩,⟨⟨Z163,Z4602,Z163,Z163⟩,⟨(R u94 Z1344 94),Z5431,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u45 Z2383 45),(R (R Z7410 u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3505⟩,⟨⟨Z472,(R Z4852 u72 72),Z472,Z472⟩,⟨(R u94 Z1552 94),Z6759,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2575,(R Z7500 u64 64),Z2575,Z2575⟩,Z3764⟩,⟨⟨(R u94 Z714 94),Z5040,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u108 Z1849 108),(R Z6902 u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z7726 u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩,(R (R Z4054 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4274,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1117 u24 24) u30 30),(R (R Z5242 u15 15) u79 79),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2235,Z7248,Z2235,Z2235⟩,(R Z3314 u120 120)⟩,⟨⟨(R u1 Z201 1),(R Z4735 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1408 u89 89) u95 95),Z5576,(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,⟨(R u108 Z2466 108),(R (R Z7429 u24 24) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3585⟩,⟨⟨Z511,Z4920,Z511,Z511⟩,⟨(R u94 Z1647 94),(R Z6782 u80 80),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u113 Z2615 113),(R Z7542 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3848⟩,⟨⟨Z894,(R (R Z5072 u15 15) u79 79),Z894,Z894⟩,⟨(R u109 Z1905 109),(R (R Z6981 u24 24) u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2972 u60 60),(R Z7770 u40 40),(R Z2972 u60 60),(R Z2972 u60 60)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4364,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1171 u24 24),(R (R Z5267 u15 15) u79 79),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 Z2297 45),(R Z7301 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3351⟩,⟨⟨Z291,(R (R (R Z4770 u15 15) u72 72) u79 79),Z291,Z291⟩,⟨(R Z1438 u60 60),Z5658,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u113 Z2508 113),(R Z7447 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3642⟩,⟨⟨(R Z564 u79 79),Z4941,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1737,(R Z6806 u24 24),Z1737,Z1737⟩,⟨(R u56 Z2745 56),Z7625,(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3881⟩,⟨⟨Z960,Z5141,Z960,Z960⟩,⟨Z1971,(R Z7078 u80 80),Z1971,Z1971⟩,⟨(R u124 Z3031 124),(R (R Z7807 u40 40) u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩,Z4150⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4486,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1248 u72 72),(R (R Z5301 u15 15) u79 79),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u45 Z2334 45),(R Z7369 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3430⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4802 u72 72),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1460,(R Z6369 u40 40),Z1460,Z1460⟩,⟨(R u49 Z2526 49),(R Z7474 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3712⟩,⟨⟨(R u108 Z595 108),Z4989,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1814 u103 103),(R Z6847 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2787,(R Z7680 u24 24),Z2787,Z2787⟩,(R Z4000 u72 72)⟩,⟨⟨Z1003,(R (R Z5197 u15 15) u79 79),Z1003,Z1003⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z7173 u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u124 (R u108 Z3092 108) 124),(R (R Z4202 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4235 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1034,(R (R Z5226 u15 15) u79 79),Z1034,Z1034⟩,⟨Z2203,(R Z7207 u40 40),Z2203,Z2203⟩,(R (R Z3259 u95 95) u125 125)⟩,⟨⟨Z167,Z4650,Z167,Z167⟩,⟨(R Z1357 u89 89),Z5436,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u45 Z2394 45),(R Z7414 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3528⟩,⟨⟨Z478,(R Z4896 u72 72),Z478,Z478⟩,⟨(R u29 Z1564 29),(R Z6763 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2579 49),(R (R Z7504 u24 24) u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3793⟩,⟨⟨Z790,Z5050,Z790,Z790⟩,⟨(R u108 Z1853 108),(R Z6933 u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2942 u89 89) u125 125),(R Z7740 u64 64),(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4306,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1133,(R (R Z5248 u15 15) u79 79),Z1133,Z1133⟩,⟨(R u108 Z2275 108),(R Z7257 u40 40),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3320⟩,⟨⟨Z249,(R Z4740 u72 72),Z249,Z249⟩,⟨Z1413,Z5593,Z1413,Z1413⟩,⟨(R u108 Z2473 108),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3613⟩,⟨⟨(R Z533 u15 15),(R (R Z4924 u15 15) u79 79),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6787 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u56 Z2647 56),Z7559,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3857⟩,⟨⟨Z908,Z5086,Z908,Z908⟩,⟨Z1943,Z7022,Z1943,Z1943⟩,⟨(R u124 Z2988 124),(R Z7774 u40 40),(R u124 Z2988 124),(R u124 Z2988 124)⟩,Z4118⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4426,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1181,(R (R Z5275 u15 15) u79 79),Z1181,Z1181⟩,⟨(R u45 Z2303 45),(R (R Z7306 u64 64) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3359⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4774 u15 15) u72 72) u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u124 Z1443 124),Z5736,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u113 Z2512 113),(R (R Z7453 u40 40) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3651⟩,⟨⟨Z568,Z4955,Z568,Z568⟩,⟨Z1760,(R Z6823 u24 24),Z1760,Z1760⟩,⟨(R u56 Z2750 56),(R Z7641 u24 24),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3946⟩,⟨⟨Z983,Z5158,Z983,Z983⟩,⟨Z1975,(R Z7087 u40 40),Z1975,Z1975⟩,⟨Z3044,(R (R Z7814 u40 40) u64 64),Z3044,Z3044⟩,Z4162⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4518,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z5312 u15 15) u79 79),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u45 Z2338 45),Z7383,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3454⟩,⟨⟨Z364,(R Z4812 u72 72),Z364,Z364⟩,⟨(R u29 Z1476 29),Z6681,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2531 49),(R Z7480 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3733⟩,⟨⟨Z605,Z4995,Z605,Z605⟩,⟨Z1821,(R Z6858 u40 40),Z1821,Z1821⟩,⟨(R u56 Z2796 56),(R (R Z7687 u24 24) u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R Z4010 u72 72)⟩,⟨⟨(R Z1014 u24 24),(R (R Z5203 u15 15) u79 79),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2145,Z7184,Z2145,Z2145⟩,(R u124 (R u108 Z3097 108) 124),(R (R Z4207 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4248 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,(R (R Z5233 u15 15) u79 79),Z1038,Z1038⟩,⟨(R Z2212 u44 44),(R Z7232 u24 24),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3293⟩,⟨⟨(R Z188 u72 72),Z4668,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1369,Z5455,Z1369,Z1369⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z7419 u80 80),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3536⟩,⟨⟨Z496,Z4906,Z496,Z496⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6771 u40 40),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2590 49),(R (R Z7511 u24 24) u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3800⟩,⟨⟨Z794,(R (R Z5061 u15 15) u79 79),Z794,Z794⟩,⟨(R u108 Z1859 108),(R (R Z6938 u40 40) u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2956,(R Z7746 u40 40),Z2956,Z2956⟩,Z4072⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4326,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1137,(R (R Z5253 u15 15) u79 79),Z1137,Z1137⟩,⟨(R u108 Z2281 108),Z7285,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3326⟩,⟨⟨Z261,(R (R (R Z4751 u15 15) u72 72) u79 79),Z261,Z261⟩,⟨Z1418,Z5607,Z1418,Z1418⟩,⟨(R u49 Z2490 49),(R Z7438 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3618⟩,⟨⟨Z541,(R (R Z4928 u15 15) u79 79),Z541,Z541⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6791 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2674 124),(R Z7575 u24 24),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3873⟩,⟨⟨Z931,Z5122,Z931,Z931⟩,⟨Z1954,(R Z7053 u80 80),Z1954,Z1954⟩,⟨Z3016,Z7789,Z3016,Z3016⟩,Z4126⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4444,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1196 u85 85) u95 95),(R (R Z5280 u15 15) u79 79),(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,⟨(R u109 Z2318 109),(R Z7332 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3397⟩,⟨⟨Z300,(R (R (R Z4779 u15 15) u72 72) u79 79),Z300,Z300⟩,⟨(R u124 Z1449 124),Z5752,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2516 113),(R Z7458 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3677⟩,⟨⟨Z576,Z4964,Z576,Z576⟩,⟨(R u39 Z1770 39),(R Z6831 u40 40),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2777,(R (R Z7659 u24 24) u64 64),Z2777,Z2777⟩,(R Z3980 u72 72)⟩,⟨⟨Z988,Z5176,Z988,Z988⟩,⟨(R u39 Z1996 39),(R Z7144 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z3083 124),(R Z7847 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩,Z4182⟩⟩,⟨⟨⟨Z146,Z4546,Z146,Z146⟩,⟨Z1311,Z5345,Z1311,Z1311⟩,⟨(R u109 Z2358 109),(R Z7400 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3488⟩,⟨⟨(R u1 Z408 1),(R Z4827 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 (R u93 Z1529 93) 94),Z6748,(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,⟨(R u113 Z2552 113),(R (R Z7485 u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3741⟩,⟨⟨(R Z612 u80 80),Z5007,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z6862 u40 40) u64 64),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2831,(R Z7696 u64 64),Z2831,Z2831⟩,(R Z4024 u72 72)⟩,⟨⟨Z1020,(R (R Z5210 u15 15) u79 79),Z1020,Z1020⟩,⟨(R Z2158 u44 44),(R (R Z7190 u24 24) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u45 (R u29 Z3121 29) 45),(R (R Z4215 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4227 u15 15) u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1026,(R (R Z5216 u15 15) u79 79),Z1026,Z1026⟩,⟨(R u108 Z2175 108),(R Z7196 u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z160,Z4584,Z160,Z160⟩,⟨Z1327,Z5411,Z1327,Z1327⟩,⟨(R u109 Z2363 109),(R Z7406 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3498⟩,⟨⟨Z465,(R Z4837 u72 72),Z465,Z465⟩,⟨(R u94 (R u93 Z1534 93) 94),Z6755,(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,⟨(R u113 Z2557 113),Z7490,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3761⟩,⟨⟨(R Z694 u30 30),Z5023,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u108 Z1846 108),(R Z6877 u64 64),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7711 u40 40) u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4262,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R (R Z5238 u15 15) u79 79),Z1095,Z1095⟩,⟨(R u108 Z2224 108),Z7243,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u124 Z3302 124)⟩,⟨⟨(R Z193 u72 72),Z4706,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1396,Z5493,Z1396,Z1396⟩,⟨(R (R Z2459 u40 40) u64 64),(R (R Z7425 u24 24) u80 80),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,Z3566⟩,⟨⟨Z508,Z4915,Z508,Z508⟩,⟨(R (R (R Z1632 u24 24) u30 30) u64 64),(R Z6779 u80 80),(R (R (R Z1632 u24 24) u30 30) u64 64),(R (R (R Z1632 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2612 113),(R Z7531 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5067 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1867,(R Z6947 u24 24),Z1867,Z1867⟩,⟨(R Z2968 u60 60),(R Z7762 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4346,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1165,(R (R Z5262 u15 15) u79 79),Z1165,Z1165⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z7296 u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3337⟩,⟨⟨Z269,(R Z4767 u72 72),Z269,Z269⟩,⟨Z1427,Z5646,Z1427,Z1427⟩,⟨(R u49 Z2505 49),(R (R Z7443 u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3637⟩,⟨⟨(R Z561 u79 79),(R (R Z4936 u15 15) u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1723,(R Z6798 u40 40),Z1723,Z1723⟩,⟨(R (R Z2731 u85 85) u125 125),(R Z7597 u40 40),(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩,Z3878⟩,⟨⟨Z957,Z5132,Z957,Z957⟩,⟨Z1966,(R Z7073 u80 80),Z1966,Z1966⟩,⟨(R u124 Z3026 124),(R Z7804 u40 40),(R u124 Z3026 124),(R u124 Z3026 124)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4465,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1229,(R (R Z5296 u15 15) u79 79),Z1229,Z1229⟩,⟨(R u45 Z2331 45),(R Z7354 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3424⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4792 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u124 Z1457 124),(R Z6329 u80 80),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u49 Z2523 49),(R (R Z7465 u40 40) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3707⟩,⟨⟨(R Z591 u44 44),Z4981,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1789,(R Z6840 u40 40),Z1789,Z1789⟩,⟨(R Z2784 u120 120),(R Z7675 u24 24),(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R Z3990 u72 72)⟩,⟨⟨Z997,Z5192,Z997,Z997⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7158,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u124 Z3089 124),(R (R Z4196 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4232 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1030,(R (R Z5222 u15 15) u79 79),Z1030,Z1030⟩,⟨Z2182,(R Z7200 u80 80),Z2182,Z2182⟩,(R Z3234 u64 64)⟩,⟨⟨Z164,Z4604,Z164,Z164⟩,⟨Z1347,Z5432,Z1347,Z1347⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7411 u24 24) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3506⟩,⟨⟨Z475,(R Z4858 u72 72),Z475,Z475⟩,⟨(R u29 Z1554 29),Z6760,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2576 49),(R Z7501 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3765⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5041,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1850,Z6907,Z1850,Z1850⟩,⟨(R u49 Z2895 49),(R Z7729 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4055 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4286,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1119 u24 24) u30 30),(R (R Z5245 u15 15) u79 79),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R u108 Z2269 108),(R Z7249 u40 40),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3317⟩,⟨⟨(R u65 Z221 65),(R Z4736 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1409 u89 89) u95 95),Z5586,(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,⟨(R u108 Z2467 108),(R (R Z7430 u24 24) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3589⟩,⟨⟨Z512,(R (R Z4921 u15 15) u79 79),Z512,Z512⟩,⟨Z1650,(R Z6783 u80 80),Z1650,Z1650⟩,⟨(R u113 Z2616 113),(R Z7543 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3852⟩,⟨⟨Z904,Z5075,Z904,Z904⟩,⟨(R u109 Z1906 109),(R Z6991 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2973 124),(R Z7771 u40 40),(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4366,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1172 u24 24),(R (R Z5270 u15 15) u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 Z2299 45),(R Z7302 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3352⟩,⟨⟨Z293,(R (R (R Z4771 u15 15) u72 72) u79 79),Z293,Z293⟩,⟨(R Z1439 u60 60),Z5691,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u113 Z2509 113),(R Z7448 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3644⟩,⟨⟨Z565,Z4946,Z565,Z565⟩,⟨Z1749,Z6807,Z1749,Z1749⟩,⟨(R u56 Z2747 56),(R Z7626 u64 64),(R u56 Z2747 56),(R u56 Z2747 56)⟩,Z3884⟩,⟨⟨Z967,Z5143,Z967,Z967⟩,⟨Z1972,(R Z7080 u80 80),Z1972,Z1972⟩,⟨(R u124 Z3032 124),(R Z7809 u40 40),(R u124 Z3032 124),(R u124 Z3032 124)⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4494,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z5302 u15 15) u79 79),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u45 Z2335 45),(R Z7371 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3434⟩,⟨⟨Z354,(R Z4804 u72 72),Z354,Z354⟩,⟨(R u29 Z1473 29),(R Z6371 u40 40),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2528 49),(R Z7477 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3716⟩,⟨⟨Z599,Z4990,Z599,Z599⟩,⟨Z1815,(R Z6848 u40 40),Z1815,Z1815⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R Z7681 u24 24) u64 64),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩,(R Z4002 u72 72)⟩,⟨⟨Z1004,(R (R Z5198 u15 15) u79 79),Z1004,Z1004⟩,⟨(R u45 Z2084 45),Z7177,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 (R u108 Z3094 108) 124),(R (R Z4203 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4236 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1035,(R (R Z5228 u15 15) u79 79),Z1035,Z1035⟩,⟨Z2209,Z7212,Z2209,Z2209⟩,(R (R Z3260 u95 95) u125 125)⟩,⟨⟨Z175,Z4654,Z175,Z175⟩,⟨Z1360,Z5438,Z1360,Z1360⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7415 u40 40) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3531⟩,⟨⟨Z480,(R Z4903 u72 72),Z480,Z480⟩,⟨(R u29 Z1566 29),(R Z6764 u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2586 49),(R Z7506 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3794⟩,⟨⟨Z791,(R (R Z5058 u15 15) u79 79),Z791,Z791⟩,⟨Z1854,(R (R Z6934 u24 24) u80 80),Z1854,Z1854⟩,⟨Z2946,(R Z7742 u40 40),Z2946,Z2946⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4318,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1134,(R (R Z5249 u15 15) u79 79),Z1134,Z1134⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z7264 u64 64),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3323⟩,⟨⟨Z251,(R Z4744 u72 72),Z251,Z251⟩,⟨Z1414,Z5601,Z1414,Z1414⟩,⟨Z2475,(R Z7434 u80 80),Z2475,Z2475⟩,Z3614⟩,⟨⟨(R Z534 u15 15),(R (R Z4925 u15 15) u79 79),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6788 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2652 u60 60),(R Z7560 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3861⟩,⟨⟨Z920,Z5097,Z920,Z920⟩,⟨(R Z1948 u40 40),Z7029,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2991,(R (R Z7775 u40 40) u64 64),Z2991,Z2991⟩,(R (R Z4122 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4430,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1184,(R (R Z5276 u15 15) u79 79),Z1184,Z1184⟩,⟨(R u45 Z2312 45),(R Z7308 u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3372⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4775 u15 15) u72 72) u79 79),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1444,Z5737,Z1444,Z1444⟩,⟨(R u113 Z2513 113),(R Z7455 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3656⟩,⟨⟨Z570,Z4957,Z570,Z570⟩,⟨Z1761,(R (R Z6828 u24 24) u64 64),Z1761,Z1761⟩,⟨Z2752,(R (R Z7642 u24 24) u64 64),Z2752,Z2752⟩,(R Z3974 u72 72)⟩,⟨⟨Z984,Z5160,Z984,Z984⟩,⟨Z1976,(R Z7099 u40 40),Z1976,Z1976⟩,⟨Z3051,Z7835,Z3051,Z3051⟩,Z4164⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4526,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),Z5314,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2339 45),Z7390,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3455⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4817 u72 72),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R u29 Z1483 29) u30 30),Z6683,(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,⟨(R u49 Z2532 49),(R Z7481 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3735⟩,⟨⟨(R u108 Z606 108),Z4996,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1822,(R Z6859 u40 40),Z1822,Z1822⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7688,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,(R Z4012 u72 72)⟩,⟨⟨Z1016,(R (R Z5206 u15 15) u79 79),Z1016,Z1016⟩,⟨Z2146,Z7185,Z2146,Z2146⟩,(R u124 (R u108 Z3098 108) 124),(R (R Z4210 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4250 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1039,(R (R Z5234 u15 15) u79 79),Z1039,Z1039⟩,⟨(R u108 Z2217 108),(R (R Z7237 u24 24) u64 64),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3294⟩,⟨⟨(R Z189 u72 72),Z4670,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1370,Z5457,Z1370,Z1370⟩,⟨Z2435,(R Z7421 u80 80),Z2435,Z2435⟩,Z3538⟩,⟨⟨Z498,Z4908,Z498,Z498⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),Z6774,(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2591 49),(R Z7514 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3823⟩,⟨⟨Z795,(R (R Z5062 u15 15) u79 79),Z795,Z795⟩,⟨(R u108 Z1861 108),(R Z6940 u80 80),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2964,(R (R Z7747 u40 40) u64 64),Z2964,Z2964⟩,Z4078⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4332,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 Z1138 94),(R (R Z5256 u15 15) u79 79),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z7286 u64 64),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3327⟩,⟨⟨Z262,(R Z4755 u72 72),Z262,Z262⟩,⟨Z1419,Z5616,Z1419,Z1419⟩,⟨(R u49 Z2492 49),(R Z7439 u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3619⟩,⟨⟨Z546,(R (R Z4930 u15 15) u79 79),Z546,Z546⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6792 u64 64) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2677 u120 120),(R Z7576 u24 24),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3874⟩,⟨⟨Z932,Z5125,Z932,Z932⟩,⟨Z1957,(R Z7068 u80 80),Z1957,Z1957⟩,⟨Z3018,(R Z7790 u64 64),Z3018,Z3018⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4446,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1198 u85 85) u95 95),(R (R Z5283 u15 15) u79 79),(R (R Z1198 u85 85) u95 95),(R (R Z1198 u85 85) u95 95)⟩,⟨(R u109 Z2319 109),(R Z7341 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3399⟩,⟨⟨(R u39 Z307 39),(R (R (R Z4782 u15 15) u72 72) u79 79),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R u124 Z1452 124),Z5801,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2517 113),(R Z7459 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3679⟩,⟨⟨Z577,Z4965,Z577,Z577⟩,⟨Z1774,Z6833,Z1774,Z1774⟩,⟨Z2779,(R (R Z7661 u24 24) u40 40),Z2779,Z2779⟩,(R (R (R Z3982 u15 15) u72 72) u79 79)⟩,⟨⟨Z989,Z5177,Z989,Z989⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z7146 u40 40),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z7848 u64 64),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩,Z4184⟩⟩,⟨⟨⟨Z147,Z4550,Z147,Z147⟩,⟨Z1316,Z5352,Z1316,Z1316⟩,⟨(R u109 Z2359 109),(R Z7401 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3489⟩,⟨⟨(R u65 Z434 65),(R Z4828 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u93 Z1530 93) 94),(R Z6749 u80 80),(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,⟨(R u113 Z2553 113),(R Z7486 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3756⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5010,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6869,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7697 u40 40),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R Z4026 u72 72)⟩,⟨⟨Z1021,(R (R Z5211 u15 15) u79 79),Z1021,Z1021⟩,⟨(R Z2159 u44 44),(R Z7191 u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3158,(R (R Z4216 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23961 ok23961)
