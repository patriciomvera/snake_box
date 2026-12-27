import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s37983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 6493992582353198022670) (lf 57349)) (node (lf 29140078338053) (lf 12214362166) (lf 9076861042636729712710) (lf 29140078338053)) (node (lf 4362592311) (lf 11677319208) (lf 4362592311) (lf 4362592311)) (node (lf 16980353181) (lf 1130531059349127182) (lf 16980353181) (lf 16980353181))) (node (node (lf 2885804043) (lf 3547567) (lf 8560181044298291658772) (lf 2885804043)) (node (lf 103915728511141) (lf 9371648634557661675544) (lf 103915728511141) (lf 103915728511141)) (node (lf 1630279) (lf 112161729380396) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 936838887815544859) (lf 15638241445) (lf 15638241445))) (node (node (lf 46732801122309) (lf 3416479) (lf 7305793448880598712356) (lf 46732801122309)) (node (lf 8929043885775664726162) (lf 6715326497336932417564) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854107422429315212) (lf 112162266251316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1130537659237564472) (lf 1957999) (lf 1957999))) (node (node (lf 204823) (lf 774706001822973982) (lf 8707746005082144538672) (lf 204823)) (node (lf 35737953542185) (lf 864777994169024542) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116164759) (lf 9371954907919625748556) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248886969) (lf 6051171644292049518604) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1204363) (lf 3490077) (lf 8707655914397899292686) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 1144019866924638272) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17114325175) (lf 1008911876090232872) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 1130500273425743892) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479093899) (lf 3359055) (lf 7674638250666331865110) (lf 112710479093899)) (node (lf 61026184060967) (lf 1008889885857480728) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874311) (lf 7822239238048180518958) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798663) (lf 828753601303609382) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339626117) (lf 89620398538776) (lf 8781587017975575740452) (lf 99516339626117)) (node (lf 134702322573461) (lf 10469310492) (lf 134702322573461) (lf 134702322573461)) (node (lf 663625) (lf 9371810780636921724982) (lf 663625) (lf 663625)) (node (lf 16577880275) (lf 1153059506470518852) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269899) (lf 13087522846) (lf 9445831940813982957616) (lf 1269899)) (node (lf 12416622745) (lf 7822203200455068467230) (lf 12416622745) (lf 12416622745)) (node (lf 6510256153) (lf 138004682096667) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792889672658419772) (lf 7231862344203410636812) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11074117765) (lf 3260711) (lf 9076861011850404134926) (lf 11074117765)) (node (lf 57728185999399) (lf 13691805772) (lf 57728185999399) (lf 57728185999399)) (node (lf 141300197695665) (lf 1135023662652096552) (lf 141300197695665) (lf 141300197695665)) (node (lf 827427) (lf 738675561106538518) (lf 827427) (lf 827427))) (node (node (lf 96217938911371) (lf 3490139) (lf 9076843001849941131286) (lf 96217938911371)) (node (lf 131403384938639) (lf 98966247473176) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044949476249747652) (lf 112161863598126) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621353597059760168) (lf 1153012772662198299) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 30238650327047) (lf 10201096216) (lf 8560081975002093977638) (lf 30238650327047)) (node (lf 34638441930791) (lf 8264952078723155656732) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 8265060184905422045248) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 1130533262801600592) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606218043535) (lf 1335336) (lf 9002947957855609290808) (lf 122606218043535)) (node (lf 1564843) (lf 9371765731446508404766) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 1130512367516958732) (lf 1810635) (lf 1810635)) (node (lf 141304358953199) (lf 8781442889593360089100) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10134610055) (lf 3408183) (lf 7305703368091958116372) (lf 10134610055)) (node (lf 24741897609229) (lf 15033720928) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734412161093) (lf 8264952087519248678956) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 1130534358420930582) (lf 1990819) (lf 1990819))) (node (node (lf 5436219405) (lf 3285391) (lf 7305703376888051138596) (lf 5436219405)) (node (lf 4362477613) (lf 8265060162915189489688) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114947084) (lf 100067638165556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478797) (lf 1130534360165761072) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 100615985488019) (lf 900805692213452828) (lf 9445624769733565399078) (lf 100615985488019)) (node (lf 105015642742935) (lf 109961632350236) (lf 105015642742935) (lf 105015642742935)) (node (lf 990909030104334484) (lf 112163608428616) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783959) (lf 1130534364192292972) (lf 17114783959) (lf 17114783959))) (node (node (lf 4362313753) (lf 954858784151855150) (lf 9002947964452679057476) (lf 4362313753)) (node (lf 8389107765) (lf 123155906297886) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 1130485979371716622) (lf 8389402717) (lf 8389402717)) (node (lf 17249067201) (lf 8707908114877520871436) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 7674584203072756809742) (lf 548871)) (node (lf 88255274414894044026257412) (lf 918839882200670272) (lf 9076861048134287851600) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 918833285130780712) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 1130534357884059662) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624254603) (lf 3260741) (lf 9076843000750429503508) (lf 13624254603)) (node (lf 130304007577741) (lf 6715326495137909162008) (lf 130304007577741) (lf 130304007577741)) (node (lf 118210990497927) (lf 9371900847131911159852) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 1044925283906158628) (lf 16443547845) (lf 16443547845))) (node (node (lf 83418980840616371656237060) (lf 3539325) (lf 8781532974780047196196) (lf 83418980840616371656237060)) (node (lf 31339638464533) (lf 8264852999531353325596) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436399631) (lf 9298113875234985246772) (lf 5436399631) (lf 5436399631)) (node (lf 140203773452463) (lf 891820488761327684) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825410069) (lf 864777994370547742) (lf 7674737344151785357360) (lf 3825410069)) (node (lf 11511056563710617616408) (lf 1144001175226744862) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 999917328870719638) (lf 9371909876321398472788) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140753999036600) (lf 5534689831825006821388) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 1089541) (lf 3440927) (lf 8781478919489890746382) (lf 1089541)) (node (lf 100617059360903) (lf 963880277192015939) (lf 100617059360903) (lf 100617059360903)) (node (lf 9371810785588483047582) (lf 918844280247222312) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 794705) (lf 891797948303196180) (lf 794705) (lf 794705))) (node (node (lf 112711552966797) (lf 3375445) (lf 9076626829067826954262) (lf 112711552966797)) (node (lf 91277957880799342247591950) (lf 7822194189957278826520) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7047028805) (lf 9297978763947629002798) (lf 7047028805) (lf 7047028805)) (node (lf 16577798375) (lf 891803996086911014) (lf 16577798375) (lf 16577798375))) (node (node (lf 6641530511650192507012) (lf 819738699561877528) (lf 8707908128071660404772) (lf 6641530511650192507012)) (node (lf 134702591025301) (lf 7084324429206577840156) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556937) (lf 8265060179407863906358) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 1130531063107223622) (lf 2007157) (lf 2007157))) (node (node (lf 6241361941) (lf 107213926793256) (lf 8707746009480191049784) (lf 6241361941)) (node (lf 499739) (lf 9371729702649489375262) (lf 499739) (lf 499739)) (node (lf 12691792315561036808216) (lf 1130484879725854732) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 141304224719085) (lf 9002749775282748817420) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221798021) (lf 3391789) (lf 7231862348601457147924) (lf 13221798021)) (node (lf 57728186064937) (lf 963886874261880899) (lf 57728186064937) (lf 57728186064937)) (node (lf 1153027620231151792) (lf 1144037459110920232) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925349) (lf 792718756635082774) (lf 1925349) (lf 1925349))) (node (node (lf 95667109314694) (lf 3162467) (lf 9445840933719586553878) (lf 95667109314694)) (node (lf 8781442908838841073806) (lf 100065759117336) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15772246155) (lf 9371900848231422787630) (lf 15772246155) (lf 15772246155)) (node (lf 1621353596925313064) (lf 1130504673351368752) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 84023517546408279848181778) (lf 711654507528044572) (lf 7674674288259443916838) (lf 84023517546408279848181778)) (node (lf 30239992635415) (lf 7527091322972686172188) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820693) (lf 7896161332227578953792) (lf 6241820693) (lf 6241820693)) (node (lf 2023543) (lf 1130537660848177232) (lf 2023543) (lf 2023543))) (node (node (lf 999903581552459918) (lf 878297596391964716) (lf 9003056044246666379320) (lf 999903581552459918)) (node (lf 1466523) (lf 105563719991326) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 1130531059214909452) (lf 1827019) (lf 1827019)) (node (lf 9445881521099733975230) (lf 7674674273965792755724) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13355901063) (lf 3211577) (lf 8781442893991406600212) (lf 13355901063)) (node (lf 59926672416781) (lf 16912449603) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681115941660810297348) (lf 8264961094718503436332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 1153006726825377814) (lf 7852597349) (lf 7852597349))) (node (node (lf 10134659219) (lf 3309941) (lf 8781442902787499622436) (lf 10134659219)) (node (lf 11879694508) (lf 8265096191712208519192) (lf 11879694508) (lf 11879694508)) (node (lf 112713566560397) (lf 7822284277342989189172) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639757) (lf 1130538758212337712) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782210711) (lf 954848888547205148) (lf 9003056034351061729318) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 112160655638556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653250196) (lf 117661166649416) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577650871) (lf 1130538762238869612) (lf 16577650871) (lf 16577650871))) (node (node (lf 532505) (lf 954862087988478004) (lf 9076843027138708570180) (lf 532505)) (node (lf 12953559221) (lf 139648580960286) (lf 12953559221) (lf 12953559221)) (node (lf 8389369933) (lf 1130494775464869902) (lf 8389369933) (lf 8389369933)) (node (lf 141304224555201) (lf 6493920524759159963662) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 9002749776382260445198) (lf 1138821)) (node (lf 810742502000967812) (lf 963875884313002048) (lf 9076897092324469669996) (lf 810742502000967812)) (node (lf 8523341871) (lf 864791188308672552) (lf 8523341871) (lf 8523341871)) (node (lf 1040479) (lf 1130485979774369812) (lf 1040479) (lf 1040479))) (node (node (lf 1155085) (lf 3211591) (lf 7305649325995941199894) (lf 1155085)) (node (lf 6936768500368374268044) (lf 8264852997332330070040) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035937878814244998) (lf 9371954890327439704108) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 1071946881670430756) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626131) (lf 3441023) (lf 7674737337554715590692) (lf 99516339626131)) (node (lf 93091568025198314593337380) (lf 774704900767809564) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920488879407054918) (lf 138550545711156) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139654017663150) (lf 1044942876092203076) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 12416393367) (lf 918821190502998046) (lf 9445624775231123537968) (lf 12416393367)) (node (lf 106115288719541) (lf 7527046288075924013086) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 9372081013107238862932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 9002677717688710758412) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 7674737325460087685134) (lf 2483200005)) (node (lf 1035923583015338118) (lf 1135017065582231619) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 70922862534705) (lf 1135017065582231592) (lf 70922862534705) (lf 70922862534705)) (node (lf 141302345474257) (lf 1044920335634071572) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 918828892453707914) (lf 3178841) (lf 9445615753738217619478) (lf 918828892453707914)) (node (lf 97318524510351) (lf 7527055291976643887128) (lf 97318524510351) (lf 97318524510351)) (node (lf 13490512069) (lf 8265006131814288850990) (lf 13490512069) (lf 13490512069)) (node (lf 16040911047) (lf 1044926383417786406) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822230220957683957892) (lf 918817891968114712) (lf 9003074047650059616292) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 7084333436405832597532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734856) (lf 117659958689846) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724904574675183108148) (lf 1130534361642156102) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 990878240020267148) (lf 109962102112296) (lf 8560181064089500958776) (lf 990878240020267148)) (node (lf 352283) (lf 7822230222052832739358) (lf 352283) (lf 352283)) (node (lf 1549291054011318296) (lf 1130494775330652172) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 9445872513899808129212) (lf 7305658327697637818380) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764852231) (lf 3359023) (lf 8781388850795878055956) (lf 4764852231)) (node (lf 7181017131) (lf 14228676692) (lf 7181017131) (lf 7181017131)) (node (lf 581699) (lf 7084333445201925619756) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 891797948437413910) (lf 1925351) (lf 1925351))) (node (node (lf 122893) (lf 3211625) (lf 7305658340891777351716) (lf 122893)) (node (lf 1450033) (lf 7896071238244798824472) (lf 1450033) (lf 1450033)) (node (lf 42336231399437) (lf 138550143057966) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 1130512369932877872) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615582834835) (lf 783715955829489692) (lf 9002839861568947552294) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 100066027552796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 8265105220901695832128) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086116386390102) (lf 1062977065811017832) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 4362330141) (lf 918841537910636588) (lf 9445831945212029468728) (lf 4362330141)) (node (lf 2056347) (lf 109961766567966) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 1071941932861472780) (lf 2056403) (lf 2056403)) (node (lf 70927023841377) (lf 7305793435686459179020) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 10201645188) (lf 3391803) (lf 7231952420594004721684) (lf 10201645188)) (node (lf 90673421238059478307651596) (lf 17047249022) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 125908377215173) (lf 7896071249239915102252) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 792723704772952100) (lf 7315693637) (lf 7315693637))) (node (node (lf 14161436819) (lf 3277175) (lf 7231952429390097743908) (lf 14161436819)) (node (lf 1466419) (lf 123155503644696) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 9298023803242437673012) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 1130511270958104632) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7896026205551489900690) (lf 1008895937198424092) (lf 7231952435987167510576) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 117658213859356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054855) (lf 8265096220299510841420) (lf 6376054855) (lf 6376054855)) (node (lf 16577896681) (lf 1130538762373087342) (lf 16577896681) (lf 16577896681))) (node (node (lf 303139) (lf 13087703092) (lf 9076870048736472842308) (lf 303139)) (node (lf 12685058221) (lf 900814488306286632) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 1130504671069667342) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 6051207674188580175886) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3326231) (lf 8781397854696597929998) (lf 1138823)) (node (lf 8412526040113556504708) (lf 12885450816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 1008906378532012072) (lf 12953575583) (lf 12953575583)) (node (lf 17114603743) (lf 1130494775867523092) (lf 17114603743) (lf 17114603743))) (node (node (lf 5167620109) (lf 3375437) (lf 9445471638550141501462) (lf 5167620109)) (node (lf 8707709974640019669132) (lf 819738698689347608) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120453701) (lf 7084360467899201519662) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 1153059504323035172) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108525703317) (lf 109962102112323) (lf 9076689887159191650340) (lf 117108525703317)) (node (lf 101716973740197) (lf 918820090991149084) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322920488879407022094) (lf 7896071254737473241142) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7986913395) (lf 1071964473856475204) (lf 7986913395) (lf 7986913395))) (node (node (lf 253979) (lf 1008895937332641822) (lf 9076734929752535203888) (lf 253979)) (node (lf 12953526455) (lf 6715398556030482104350) (lf 12953526455) (lf 12953526455)) (node (lf 6510272585) (lf 138553498501216) (lf 6510272585) (lf 6510272585)) (node (lf 2056427) (lf 8707538819708075819020) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1220741) (lf 3309861) (lf 8560226076996030562318) (lf 1220741)) (node (lf 31338833174565) (lf 963882476215304259) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691389105) (lf 13690830888) (lf 106115691389105) (lf 106115691389105)) (node (lf 140752589668560) (lf 1130534358286712852) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 3154370575) (lf 3342681) (lf 8560226081394077073430) (lf 3154370575)) (node (lf 131403519221903) (lf 6715425574329711493144) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035269) (lf 7896107279136445759534) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 1071947981182058534) (lf 15503777959) (lf 15503777959))) (node (node (lf 30238650343447) (lf 963853888912908312) (lf 6789194543922755797030) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 7084360458003596869660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 139650191573046) (lf 14295916691) (lf 14295916691)) (node (lf 16443662517) (lf 1153059506604736582) (lf 16443662517) (lf 16443662517))) (node (node (lf 1302559) (lf 116561319460904) (lf 9445624779629170049080) (lf 1302559)) (node (lf 1548459) (lf 7084369466302363254814) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 1130504670935449612) (lf 680011) (lf 680011)) (node (lf 115457138711704186634747998) (lf 7305703363693911605260) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1171591) (lf 3391797) (lf 7305658332095684329492) (lf 1171591)) (node (lf 11745452171) (lf 14362001475) (lf 11745452171) (lf 11745452171)) (node (lf 1630403) (lf 7084360466799689891884) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1130531059885998102) (lf 1990891) (lf 1990891))) (node (node (lf 663567) (lf 3342697) (lf 8781397866791225835556) (lf 663567)) (node (lf 3288719401) (lf 9371810764144247308312) (lf 3288719401) (lf 3288719401)) (node (lf 59928551661581) (lf 7379517383576880857140) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 1130531061630828592) (lf 16040943819) (lf 16040943819))) (node (node (lf 118208171548823) (lf 864780749122306076) (lf 9445615762534310641702) (lf 118208171548823)) (node (lf 135802102669479) (lf 7896071240443822080028) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 9371954901322555981888) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783987) (lf 1130537662458789992) (lf 17114783987) (lf 17114783987))) (node (node (lf 6509813785) (lf 11543273516) (lf 9002902928456405270596) (lf 6509813785)) (node (lf 4362575917) (lf 7896161313535881281566) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 1153059502712422412) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067261) (lf 8707754992490189996044) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 13423018118) (lf 3350935) (lf 7305793440084505690132) (lf 13423018118)) (node (lf 130304007577771) (lf 7379400274593406222360) (lf 130304007577771) (lf 130304007577771)) (node (lf 7822338331541218279556) (lf 9371810775139363586092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 882795697320525860) (lf 6778560549) (lf 6778560549))) (node (node (lf 29139004497941) (lf 3187075) (lf 8707691955289546227748) (lf 29139004497941)) (node (lf 16308936883) (lf 711654505716105244) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132676) (lf 8265042163909842763828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 1130531062167699512) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1253401) (lf 1134996726765027356) (lf 9445561724836340236336) (lf 1253401)) (node (lf 31339772813337) (lf 774706000279437342) (lf 31339772813337) (lf 31339772813337)) (node (lf 7986667543) (lf 8265105227498765598796) (lf 7986667543) (lf 7986667543)) (node (lf 16577798329) (lf 1153059509691744372) (lf 16577798329) (lf 16577798329))) (node (node (lf 1400995) (lf 900819985864613942) (lf 8707908146763358076998) (lf 1400995)) (node (lf 16980091053) (lf 11543085096) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 1130512367651176462) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 8781325797102559870990) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 6789140487533087719438) (lf 155653)) (node (lf 55528894341157) (lf 13087719478) (lf 9076870049835984470086) (lf 55528894341157)) (node (lf 4362592303) (lf 819754091852234792) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 1062934733740933134) (lf 1826911) (lf 1826911))) (node (node (lf 5033287691) (lf 3178821) (lf 8560226080294565445652) (lf 5033287691)) (node (lf 97318390243469) (lf 711652306692849688) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839069255) (lf 9371864818334892130348) (lf 5839069255) (lf 5839069255)) (node (lf 16443613413) (lf 936838892849070116) (lf 16443613413) (lf 16443613413))) (node (node (lf 83418980732527781374738436) (lf 3441021) (lf 7674728330355460833316) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 7084261378811794538524) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898083468) (lf 7896161325630509187124) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735147) (lf 1130538758749208632) (lf 8523735147) (lf 8523735147))) (node (node (lf 3825410071) (lf 878296495940796446) (lf 8781532981377116962864) (lf 3825410071)) (node (lf 35737953542169) (lf 918821190502776862) (lf 35737953542169) (lf 35737953542169)) (node (lf 122609976533143) (lf 138552156323916) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753999134952) (lf 6493893502061884063756) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1335435) (lf 3522845) (lf 8781442890692871716878) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 918844286085726280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819226783) (lf 12885426216) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 1130504671472320532) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 3408207) (lf 9076590800270807924758) (lf 95118293049477)) (node (lf 61026184060943) (lf 10200875032) (lf 61026184060943) (lf 61026184060943)) (node (lf 7047028807) (lf 7896026214343152943150) (lf 7047028807) (lf 7047028807)) (node (lf 7986798631) (lf 1130504672680280102) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108525670533) (lf 107212584583192) (lf 9002947946860493013028) (lf 117108525670533)) (node (lf 103916265447573) (lf 1144000075715117084) (lf 103916265447573) (lf 103916265447573)) (node (lf 794705) (lf 7896107283534492270646) (lf 794705) (lf 794705)) (node (lf 16577880243) (lf 936857584546742342) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286173) (lf 1134996726899245086) (lf 7305793459875714990136) (lf 1286173)) (node (lf 12953526425) (lf 7895990176750040891422) (lf 12953526425) (lf 12953526425)) (node (lf 5704851481) (lf 698136016963354636) (lf 5704851481) (lf 5704851481)) (node (lf 114852675792889672658288700) (lf 7674584201973245181964) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221601413) (lf 3309863) (lf 9445408587055846572052) (lf 13221601413)) (node (lf 31339370061861) (lf 1135019264605519939) (lf 31339370061861) (lf 31339370061861)) (node (lf 869299194305118384) (lf 14362001448) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 942183) (lf 1130493676490096662) (lf 942183) (lf 942183))) (node (node (lf 96217938911367) (lf 3539291) (lf 9445777883324803252246) (lf 96217938911367)) (node (lf 131404458745999) (lf 7084369463003828371480) (lf 131404458745999) (lf 131404458745999)) (node (lf 630859) (lf 8265096203806836424750) (lf 630859) (lf 630859)) (node (lf 13282128667113555558440) (lf 1153012774474874918) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 47832447049751) (lf 13087473688) (lf 8707655927592038826022) (lf 47832447049751)) (node (lf 31339772698647) (lf 98966515908636) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704933445) (lf 112163071557696) (lf 5704933445) (lf 5704933445)) (node (lf 16443547829) (lf 1071971070926241872) (lf 16443547829) (lf 16443547829))) (node (node (lf 855771350710796430) (lf 1597480) (lf 9445669815625443835960) (lf 855771350710796430)) (node (lf 1564827) (lf 7527136360068471586846) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 936833944040112140) (lf 2056413) (lf 2056413)) (node (lf 140204310388959) (lf 9445525676248111906828) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 7674638249566820237332) (lf 11208351879)) (node (lf 59926403964965) (lf 15033172035) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681115943860034904130) (lf 98967589650476) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 1130537656955863062) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 663601) (lf 3482023) (lf 7674638258362913259556) (lf 663601)) (node (lf 4362477609) (lf 112160387203096) (lf 4362477609) (lf 4362477609)) (node (lf 100344827939107644646129676) (lf 9297978767246163886132) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792233005) (lf 1098975076504469552) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171532435) (lf 918820090991370268) (lf 8560226090190170095654) (lf 118208171532435)) (node (lf 135802505322647) (lf 7822338307344378200092) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098999269653364884) (lf 7896161336625625464904) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783927) (lf 1099008061853302892) (lf 17114783927) (lf 17114783927))) (node (node (lf 532509) (lf 11677491246) (lf 9076734940747651481668) (lf 532509)) (node (lf 4094009373) (lf 9298167906335885885470) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 738675560569667598) (lf 6241820749) (lf 6241820749)) (node (lf 141304358772929) (lf 9076861010750892507148) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 286739) (lf 3408145) (lf 8560027918612425900046) (lf 286739)) (node (lf 99517413499013) (lf 918841539252813888) (lf 9445795929609149972560) (lf 99517413499013)) (node (lf 4228309023) (lf 954862082686615592) (lf 4228309023) (lf 4228309023)) (node (lf 778327) (lf 1107970730014720014) (lf 778327) (lf 778327))) (node (node (lf 11476787339) (lf 3293509) (lf 9003074038853966594068) (lf 11476787339)) (node (lf 103915460010125) (lf 7084261376612771282968) (lf 103915460010125) (lf 103915460010125)) (node (lf 127008023044231) (lf 117659287601196) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547813) (lf 1130531060825522212) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321931657363) (lf 3359103) (lf 9002893903664964468772) (lf 86321931657363)) (node (lf 64325255864357) (lf 86871887822876) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449747471) (lf 117659824472116) (lf 7449747471) (lf 7449747471)) (node (lf 139654017663206) (lf 1130512371275055172) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 466969) (lf 878307491057238046) (lf 8560181059691454447664) (lf 466969)) (node (lf 11511025036863824265240) (lf 6420241643651337650206) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1108007568553951382) (lf 123159530176596) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753864818872) (lf 7305577262904345001996) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 7305793436785970806798) (lf 1409392645)) (node (lf 127005875364007) (lf 13422362659) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 954873077803057192) (lf 1581121) (lf 1581121)) (node (lf 1056865) (lf 1130512368053829652) (lf 1056865) (lf 1056865))) (node (node (lf 774704907278172292) (lf 3424597) (lf 9445561710542689075222) (lf 774704907278172292)) (node (lf 91277957943850287122169870) (lf 8264916047727113371672) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7047094345) (lf 7379562416274619760686) (lf 7047094345) (lf 7047094345)) (node (lf 15638257863) (lf 1130512369261789222) (lf 15638257863) (lf 15638257863))) (node (node (lf 7822122132367603810436) (lf 864774695835664408) (lf 8781695104366632828964) (lf 7822122132367603810436)) (node (lf 103915996881045) (lf 7527046286976412385308) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027423944) (lf 112162400469046) (lf 14027423944) (lf 14027423944)) (node (lf 68727329415221) (lf 1062958374113345606) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 85837127663780156267462668) (lf 95668450738216) (lf 9002893914660080746552) (lf 85837127663780156267462668)) (node (lf 1007677) (lf 7084360459103108497438) (lf 1007677) (lf 1007677)) (node (lf 1549291054145634328) (lf 738675560435449868) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9445872513900345131228) (lf 9445471633052583362572) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1105927) (lf 3440941) (lf 7305649324896429572116) (lf 1105927)) (node (lf 1400875) (lf 963886881576763476) (lf 1400875) (lf 1400875)) (node (lf 1153027620231119024) (lf 16912449576) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990885) (lf 1130500273559961622) (lf 1990885) (lf 1990885))) (node (node (lf 95668115988618) (lf 3195235) (lf 6494001601647080685604) (lf 95668115988618)) (node (lf 8781505959783715651726) (lf 7379562404179991855128) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1053954476615417994) (lf 117659421818926) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257865) (lf 882802294390292528) (lf 15638257865) (lf 15638257865))) (node (node (lf 84023517546404981246148614) (lf 878288799225069596) (lf 8560118003799113007142) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 7822239228152575868956) (lf 34638307581975) (lf 34638307581975)) (node (lf 7852433477) (lf 8265096213702441074752) (lf 7852433477) (lf 7852433477)) (node (lf 69826975260727) (lf 1130538760359821392) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8191210140077751713934) (lf 864785690951942188) (lf 9003074058645175894072) (lf 8191210140077751713934)) (node (lf 2056371) (lf 9298023791147809767454) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 1062934733606715404) (lf 2056415) (lf 2056415)) (node (lf 9445881521099197104318) (lf 8707691942095406694412) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13356032135) (lf 3277113) (lf 9002803822876323872788) (lf 13356032135)) (node (lf 59926403915789) (lf 16913031292) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681115943859833552900) (lf 100067101294636) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 1153059503383511062) (lf 7047258181) (lf 7047258181))) (node (node (lf 12013707411) (lf 3162487) (lf 9002803831672416895012) (lf 12013707411)) (node (lf 105564995961004) (lf 116558433779736) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306155323589) (lf 7896071253637961613364) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639725) (lf 1153018270220419099) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782145159) (lf 954870333855924252) (lf 9003074048749571244070) (lf 118209782145159)) (node (lf 9076653869361651925142) (lf 7896161312436369653788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 123158724870216) (lf 1761367) (lf 1761367)) (node (lf 135805995245751) (lf 1153059509154873452) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 794649) (lf 963869282075697204) (lf 9003074065242245660740) (lf 794649)) (node (lf 12953559213) (lf 9372080983420424912926) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 792718756098211854) (lf 6241755165) (lf 6241755165)) (node (lf 17248821441) (lf 6789068429939049660430) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 9076536752677232869390) (lf 1204357)) (node (lf 1026919682631049378) (lf 963875879145463872) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8523341855) (lf 900819985864507432) (lf 8523341855) (lf 8523341855)) (node (lf 778271) (lf 738675560972320788) (lf 778271) (lf 778271))) (node (node (lf 24740957888523) (lf 3260743) (lf 7674584207470803320854) (lf 24740957888523)) (node (lf 8707709976289488486564) (lf 86871619387416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8486466154191170060422) (lf 138550008840236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 1130534359360454692) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108525670547) (lf 3473791) (lf 8560181053094384680996) (lf 117108525670547)) (node (lf 93091568025198314593337364) (lf 810733698323644444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322848423588385046542) (lf 139650057355316) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139654017630382) (lf 1130531062973005892) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 12416393365) (lf 918841536971112478) (lf 8560226095687728234544) (lf 12416393365)) (node (lf 101717107974297) (lf 8264916051025648255006) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510272597) (lf 123159664394326) (lf 6510272597) (lf 6510272597)) (node (lf 2072827) (lf 6493929530858903093260) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 8560181040999756775438) (lf 4630683653)) (node (lf 1035927981061849222) (lf 1144024264971190339) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8657575993) (lf 1144024264971190312) (lf 8657575993) (lf 8657575993)) (node (lf 1153045214564942032) (lf 1130531059751780372) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7527046286980775231620) (lf 3211609) (lf 7674737329858134196246) (lf 7527046286980775231620)) (node (lf 97318524477583) (lf 7822203197156533583896) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035271) (lf 105564793733166) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 1130531060959739942) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230220957885309060) (lf 954852741401444376) (lf 9076861023945032040484) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 7895990175650529263644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 9371909859828724056118) (lf 5839167571) (lf 5839167571)) (node (lf 13724936101521842143284) (lf 1130537660177088582) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 990895282651873428) (lf 109964249595944) (lf 8707755016679445807160) (lf 990895282651873428)) (node (lf 94905178124558540946620442) (lf 98966650126366) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761939) (lf 792718755963994124) (lf 761939) (lf 761939)) (node (lf 9335178535360133824700) (lf 8707610877302113878028) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617434119) (lf 3457327) (lf 6494001592850987663380) (lf 2617434119)) (node (lf 11745468587) (lf 1135023667417153620) (lf 11745468587) (lf 11745468587)) (node (lf 614467) (lf 7527055302971760164908) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1130512368188047382) (lf 1990887) (lf 1990887))) (node (node (lf 3288457229) (lf 3228009) (lf 7674593222366639472676) (lf 3288457229)) (node (lf 35737416622125) (lf 8265006119719660945432) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162629) (lf 139649654702126) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 936845489918836784) (lf 16040960235) (lf 16040960235))) (node (node (lf 118207768879251) (lf 810737553593761820) (lf 7305793449980110340134) (lf 118207768879251)) (node (lf 101717107957911) (lf 7379562406379015110684) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726246480931749908) (lf 117660629778496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13798732086116386258998) (lf 1130533264412213352) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 6509813789) (lf 954857684640227372) (lf 7674737355146901635140) (lf 6509813789)) (node (lf 9224227824150015983770) (lf 8265060166213724373022) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 1130534357749841932) (lf 1728667) (lf 1728667)) (node (lf 70927023841345) (lf 8560172032700990390284) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 109961364422788) (lf 3473723) (lf 7305739396888977145876) (lf 109961364422788)) (node (lf 90673421238059478307602444) (lf 1144052852273938499) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 117111478853765) (lf 8265006130714777223212) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 1130500274499485732) (lf 7315693605) (lf 7315693605))) (node (node (lf 7748434236364146507923) (lf 3309943) (lf 7305739405685070168100) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 9371954879332323426328) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 9371810779537410097204) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 1130512370469748792) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7896026202252887867526) (lf 10940022812) (lf 7305739412282139934768) (lf 7896026202252887867526)) (node (lf 1515577) (lf 123155772080156) (lf 1515577) (lf 1515577)) (node (lf 6376054807) (lf 116561923440716) (lf 6376054807) (lf 6376054807)) (node (lf 16577896633) (lf 1153059509289091182) (lf 16577896633) (lf 16577896633))) (node (node (lf 319523) (lf 1144013269854871604) (lf 8560226107782356140102) (lf 319523)) (node (lf 12685058205) (lf 918828887084204072) (lf 12685058205) (lf 12685058205)) (node (lf 16980386013) (lf 882790748645785614) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 6789077437138304417806) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3375389) (lf 7231916388498450808846) (lf 1204359)) (node (lf 1368103) (lf 13087801408) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 12214255656) (lf 17114341567) (lf 17114341567)) (node (lf 15101321375) (lf 792714901499109396) (lf 15101321375) (lf 15101321375))) (node (node (lf 5167751181) (lf 3391821) (lf 7305658333195195957270) (lf 5167751181)) (node (lf 8707709976289488437388) (lf 864774695634141208) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 4899528773) (lf 8264952088618760306734) (lf 4899528773) (lf 4899528773)) (node (lf 7986864231) (lf 792724797103849499) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516071190661) (lf 734172511369134104) (lf 9445624768634053771300) (lf 99516071190661)) (node (lf 101716973740181) (lf 954848888546983964) (lf 101716973740181) (lf 101716973740181)) (node (lf 1712209) (lf 8265006136212335362102) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 1130534361507938372) (lf 16577896691) (lf 16577896691))) (node (node (lf 1286299) (lf 1008913529518686238) (lf 8707908134668730171440) (lf 1286299)) (node (lf 12416639129) (lf 7084333437505344225310) (lf 12416639129) (lf 12416639129)) (node (lf 6510272537) (lf 139653010145376) (lf 6510272537) (lf 6510272537)) (node (lf 2072701) (lf 9076473701182937939980) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1351813) (lf 3326245) (lf 8707800029585975410702) (lf 1351813)) (node (lf 57727112241189) (lf 1008918479804039244) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197744817) (lf 963886874261880872) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589652176) (lf 1130537656821645332) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 253967) (lf 3359067) (lf 9076734915458884042774) (lf 253967)) (node (lf 96218744414351) (lf 7084360455804573614104) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027399365) (lf 109962840309806) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266164902) (lf 1130534359494672422) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 47830836387863) (lf 1008895936929988632) (lf 7231916401692590342182) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 7527082315773431414812) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 109964048269376) (lf 16309215443) (lf 16309215443)) (node (lf 16980549861) (lf 1044949473161969744) (lf 16980549861) (lf 16980549861))) (node (node (lf 2080563215) (lf 117653515862051) (lf 8560226100085774745656) (lf 2080563215)) (node (lf 1548443) (lf 7896026205547059920926) (lf 1548443) (lf 1548443)) (node (lf 104576584825608356753915930) (lf 882790748511567884) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457138711704186634616894) (lf 7674638245168773726220) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1237127) (lf 3424565) (lf 8560036929110215540756) (lf 1237127)) (node (lf 15772016811) (lf 14362894422) (lf 15772016811) (lf 15772016811)) (node (lf 1663171) (lf 7379508371979579588652) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1062934734277804054) (lf 1925315) (lf 1925315))) (node (node (lf 5436219407) (lf 3195245) (lf 9002758795676143108132) (lf 5436219407)) (node (lf 4362477615) (lf 7822320290746845429784) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114947140) (lf 7822239241346715402292) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 1062946279485440048) (lf 16040943787) (lf 16040943787))) (node (node (lf 100615582834823) (lf 864776894858919964) (lf 7674737338654227218470) (lf 100615582834823)) (node (lf 135802102669463) (lf 105563585773596) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 138551351017536) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 1130538761970434152) (lf 16577880279) (lf 16577880279))) (node (node (lf 532511) (lf 13087637548) (lf 9076689904751377694788) (lf 532511)) (node (lf 8389140541) (lf 116558836432926) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 698139315632504846) (lf 1810525) (lf 1810525)) (node (lf 141304359002337) (lf 9076689873965052117004) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13423018116) (lf 3375425) (lf 7674728321559367811092) (lf 13423018116)) (node (lf 95119232770189) (lf 7526974227183351070744) (lf 95119232770189) (lf 95119232770189)) (node (lf 8412634141899923931268) (lf 7527172396562072010796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 1130511269615927332) (lf 15906709733) (lf 15906709733))) (node (node (lf 46731190542357) (lf 3219847) (lf 8781478931584518651940) (lf 46731190542357)) (node (lf 12282388627) (lf 6346391615862070296604) (lf 12282388627) (lf 12282388627)) (node (lf 8117504253868195217548) (lf 109963242962996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930401964) (lf 1062950677531951160) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 31337759301653) (lf 1134992876326379548) (lf 7305793455477668479024) (lf 31337759301653)) (node (lf 35737953558569) (lf 783713199668396062) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426781003799) (lf 117661435084876) (lf 65426781003799) (lf 65426781003799)) (node (lf 17248985321) (lf 1153059509825962102) (lf 17248985321) (lf 17248985321))) (node (node (lf 1466531) (lf 918834384642531382) (lf 8781695123058330501190) (lf 1466531)) (node (lf 16980091037) (lf 819750793317302312) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 936833944174329870) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 9002686725987477143566) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 7231862345302922264590) (lf 286725)) (node (lf 88255274378863047984037892) (lf 900825483422752832) (lf 8707908152260916215888) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 864790088797028392) (lf 4362592287) (lf 4362592287)) (node (lf 794719) (lf 1130533258372415502) (lf 794719) (lf 794719))) (node (node (lf 9597722763) (lf 3195205) (lf 8707800032884510294036) (lf 9597722763)) (node (lf 130304007577765) (lf 6420178589958019465240) (lf 130304007577765) (lf 130304007577765)) (node (lf 98531217821732469624815622) (lf 8265096202707324796972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 936838890701586468) (lf 15906676933) (lf 15906676933))) (node (node (lf 83418980840616371656237074) (lf 3473789) (lf 8560172045895129923620) (lf 83418980840616371656237074)) (node (lf 31339638579237) (lf 7526983236581629083676) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436432455) (lf 8265096207105371308084) (lf 5436432455) (lf 5436432455)) (node (lf 8523735087) (lf 1153059505665212472) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410069) (lf 810734798842003486) (lf 9076680886557006659632) (lf 3825410069)) (node (lf 31339638497305) (lf 954849988058611742) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116066455) (lf 139651667968076) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999134904) (lf 7674485122781442850828) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 1335443) (lf 3359007) (lf 7305739393590442262542) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 918844280247222339) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114325167) (lf 1135012667535654952) (lf 17114325167) (lf 17114325167)) (node (lf 794719) (lf 882786895388696596) (lf 794719) (lf 794719))) (node (node (lf 112710479093893) (lf 3457359) (lf 7305739397988488773654) (lf 112710479093893)) (node (lf 61026049777679) (lf 7084324427007554584600) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436416069) (lf 8264961095818015064110) (lf 5436416069) (lf 5436416069)) (node (lf 6912794663) (lf 882796796832153638) (lf 6912794663) (lf 6912794663))) (node (node (lf 117110136348821) (lf 774702703288090648) (lf 9076734923155465437220) (lf 117110136348821)) (node (lf 101716973625493) (lf 6420241642551826022428) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 109963377180726) (lf 5436448841) (lf 5436448841)) (node (lf 16309182643) (lf 1130517868967493702) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946329101) (lf 1144001175226966046) (lf 7674728341350577111096) (lf 1946329101)) (node (lf 864792845495992472) (lf 8264925058224903012382) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510157849) (lf 1130481581190922252) (lf 6510157849) (lf 6510157849)) (node (lf 114852675792889672121417788) (lf 8560027917512914272268) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074183301) (lf 3326247) (lf 6493992585651732906004) (lf 11074183301)) (node (lf 57727649128485) (lf 1144026463994478659) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602264933595545776) (lf 1144031961552699432) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 106994141370981130044981282) (lf 747682760361295894) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 783713206178758790) (lf 3318163) (lf 9076861016248450646038) (lf 783713206178758790)) (node (lf 7010555477762724118670) (lf 7822239225953552613400) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772262603) (lf 116559910174766) (lf 15772262603) (lf 15772262603)) (node (lf 13282128667113555558440) (lf 1153059504457252902) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 84022336846697872777953286) (lf 1143997876692082712) (lf 7231952430489609371686) (lf 84022336846697872777953286)) (node (lf 65424767508519) (lf 9297969746852769595420) (lf 65424767508519) (lf 65424767508519)) (node (lf 5704933397) (lf 9298077853035035983936) (lf 5704933397) (lf 5704933397)) (node (lf 16443416757) (lf 1130534362313244752) (lf 16443416757) (lf 16443416757))) (node (node (lf 999886538786652302) (lf 783720904101576748) (lf 8707908139066776682552) (lf 999886538786652302)) (node (lf 2056383) (lf 7822284265248361283614) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 1130517865075179532) (lf 1810587) (lf 1810587)) (node (lf 9445881521099734106334) (lf 7231952416195958210572) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13355835527) (lf 3473719) (lf 8560081965106489327636) (lf 13355835527)) (node (lf 26941055082509) (lf 15033983072) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926090784102505085681668) (lf 9297969755648862617644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1107970730551590934) (lf 1876069) (lf 1876069))) (node (node (lf 1225023082331226124) (lf 3195253) (lf 8560081973902582349860) (lf 1225023082331226124)) (node (lf 106114751783085) (lf 9298077831044803428376) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114897932) (lf 7379562419573154644020) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429788191944845590572) (lf 1130537658700693552) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 100615985488007) (lf 918841536836894748) (lf 8707800042780114944038) (lf 100615985488007)) (node (lf 135801968320663) (lf 7896125283639350624284) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098995421161226388) (lf 116561655005256) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781975) (lf 1130537662727225452) (lf 16577781975) (lf 16577781975))) (node (node (lf 794653) (lf 864790095440904244) (lf 9445669822222513602628) (lf 794653)) (node (lf 8389107757) (lf 9371954882630858309662) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 1130493675953225742) (lf 8389369941) (lf 8389369941)) (node (lf 17249050849) (lf 5534689832924518449166) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 8707601871202370748430) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 954868685058244672) (lf 9076861061328427384936) (lf 125906229502117)) (node (lf 8523341879) (lf 1008905279020367912) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 1130538755930636302) (lf 8523604055) (lf 8523604055))) (node (node (lf 13624270987) (lf 3342661) (lf 9076861015148939018260) (lf 13624270987)) (node (lf 130304812884133) (lf 7526983234382605828120) (lf 130304812884133) (lf 130304812884133)) (node (lf 1035945575462789314) (lf 123156845821996) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 1062939682415673380) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190675) (lf 3383707) (lf 9076680879959936892964) (lf 99516071190675)) (node (lf 64325255864341) (lf 9297870667660967264284) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449698375) (lf 123157382692916) (lf 7449698375) (lf 7449698375)) (node (lf 1144045712696983726) (lf 936856485035114564) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10268893333) (lf 900809546275553310) (lf 9002902917461288992816) (lf 10268893333)) (node (lf 11511056563710617518104) (lf 6641602572536254922782) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1108003719927611542) (lf 138552693194836) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056315) (lf 7674512144379207122956) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 8560172033800502018062) (lf 2483134469)) (node (lf 819750800901554310) (lf 13422362691) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8657575999) (lf 963880277192015912) (lf 8657575999) (lf 8657575999)) (node (lf 8657838161) (lf 936833944576983060) (lf 8657838161) (lf 8657838161))) (node (node (lf 918820095354028164) (lf 3408215) (lf 7305793441184017317910) (lf 918820095354028164)) (node (lf 91277957943850287122137102) (lf 94568200896536) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912455614661) (lf 7527136368864564609070) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 936839992360697894) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822230220957885309074) (lf 900809545872900120) (lf 9003056033251550101540) (lf 7822230220957885309074)) (node (lf 134702859460773) (lf 7895981168451274506268) (lf 134702859460773) (lf 134702859460773)) (node (lf 15034097868) (lf 9298077847537477845046) (lf 15034097868) (lf 15034097868)) (node (lf 68727329169461) (lf 1130533262130511942) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 103914386137229) (lf 100066497314856) (lf 9445615772429915291704) (lf 103914386137229)) (node (lf 516139) (lf 7379508364282998194206) (lf 516139) (lf 516139)) (node (lf 1549285556453179416) (lf 1130493675819008012) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 9445872513900345131196) (lf 6494001588452941152268) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1543626759) (lf 3457325) (lf 7674584206371291693076) (lf 1543626759)) (node (lf 3154485291) (lf 14228414548) (lf 3154485291) (lf 3154485291)) (node (lf 1153027620096901296) (lf 17046683688) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876163) (lf 1130504671606538262) (lf 1876163) (lf 1876163))) (node (node (lf 95668115988614) (lf 3309923) (lf 6789149506826970382372) (lf 95668115988614)) (node (lf 8781505959783715618958) (lf 7527136356769936703512) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679437) (lf 123156980039726) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 1130511270421233712) (lf 15638241481) (lf 15638241481))) (node (node (lf 84023517546408279848181766) (lf 89620666974236) (lf 8707691956389057855526) (lf 84023517546408279848181766)) (node (lf 65424633159703) (lf 7896026204447548293148) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704818709) (lf 116561118134336) (lf 5704818709) (lf 5704818709)) (node (lf 69826975162423) (lf 1153035862406725659) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 2080612377) (lf 900814494413422636) (lf 9076861034940148318264) (lf 2080612377)) (node (lf 1400987) (lf 9371810767442782191646) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 1130533258238197772) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 9002839847275296391180) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13490135175) (lf 3326265) (lf 9076590799171296296980) (lf 13490135175)) (node (lf 90671650296583557193433100) (lf 17046986878) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111747322053) (lf 9297978762848117375020) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 747687708499165220) (lf 7047258149) (lf 7047258149))) (node (node (lf 12013723795) (lf 3211639) (lf 9076590807967389319204) (lf 12013723795)) (node (lf 12886352046) (lf 8265105198911463276568) (lf 12886352046) (lf 12886352046)) (node (lf 114912724033677) (lf 8265006135112823734324) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 1153018272033013808) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6715326495144419672198) (lf 963856087936163868) (lf 9076861025044543668262) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 116558702215196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839151175) (lf 138551887888456) (lf 5839151175) (lf 5839151175)) (node (lf 9372058511608756486326) (lf 1130537662861443182) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6510092313) (lf 12080930868) (lf 9076861041537218084932) (lf 6510092313)) (node (lf 12953559197) (lf 783720896249823272) (lf 12953559197) (lf 12953559197)) (node (lf 8389369885) (lf 1130500273023090702) (lf 8389369885) (lf 8389369885)) (node (lf 1157564759124213952) (lf 7305577264003856629774) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1335429) (lf 3162391) (lf 6789149494732342476814) (lf 1335429)) (node (lf 1026915284114751620) (lf 12885426211) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575607) (lf 918834384642424872) (lf 12953575607) (lf 12953575607)) (node (lf 8523603999) (lf 1130493676355878932) (lf 8523603999) (lf 8523603999))) (node (node (lf 42334217674763) (lf 3293511) (lf 8781388851895389683734) (lf 42334217674763)) (node (lf 8707655931444491223180) (lf 9371657641756916432920) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1035945575395639430) (lf 139649520484396) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 1130537657895387172) (lf 7986815079) (lf 7986815079))) (node (node (lf 86321931657349) (lf 3506559) (lf 8781541981979301953572) (lf 86321931657349)) (node (lf 93091568025196665124454420) (lf 819740897712603164) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12322920481182422974478) (lf 9372080995515052818484) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1144045712696983726) (lf 1062957274601717828) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 101165338640532) (lf 954849988058832926) (lf 8707800048277673082928) (lf 101165338640532)) (node (lf 12416639157) (lf 94568603549726) (lf 12416639157) (lf 12416639157)) (node (lf 5839167561) (lf 138552827412566) (lf 5839167561) (lf 5839167561)) (node (lf 2089211) (lf 6789077436038792790028) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 8781541969884674048014) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 954875276826345539) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8657575985) (lf 954875276826345512) (lf 8657575985) (lf 8657575985)) (node (lf 123709958095056) (lf 1062934734143586324) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 918828892453707908) (lf 3277145) (lf 8560181045397803286550) (lf 918828892453707908)) (node (lf 131403519221927) (lf 8264925054926368129048) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027399367) (lf 9298023799943902789678) (lf 14027399367) (lf 14027399367)) (node (lf 16577781959) (lf 1062940781927301158) (lf 16577781959) (lf 16577781959))) (node (node (lf 1237015) (lf 954846689523949592) (lf 9445795905419894161444) (lf 1237015)) (node (lf 9002857885867424759956) (lf 8264925057125391384604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 123157516910646) (lf 14430150867) (lf 14430150867)) (node (lf 16980549875) (lf 1107994370387132486) (lf 16980549875) (lf 16980549875))) (node (node (lf 990895282651873420) (lf 112161125400616) (lf 9002902921859335503928) (lf 990895282651873420)) (node (lf 1564861) (lf 9297969747952281223198) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 1130500272888872972) (lf 761931) (lf 761931)) (node (lf 2089087) (lf 6789194529629104635916) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764917767) (lf 3522863) (lf 6789149498030877360148) (lf 4764917767)) (node (lf 11611234443) (lf 1144030862041055299) (lf 11611234443) (lf 11611234443)) (node (lf 680003) (lf 8264925065921484406828) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1130517865746268182) (lf 1892547) (lf 1892547))) (node (node (lf 5435940877) (lf 3260777) (lf 8560036937906308562980) (lf 5435940877)) (node (lf 3288719405) (lf 105563317338136) (lf 3288719405) (lf 3288719405)) (node (lf 44535388872717) (lf 9372080992216517935150) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 1130517867491098672) (lf 15906726091) (lf 15906726091))) (node (node (lf 87421443301511) (lf 819744752848519196) (lf 8560172046994641551398) (lf 87421443301511)) (node (lf 105015777091735) (lf 7527136358968959959068) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470319301) (lf 123158187999296) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798700558169410289718) (lf 1071984265065775208) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 253977) (lf 963864884029186092) (lf 8560181070686570725444) (lf 253977)) (node (lf 1548349) (lf 112160789856286) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 1130537656284774412) (lf 2056395) (lf 2056395)) (node (lf 70927023611969) (lf 8707745985290935238668) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13422870660) (lf 3506491) (lf 7674674278363839266836) (lf 13422870660)) (node (lf 97318390292645) (lf 5829873772398985314328) (lf 97318390292645) (lf 97318390292645)) (node (lf 125908377247941) (lf 105564659515436) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 828752501791981604) (lf 7852564549) (lf 7852564549))) (node (node (lf 1220629) (lf 3342711) (lf 7674674287159932289060) (lf 1220629)) (node (lf 12282405043) (lf 138548666662936) (lf 12282405043) (lf 12282405043)) (node (lf 121509793800333) (lf 7822320306140008218676) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930598604) (lf 936849887965347896) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7896026205551489900678) (lf 10469531676) (lf 7674674293757002055728) (lf 7896026205551489900678)) (node (lf 35737953558581) (lf 138548935098396) (lf 35737953558581) (lf 35737953558581)) (node (lf 7986667591) (lf 9298113888429124780108) (lf 7986667591) (lf 7986667591)) (node (lf 17249001705) (lf 1130538762775740532) (lf 17249001705) (lf 17249001705))) (node (node (lf 1351843) (lf 864791194952532022) (lf 9002947965552190685254) (lf 1351843)) (node (lf 16980091061) (lf 954857684640038952) (lf 16980091061) (lf 16980091061)) (node (lf 15101304989) (lf 1130511268139532302) (lf 15101304989) (lf 15101304989)) (node (lf 3219847) (lf 7305586271203111387150) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 3391773) (lf 7674638246268285353998) (lf 1335431)) (node (lf 30239724216359) (lf 1135012670153392192) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292335) (lf 918839882200645672) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 792718756500865044) (lf 17114587351) (lf 17114587351))) (node (node (lf 42334217805837) (lf 3457357) (lf 9445480645749396258838) (lf 42334217805837)) (node (lf 1433647) (lf 918817891967893528) (lf 1433647) (lf 1433647)) (node (lf 57729259987013) (lf 98967723868206) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 792724804284579878) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108257235077) (lf 702645109250031640) (lf 8560226089090658467876) (lf 117108257235077)) (node (lf 99517816152213) (lf 963856087935942684) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223437) (lf 105565330604086) (lf 6510223437) (lf 6510223437)) (node (lf 16443662547) (lf 1130537660042870852) (lf 16443662547) (lf 16443662547))) (node (node (lf 1302683) (lf 10940039198) (lf 9003056039848619868208) (lf 1302683)) (node (lf 106115288703129) (lf 7379481342685233922078) (lf 106115288703129) (lf 106115288703129)) (node (lf 5839069209) (lf 9372081019704308629600) (lf 5839069209) (lf 5839069209)) (node (lf 70926889558125) (lf 6493992581253686394892) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1613957) (lf 3162407) (lf 8707908115977032499214) (lf 1613957)) (node (lf 31339370061863) (lf 13691543628) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115557171377) (lf 1008922871206674472) (lf 106115557171377) (lf 106115557171377)) (node (lf 843877) (lf 1130538756333289492) (lf 843877) (lf 843877))) (node (node (lf 385039) (lf 3391835) (lf 9445669796933746163734) (lf 385039)) (node (lf 131403384971407) (lf 7822230218754297856024) (lf 131403384971407) (lf 131403384971407)) (node (lf 15638012101) (lf 7822338317239982850094) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 1130537658029604902) (lf 1908841) (lf 1908841))) (node (node (lf 47832447000599) (lf 1008913529116033048) (lf 7305703377987562766374) (lf 47832447000599)) (node (lf 1499191) (lf 7822230220953321111580) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 9298059838636526469184) (lf 14430134419) (lf 14430134419)) (node (lf 16980549845) (lf 1130531063778312272) (lf 16980549845) (lf 16980549845))) (node (node (lf 86441664369572064459407374) (lf 117660831105064) (lf 8707800052675719594040) (lf 86441664369572064459407374)) (node (lf 2056381) (lf 8264961087021922041886) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 1130511268005314572) (lf 1827037) (lf 1827037)) (node (lf 115457138711704186097745982) (lf 8560081960708442816524) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1368199) (lf 3522869) (lf 6789194534027151147028) (lf 1368199)) (node (lf 8633859947400709554314) (lf 1135024762163740739) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728707) (lf 7527082324569524437036) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1130533258909286422) (lf 1925283) (lf 1925283))) (node (node (lf 401421) (lf 3244397) (lf 6789194542823244169252) (lf 401421)) (node (lf 35737416605737) (lf 109961363914776) (lf 35737416605737) (lf 35737416605737)) (node (lf 100344237589254090412032012) (lf 7896026217641687826484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 1130533260654116912) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118207768879239) (lf 878307490923020316) (lf 8560181054193896308774) (lf 118207768879239)) (node (lf 100617327796375) (lf 9371810766343270563868) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 139650862661696) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 1153059508886437992) (lf 16577880247) (lf 16577880247))) (node (node (lf 794655) (lf 1144008871808360492) (lf 9445624786226239815748) (lf 794655)) (node (lf 4094074925) (lf 9371900839435329765406) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 1130484879860072462) (lf 6510321749) (lf 6510321749)) (node (lf 141304359002305) (lf 8560226075896518934540) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1138699) (lf 3408193) (lf 8560172037099036901396) (lf 1138699)) (node (lf 130303739125925) (lf 8264843990133075312664) (lf 130303739125925) (lf 130303739125925)) (node (lf 8412670170696942895236) (lf 109962706092076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 891802896575283236) (lf 16443580645) (lf 16443580645))) (node (node (lf 46732801155093) (lf 3375485) (lf 9002839860469435924516) (lf 46732801155093)) (node (lf 16308953267) (lf 6420178592157042720796) (lf 16308953267) (lf 16308953267)) (node (lf 8707800064226900869260) (lf 7822338320538517733428) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298226494919463764140) (lf 1130533261190987832) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1677910037) (lf 1144000075715338268) (lf 7674728336952530599984) (lf 1677910037)) (node (lf 35737953558553) (lf 810734797835272222) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426780905495) (lf 123158993305676) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248985273) (lf 5460875833932270125068) (lf 17248985273) (lf 17248985273))) (node (node (lf 1351717) (lf 954863182198366262) (lf 9003056051943247773766) (lf 1351717)) (node (lf 9298023808193998979228) (lf 864786790262095912) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980353229) (lf 1130517865209397262) (lf 16980353229) (lf 16980353229)) (node (lf 3318163) (lf 9076473702282449567758) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 7305649321597894688782) (lf 155655)) (node (lf 88255274414891845003001860) (lf 918839888039215168) (lf 9003056057440805912656) (lf 88255274414891845003001860)) (node (lf 8523358271) (lf 900818886352863272) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 1071941932995690510) (lf 8523620447) (lf 8523620447))) (node (node (lf 11476770955) (lf 3227973) (lf 9445669795834234535956) (lf 11476770955)) (node (lf 103915728511117) (lf 6641539518842936737816) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023060679) (lf 116559775957036) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 1130517866685792292) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840614172431630340) (lf 3506557) (lf 8707745998485074772004) (lf 83418980840614172431630340)) (node (lf 33538930286629) (lf 7822131141761518780444) (lf 33538930286629) (lf 33538930286629)) (node (lf 7449747527) (lf 116560312827956) (lf 7449747527) (lf 7449747527)) (node (lf 140203773485231) (lf 891820483057057819) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 204821) (lf 864780749256523806) (lf 9445615768031868780592) (lf 204821)) (node (lf 35737953443865) (lf 10603528222) (lf 35737953443865) (lf 35737953443865)) (node (lf 1108007568553951430) (lf 117661971955796) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135256306679992) (lf 8781289767206029213708) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 8560117990604973473806) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 954873077803057219) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114325151) (lf 1144019866924613672) (lf 17114325151) (lf 17114325151)) (node (lf 8657838161) (lf 1130511268542185492) (lf 8657838161) (lf 8657838161))) (node (node (lf 112711552835717) (lf 3539279) (lf 8781478923887937257494) (lf 112711552835717)) (node (lf 91277957943850287122169894) (lf 7527046284777389129752) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729796874309) (lf 100067235512366) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 1130511269750145062) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136283269) (lf 783709902542848024) (lf 9445669804630327558180) (lf 117110136283269)) (node (lf 134702591025317) (lf 6641602571436743295004) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223437) (lf 7822338321638029361206) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056519836713138) (lf 1044943975603830854) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 4093878293) (lf 94568939094056) (lf 8560172056890246201400) (lf 4093878293)) (node (lf 499755) (lf 95668115193886) (lf 499755) (lf 499755)) (node (lf 1549291054145634376) (lf 698139315498287116) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 114852565098911132447113276) (lf 8781388846397831544844) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221666949) (lf 3375405) (lf 6789140490831622602772) (lf 13221666949)) (node (lf 57728185999397) (lf 963886874261880867) (lf 57728185999397) (lf 57728185999397)) (node (lf 1153027620231151800) (lf 15033172008) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 1130494776001740822) (lf 1892581) (lf 1892581))) (node (node (lf 86871016292486) (lf 3514795) (lf 9445831926520331796502) (lf 86871016292486)) (node (lf 8781505959783715651750) (lf 8264961083723387158552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980235) (lf 9298113871936450363438) (lf 13758980235) (lf 13758980235)) (node (lf 1621353597059530792) (lf 828759098861748272) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 84023517438318590189256710) (lf 734173611149213724) (lf 7305739406784581795878) (lf 84023517438318590189256710)) (node (lf 65424767508503) (lf 7084369465202851627036) (lf 65424767508503) (lf 65424767508503)) (node (lf 6241820741) (lf 9371864829330008408128) (lf 6241820741) (lf 6241820741)) (node (lf 9298262528114529304756) (lf 1098992668690514000) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 999903581552459926) (lf 783720897659125804) (lf 8781695115361749106744) (lf 999903581552459926)) (node (lf 1466539) (lf 8265006123018195828766) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 1044920335097200652) (lf 1827027) (lf 1827027)) (node (lf 9445881521099734106302) (lf 7305739392490930634764) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11208417415) (lf 3178809) (lf 8707655917696434176020) (lf 11208417415)) (node (lf 59926672416805) (lf 16912769148) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681079912863791333380) (lf 7822239236948668891180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 1130538756467507222) (lf 7315726437) (lf 7315726437))) (node (node (lf 1543675923) (lf 3277173) (lf 8707655926492527198244) (lf 1543675923)) (node (lf 105564995961004) (lf 7896161310237346398232) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912724082885) (lf 7527136372163099492404) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429720636300764741676) (lf 1107982275759226928) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118208171532423) (lf 954852741669879836) (lf 8707908129171172032550) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 8265060165114212745244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 8265105225299742343240) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 1108015261108060268) (lf 16577781943) (lf 16577781943))) (node (node (lf 6510092317) (lf 864790088998453300) (lf 8707908145663846449220) (lf 6510092317)) (node (lf 8389107741) (lf 138549069316126) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 747682759824424974) (lf 6241820701) (lf 6241820701)) (node (lf 17249050817) (lf 6051198666989325418510) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 8781388847497343172622) (lf 1106053)) (node (lf 125905692565637) (lf 954868679756505152) (lf 9076870070726705397868) (lf 125905692565637)) (node (lf 4228243487) (lf 12080021544) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 1153059502846640142) (lf 6376054815) (lf 6376054815))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 6493992586751244533782) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 7822131139562495524888) (lf 130303739076749) (lf 130303739076749)) (node (lf 963880284776317062) (lf 9298167914032467279916) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074085041038983332) (lf 1130533259848810532) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117108257235091) (lf 3408255) (lf 9445615761434799013924) (lf 117108257235091)) (node (lf 64324987297813) (lf 9371657643955939688476) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449665551) (lf 9371954894725486215220) (lf 7449665551) (lf 7449665551)) (node (lf 131407344877742) (lf 1130517868833275972) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 101715094462613) (lf 900806791725080606) (lf 9076689893756261417008) (lf 101715094462613)) (node (lf 11511056563710483300376) (lf 7084324430306089467934) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1108007568553853078) (lf 139652204838996) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1024123) (lf 8707529812508821061644) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 8781532962685419290638) (lf 4630618117)) (node (lf 1035927981531652258) (lf 13423370312) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4362543153) (lf 13422362664) (lf 4362543153) (lf 4362543153)) (node (lf 141302345490641) (lf 1130517865612050452) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 918828891447050372) (lf 3424599) (lf 8560172038198548529174) (lf 918828891447050372)) (node (lf 97318524510375) (lf 7084333434206809341976) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595147973) (lf 7822284274044454305838) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 1130517866820010022) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822230218758660702340) (lf 900803493190197272) (lf 9076843009546522525732) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 94568469331996) (lf 134702322458773) (lf 134702322458773)) (node (lf 15034097864) (lf 116560447045686) (lf 15034097864) (lf 15034097864)) (node (lf 13724936101522781667380) (lf 1071965573368102982) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 846763051944411276) (lf 107215269134376) (lf 7674737348549831868472) (lf 846763051944411276)) (node (lf 417835) (lf 7527082316872943042590) (lf 417835) (lf 417835)) (node (lf 1549291054145536024) (lf 747682759690207244) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 9445872513900345000124) (lf 6789149493632830849036) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2617368583) (lf 3506477) (lf 8560027921910960783380) (lf 2617368583)) (node (lf 3020251147) (lf 14227767363) (lf 3020251147) (lf 3020251147)) (node (lf 565315) (lf 6641611587432091074604) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1130511268676403222) (lf 1876131) (lf 1876131))) (node (node (lf 783713206178758790) (lf 3178857) (lf 7231871364596804927524) (lf 783713206178758790)) (node (lf 8781505959233624260750) (lf 7822284261949826400280) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551710789) (lf 9371954891426951331886) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108541542600) (lf 891809493645049904) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 87421443301523) (lf 107212853018652) (lf 8781478932684030279718) (lf 87421443301523)) (node (lf 93696104730989123407855654) (lf 8264961085922410414108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852433429) (lf 9371900858127027437632) (lf 7852433429) (lf 7852433429)) (node (lf 69826975031351) (lf 1153059507275825232) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 253981) (lf 918828892922937388) (lf 9445795916415010439224) (lf 253981)) (node (lf 2056363) (lf 7896107270340352737310) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 1071933684510318604) (lf 1728715) (lf 1728715)) (node (lf 2105473) (lf 9445561705045130936332) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13490135173) (lf 3359035) (lf 9445525680646158417940) (lf 13490135173)) (node (lf 90673421184014633310388236) (lf 17046683715) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 125907840344261) (lf 7822284272944942678060) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 1130494776941264932) (lf 7852630117) (lf 7852630117))) (node (node (lf 14161207443) (lf 3252619) (lf 9445525689442251440164) (lf 14161207443)) (node (lf 12886352044) (lf 117657945423896) (lf 12886352044) (lf 12886352044)) (node (lf 121510062301325) (lf 105565196386356) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127590605) (lf 1153059505128341552) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7895918115861830975622) (lf 963877533110681628) (lf 9445795906519405789222) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 9298113862040845713436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839151127) (lf 139651399532616) (lf 5839151127) (lf 5839151127)) (node (lf 17249001717) (lf 1108016360619688046) (lf 17249001717) (lf 17249001717))) (node (node (lf 794689) (lf 12080144436) (lf 9445795923012080205892) (lf 794689)) (node (lf 16980123837) (lf 864785690750451752) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 828747553117241358) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 8781316789903305113614) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 7305658328797149446158) (lf 1597573)) (node (lf 1026919682161262724) (lf 12886237248) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575599) (lf 963870381587218472) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 747682760227078164) (lf 15101321431) (lf 15101321431))) (node (node (lf 3020136461) (lf 3342663) (lf 9076536757075279380502) (lf 3020136461)) (node (lf 8707709976289488486540) (lf 810731499300388888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1646665) (lf 9372080991117006307372) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 1130538757407031332) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516339658901) (lf 3539327) (lf 9002902910864219226148) (lf 99516339658901)) (node (lf 93091568025198314593222676) (lf 864776894657396764) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12322920488879407054862) (lf 7527136373262611120182) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1990771) (lf 1130533261996294212) (lf 1990771) (lf 1990771))) (node (node (lf 237595) (lf 963857187447791646) (lf 8781587024572645507120) (lf 237595)) (node (lf 106115288719513) (lf 9371720695450234617886) (lf 106115288719513) (lf 106115288719513)) (node (lf 5839167513) (lf 139652339056726) (lf 5839167513) (lf 5839167513)) (node (lf 2056435) (lf 7305586270103599759372) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1155205) (lf 3260709) (lf 9076689875064563744782) (lf 1155205)) (node (lf 26940786663461) (lf 954875284275494988) (lf 26940786663461) (lf 26940786663461)) (node (lf 96718788228421268288241712) (lf 1008918473160097832) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140752589668572) (lf 1130533258775068692) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1171471) (lf 3293529) (lf 9445624760937472376854) (lf 1171471)) (node (lf 131404458762415) (lf 95667712540696) (lf 131404458762415) (lf 131404458762415)) (node (lf 15638012103) (lf 9371810776238875213870) (lf 15638012103) (lf 15638012103)) (node (lf 16577781927) (lf 1130533259983028262) (lf 16577781927) (lf 16577781927))) (node (node (lf 17044108140563) (lf 954870333587488792) (lf 9076870031144286797860) (lf 17044108140563)) (node (lf 9002839869819446395028) (lf 95667980976156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 138550679928886) (lf 16309199059) (lf 16309199059)) (node (lf 16443662549) (lf 1130538759688732742) (lf 16443662549) (lf 16443662549))) (node (node (lf 8117414155484147122316) (lf 112163272884264) (lf 9076689898154307928120) (lf 8117414155484147122316)) (node (lf 1548467) (lf 9371756724247253647390) (lf 1548467) (lf 1548467)) (node (lf 761883) (lf 828747552983023628) (lf 761883) (lf 761883)) (node (lf 70927023792239) (lf 7231916387398939181068) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4765048839) (lf 3375413) (lf 7231871355800711905300) (lf 4765048839)) (node (lf 15772000427) (lf 14362632278) (lf 15772000427) (lf 15772000427)) (node (lf 1614019) (lf 95669054717996) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 1044920335768289302) (lf 1892515) (lf 1892515))) (node (node (lf 401423) (lf 3309929) (lf 8707610890496253411364) (lf 401423)) (node (lf 35737416622121) (lf 9298023787849274884120) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928820162573) (lf 7084369478396991160372) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 1044931880975925296) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985504407) (lf 819740898585133084) (lf 9002893904764476096550) (lf 100615985504407)) (node (lf 101717107859607) (lf 7822284264148849655836) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 9298167925027583557696) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798732086115580952630) (lf 1130534363923857512) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 4362330137) (lf 11544059948) (lf 8707755023276515573828) (lf 4362330137)) (node (lf 4362575925) (lf 9371864810638310735902) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 1130538755796418572) (lf 1663131) (lf 1663131)) (node (lf 70926889394241) (lf 8560181039900245147660) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 109961364422788) (lf 3522875) (lf 8560117993903508357140) (lf 109961364422788)) (node (lf 97318390292621) (lf 7084252369413516525592) (lf 97318390292621) (lf 97318390292621)) (node (lf 117111747289221) (lf 9298023798844391161900) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 1130504672546062372) (lf 7852564517) (lf 7852564517))) (node (node (lf 46732801122323) (lf 3449251) (lf 8560118002699601379364) (lf 46732801122323)) (node (lf 12148170899) (lf 139648178307096) (lf 12148170899) (lf 12148170899)) (node (lf 130305886822541) (lf 7896107282434980642868) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598572) (lf 1130517868027969592) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7896026205551422750854) (lf 13087506460) (lf 8560118009296671146032) (lf 7896026205551422750854)) (node (lf 31339772813353) (lf 139648446742556) (lf 31339772813353) (lf 31339772813353)) (node (lf 5839052823) (lf 9371900864724097204300) (lf 5839052823) (lf 5839052823)) (node (lf 17249001657) (lf 1153055653616320539) (lf 17249001657) (lf 17249001657))) (node (node (lf 1368227) (lf 900819991971561526) (lf 9076734941847163109446) (lf 1368227)) (node (lf 12684992669) (lf 963864884028997672) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 891797947900542990) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 8707538820807587446798) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597575) (lf 3440925) (lf 8560081961807954444302) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1144019869408149568) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292319) (lf 954868679756480552) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 792714906532446228) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049483) (lf 3490125) (lf 7305703369191469744150) (lf 95118293049483)) (node (lf 26941189316623) (lf 954846689523728408) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436416071) (lf 7084369475098456277038) (lf 5436416071) (lf 5436416071)) (node (lf 7449927719) (lf 1130500274633703462) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136316053) (lf 711652308504789016) (lf 8707800041680603316260) (lf 117110136316053)) (node (lf 134702322573477) (lf 1008892084880736284) (lf 134702322573477) (lf 134702322573477)) (node (lf 663629) (lf 9298023804341949300790) (lf 663629) (lf 663629)) (node (lf 16443662515) (lf 1130538759554515012) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269907) (lf 10603749406) (lf 9076861030542101807152) (lf 1269907)) (node (lf 12953526453) (lf 7527055295275178770462) (lf 12953526453) (lf 12953526453)) (node (lf 6510256201) (lf 139654889193596) (lf 6510256201) (lf 6510256201)) (node (lf 114852675792889672658419804) (lf 6789140486433576091660) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 8781695092272004923406) (lf 10000375941)) (node (lf 57727649128487) (lf 13690830915) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197728433) (lf 14227767336) (lf 141300197728433) (lf 141300197728433)) (node (lf 942181) (lf 1153059503249293332) (lf 942181) (lf 942181))) (node (node (lf 3154370575) (lf 3473755) (lf 8707908120375079010326) (lf 3154370575)) (node (lf 105015105872015) (lf 8264952076524132401176) (lf 105015105872015) (lf 105015105872015)) (node (lf 15638077641) (lf 8265060175009817395246) (lf 15638077641) (lf 15638077641)) (node (lf 1621353597059760200) (lf 1130538757541249062) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 30238650327059) (lf 10939990040) (lf 7674638259462424887334) (lf 30238650327059)) (node (lf 31339772796967) (lf 7896017197248293535772) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929188018558074372242) (lf 7822338327135587500096) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549813) (lf 1062963871671484496) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014031999119) (lf 327715) (lf 8781587028970692018232) (lf 105014031999119)) (node (lf 1564851) (lf 100066161770526) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 891797947766325260) (lf 1810643) (lf 1810643)) (node (lf 115457101795695841518534718) (lf 8707655913298387664908) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1630343) (lf 3359031) (lf 7231916391796985692180) (lf 1630343)) (node (lf 1417261) (lf 1144031961552699459) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 7822230229749414133804) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1071941933532561430) (lf 1990851) (lf 1990851))) (node (node (lf 663565) (lf 3309933) (lf 7231916400593078714404) (lf 663565)) (node (lf 3288703017) (lf 7822338305145354944536) (lf 3288703017) (lf 3288703017)) (node (lf 100344827885064449117683724) (lf 8264961099116549947444) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 1071953478740197424) (lf 1941613) (lf 1941613))) (node (node (lf 118209782161559) (lf 900809546141335580) (lf 9002902911963730853926) (lf 118209782161559)) (node (lf 135801968418967) (lf 7896107269240841109532) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364932) (lf 9372081002112122585152) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783975) (lf 1071986464089030764) (lf 17114783975) (lf 17114783975))) (node (node (lf 237593) (lf 864786796906020910) (lf 8560226106682844512324) (lf 237593)) (node (lf 4094074909) (lf 117658348077086) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 698140415144149006) (lf 6510321741) (lf 6510321741)) (node (lf 17249067233) (lf 8707800028486463782924) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1006739467) (lf 3522881) (lf 9076680871163843870740) (lf 1006739467)) (node (lf 130303739125901) (lf 85772107743256) (lf 130303739125901) (lf 130303739125901)) (node (lf 8412670172895966150788) (lf 7822338316140471222316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 1130512369127571492) (lf 15638241477) (lf 15638241477))) (node (node (lf 46732801187861) (lf 3391869) (lf 9445561718239270469668) (lf 46732801187861)) (node (lf 16308920467) (lf 6641539521041959993372) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898132620) (lf 8265060178308352278580) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413527748780) (lf 1130534360702631992) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3825410071) (lf 107212987236382) (lf 8560172052492199690288) (lf 3825410071)) (node (lf 31339772715033) (lf 819741997224230942) (lf 31339772715033) (lf 31339772715033)) (node (lf 103367511432038389123694614) (lf 9298167931624653324364) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443580601) (lf 5534662810227242549260) (lf 16443580601) (lf 16443580601))) (node (node (lf 29140078370853) (lf 12215148598) (lf 9076843028238220197958) (lf 29140078370853)) (node (lf 1564735) (lf 1008901980485435432) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 1044920335231418382) (lf 14832738461) (lf 14832738461)) (node (lf 3326211) (lf 6125057700878335901710) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p37983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48aa80ec7e70ded3eee28f8d7c840b07c4016826b04093e16074812e90771b140f8826b005a20ea7c1cf831f763e1406e901ca6f702140645379810a03129bbc085015d4dd60748085004d4dce2e583d2a48f067492385d8a6b7044c9ad5371a6de2bc40ee8a92a6df07540f58be0a6db1adc11a536b8fd618e297dd2fb03be29fc0e78a9289cb105c2725369a6d22b540ea8bc8a6d307a40ed8a92a6cf032412a808505314d9622b85ef0be211fa9b1cd5526c307a4578535f83de29f60f58ad48c7729d453e46398c7616f431c48778766220443b535d86a22c26488886391ee218a548c4570d1211fc2fd855d242529f65848a7d039e2a42584c1d503be2c229adc5fb24252a2e9ad935d03de0774545535da6b62a440ed8ad2a6b707540f581e9178d4d660ef81e916b506d60cd81b4a6af07bc9aac1eb03ca29da9a9c61b0c693eee06b80d11f754d4604280aca69f06840cd80aca69b2244472c8fb11c94d2e04280c69f07036406f80e31f054d260fc8255004d4d1e1a28224a68b105c2215343853a1c3a9a0c01d0cc54cfe03e80c8a67b114402b848491cf20dc47088e6a6770bd41e9533983ee1acc33153378d864cd611193338e26233a998c01b0042031a997c25305894cb678083091c754cae48188ab91ee22aa994cb6d039e2f6a993c03d08f94c9633187970e421762991d31525f54c865b981cf17c14c7e0f8927d04114c76201843688cf113c233531b91f2223a98cc5c50bae13ea609c34518254c5e0f88204a62b078c0ef8ad48f431e3c3d0479f8f1e1e7a988c79726214c4e227866b094e119a988c71d0bb14c3e184866d0062081a986c66b09521b12985c38b107a23e4433530981d204aa983c1c7084e108c38840b58c42109c3e540b18162004405a5233883e48ca982c5f708da13ea981c41b0f2a1d643f087c8a6030f9437187a4838f06740e345b58c324c02272c25305ca0b2a26fc4df0b6a1392980c7950fc64bfe20d87caa5fb200c41452fb94fe07545854a7583d607940ee8a74a5f335546cd87d31b311ec62fe87b082671e4c3d787b10e361a0c331412d825a004c099444d83ea00ec3458327042d112e22683b5089501ee03d800f00f11fd602d80788db300343fa87f289971b6426552bb80d24be292dc2e524b50026004800125754be622c858525ef1ad424a52f5884a1f32979c6810d9d4bc63368204a5df07dc1ab8232902710843e347fd8ffa204a2acc5550ab21762976c6ad04654bae0fb86ad04611fe634986c68fe3219c43587f10ff223ac46a92e98eaa18fc36252e78e8a1e1a972c2f506d14b8e4198868a5c323e446752df8ff222d42d652d1800e0004968838aa563066c95852dd81d205ca3e6c7950f994b6e470886aa5b316bc96bc6230a594b5622b81f50092009a969c5350bb14b46083880f10d113ce34284f308fd4b3e96686c490bb001c000885c901f23ec40748e98ffa23a2703ce091c0e1762966c83311a14b2e346804908f54b26462888a90bb041c42e85aca58f22cc419c8fb10654b161ba8a96a58712cc960c6ab25594afe07583d2907723641028801900220ea95ec1a1011d4aee2d6927908d14ae604c809b165d4ade46a92b591c222d2959c08d018d4ac62ec83bd036d4abe22c848ea55b116424852ab8d621ae416352a788b24a9a914c31f0d161c7c3a3482b8a26201441548a5a4522292954c6d30e154a9e35c8490a54b1adc11952a381d205b2950c5290c6920862fa8820a53f0fdc0d9529d8246044c013529b821e047401341b38bf606ca94cc5f70ac14a5e22c8494a52b116435c8494a503066c940529383ee1ae411a529187da1122947c5f10a5213ea946c3eb088d4a2e1f78448a51317ec08c8568a4ff066c93f48a1921a228293bc88911df238440848dd91de237242ed277101d2026404885ca50f1e4c3d8528591f62212941c6b9046522be46e88ef110d201640288a4909324044244803900622ba936c19b24d94a062ff927f87da06d293ec88b118a20e293dc5ad24f3221493bc8fb116548562ff9214a4eb216c47b881ea42f191490b8882a4db180493647c78f2a1f1a939c6c524e3221447d88d0a4df06740d080c6a4db0fec0da526b8da61bda934c85b11ee240a933c6af0e15499612982c6a4c7194c32c870aa4c3191c324870a900f201c483525f824e11dc2b4525d921623f292dc3eb088549661ce921aa4af030407480c3004d49561e382cea4a702940da525183f207ec1e9524f84a60a5a926c3b9059d48d63c79234a497016403a8011018d48de2009236903b240440e5249a47e10da0e4c0c30391491e07781c690b3240442c524588b611742ec40a7814e082c14c524385ea490612983f107a548fe47f887ca47b0fcc91dc117242548e60da81b107e604ba91bc2f306a148d62f687a2a46706740ab81c6a4631a2423e522f90621c4e47c883c8e231c4432887128197032c00c80cca45b245c21b887f901221fa42ac80910a923263f888c90c8948ae91287bca453238c489522785564896489885391c6214a428c90d10a1488e0748026a44306740e4521f8a6a158a47fc90111fd20964868824a43b2454416c8c71059242e486890aa4370fa4221521987e20a4a90bc8f9119148560cd80a910430fdc0da4807900e20820d9c19b023206ca909c19b0365) (ReplayFast.packedGroup 6 0x2242ec546380ca4a5aa30c66b0d261b0aa2bc66927294ffe35b93fe8dab1b542ec5455a4e24e52a29c0e702fa052a437c19310dd4f4624b92aca23b11640348585092523b6029817a919717dc2b14079a7a244743558079092e206622c805f0921002e34d86d10eaa23b447a88fb10f2232c40c86450016052aa23c6a70d9d4f46888945300b2402488e93d1288e444246dc8fb11b5514e8888079092e126c8819451807a01d29e8c6a727a1511e88e80790936440c24b9446a89f062c1c654478cfe1b3aa20c6750aa21cc29e7c2690ce21364a0e486f807201da191c90d10de0eca03cc07900be01e4025911d22224f3c02d805d2126434c35287790efe4494891857727ce1c641a68322a843039c0be854d0066041a9f2c13d09094f3e8888451009643d402d805d00b2424c869900906861a940c18577090a224c4708817037605329ddc6590e1d4bb62be8347277534161a193ee80f34474a2f80788ad349dca1b4079a23a444422880790ad201c40098d0527da4f3c86980570d4a121444888fb110a515c3bf91229a0b447403c856900e200e48269111212601540be94208ad3444488e80790322424c02a8179284101e688890f51a0a4bb4849807900e212f401c9103209a06249f2856921a54c9e06e8fa2a5db015403c807125da12f401c9103209a060c2bb94449a0b43d48888179288212f48819327031a41342a693e521a6514489287750ee2449c31c9123066e1594315830d1a094f9622881f70d5a08cc19e8365224a1a842ba9454a64f4444a2084bd220605e487a909300aa15dc97686cb264e1a8434e912522421dd49f286a521a54f96893862b0c724444849857721ea07dc119943d27ca112c87184311aa14c9e2288485111e511c47c912511621dc499385aca5db0cf41a192eca88305e487a94412126063403a80371f46037406890e320125064869944f28a551060bc805500ea005401e803922064134a2090d30aee1ab4119833d2889517e22c86ab096e1242a2ec1f72505516e3b4836ca8b3063403b5457805200f49e59102a5db434c0fb92ec8ad3440c87a904d0a9a515c892877122460cdc1868abd0acb15942df8568a8af1a942288575068a51562a680330b5a22cc45b88fb118a221447984690c7e1d52a29d4512249508e02b9422a8a31a9402b8575068a511c9f3544fa09a43d43ba8771224e18e489183370c560c3467c5447912a223c46288f911e622c43aa940f0e32511aa26d44528974134a24c03900e1511e891877b224d5116073854d029616b4a21c81910f222e2a20d0f506861a9402a84510aee121444988e1102e052c073904d287f00e403a543d8ed21632a1dc0392873061c82653cf8ad615d49e78172a86f00bc073854d034a040aa1ac45708f950ce9ef8484a86317ec0d8542f8c921c3aa16c3c7058950ae20a8367076e110aa14c0330a9a039c234814b284f220ca12c8f910291906320863d28270d0c112540788ae010ca094323912a501c3aa431b86460c6c1e95423a7ce4f7c9a354218ef244943c0912727ce15d444788f91162503a9a3c1f3268d4fe61a2834327f24492a0fc8850a9a23ec45985b0a83b1b4437352178da2485aa0dc29d03724de2a0cc2b325d5505e32a8657004d505614e80c8a7bf4f7c44a541389ee11eaa08c4f509d21762a07c62b0b5d09e6158827901160972a06c7590cc5502e19e8232895f12bc36744958ad61252a04c8fb11961912a03c8c511e550160fb823291d323a444548eb91f223aaa01c769092902ce01080b2a68f1a8c9a354018da61be29ffc35904654ff6369870ea5bb063c96e53fb885e0e329fcc58521254fde3e08710a7eb096c1e94757835a04c23a9c7570c861d4a9f9c1bb20114fc6890850f20114fbe0f986a504494fb635692eea7d70a7406753e9858244829f3c4510d4215d424253e5856a4baa9f1c4270c42071a9bfc1f326fd4efe9df8844a6174c2c9d953e18d320d0c9d9933327b10a1e143827707a54f7e4628842a7bb22549ead3d50d7d4f6e2e484f8a7b3199c36253d78d5e1db432c8714a7ab231446b53d3a636233a9e8c50f22414f3e1ad9124a79b0a8411153cb889e19d42a58468a64f152c891458f88b212c4993458d8b1a171c2c753c980d64a9a9e3c5350b154f1638d86890cc54f0e2a68468a7774ee49dd814aa463115c91853c1869a4eca9dfc87911b21b029dec451090a051c9ddd3ab11254ee6350857d09090dbe35a805f09250db61b683bf06dd4ede01b9376a76b01340dd8146a61f07c498753b383e64eba9d8c013001e05b29d7c69900a60892246c459091905ee0f980e702f60d0c112814b275b21049d5c8e1102d0cee0328490866f0cec1db8336a75317bc9d3c6170c694a0e0359282a74b056430f858aa74704642fd8562a74314a49ce4175806e01c400c80ae82e305d400d817090271d8c4094ac383ea01041084385870a0ddc1c08ac2a73f03a4094539d8bde18d237fc021014248e237dc6ff0c921bea9cdc78f0bd2026c98086e304e24e66482884d91c621329cbc51f15c54e5634b86c4a7271dbc89353918ede158a9c7c24d05554e363468218a71709ac62f53898aae17629c3c085015508d620f842304694e160ea81e917914e0e20e8366a70303a40b7537f907a02f4111537d8f2a1c42915c2ab0f22)) (q (ReplayFast.packedGroup 6 0x4f9402f807910de01dc826803d22064ece227866b095250a240bd09321a6014c047807921ea23641208343092e4ecc41e884111f22384433881703060e349f281db02994f9622c93f091b3424c047845900f243d40c193e521a607cc34c824106864ebc42288791172236498686c522061994258858f0a8216b49f8c56b0af20dbc89253e5811e017c35c92ad00f24fc40fb808f0d72017c11882b522421a4c159900925060cf484990f5030612c4881866b27ca44942bc81bb029a205c47088d50d7d4f960fb808f0d72017c9f29282a7e301e487a90e30492023c35c81f72126060c941833d27e2449434a857928dd4fc602f93e588b2500a9eac079049251aa24ac4950b594e4e01993c28fe708fc3f9537f80be4cfe35892aca66f1a54a4393c0a66b1b4c37a408f811e50e499a90930072016c04792e182f201c2743c6971d0e4b849ca53358302023a976c685280d223e0f9869708a24e5446788f9107a223c9f28224a48710749214875918e21d23fcc303025d08ce02e93fe82f721e4422408f811e01e4888869708a2128c0bd8193031a43d48498577090a225446288430466434c3f8c241282508ce047817b22220634849857700f2128c34b8451090a223c47c88b10b5e18ac8938895118a235c0c990f504661fc4871423380ba07dc03c91110d2e1144251808f02f606348498577090a224c47088170ff21adc1198231067a0acc9f9814c8ff301e488884a3011e05ec0c690930aee1a5c2288485111e23e445885af1126238440b819321ea44941a381dd02991fc603c84a3049210bca2b87f122461dbc892417b80f24444251808f00721a5c22887f925da424c2bb8485112a223c46288f911ae22c42d6854100e2006c097832902f54bb604792398072447e02d807090d716fc2c347f990d601e488884a30d2e114487a82410ff2424c2bb943328251fe687a911100f2128c4358241011e00e434b8e8300b603a43fc90e31d0e23e4467930d272a515c9ec91030cca448c88f845728ee1574279923926113a1e0f98451107a223c74382248ff3023c074805b21ea444403c84a310d60904a11912500721a5c22886bd0e2e448403b892112461abc26087f928f13a1e242833d0ad605ca435d0d300ba512404747f9919e235447c88e1111e21ac242856b02e60cf49fd4717847e07cc3fc82a12669023e38b90d3011e413488892ed2126064474352ed80f2128c34b84510aee1214447889311f2238445888170b5a514c2a7834d28fd3a1e03c91110946023c82686bd00b63a1c89287732246153c976803d00e14bb6260856515b53a1e03c84a30aea4f9c44788f9116216b42a7912311e71df4a0791268fe707cc150933688d31144019855108d21d469ea888a8e2f023c826807922221a5c02e93ff224a128c2ba93e7112a223c44988c511f2238446b88f31162205c2d6854f22461c5c19e835728a6424a38bc05d27fe44940fb807904661acc890946d0f6e1afc31f875082f7448c080c6690d7d03de30e92f4811f413403c91110d2e43d404790d3048205ec03c90f50482128c82680f72246515c186854f11aa238443588b50e2d03de03c86970946090436380790946090446a88e1116a016c8269423224a4e4c03c84a30d2e114446788f9048207cc41e8223053a2354470886b11a223ec3f99423224a1dbc8938433071e4dfc07b810120124cfc0064717871e07bc2d8408fa22201e487a84a3209a1a5c22881f700ba023c84980e70aee4bb4242912511261adca05408f80ba07dc888948d00f243d4251904d0d2e3a1c741949504924a9487191250aea4f9c44a888f118a23e447988b10b5a503c2a0854f0a9a449c89191030d12115c01e847f27e20cf41b0835d02a21d540138717011e0bb4174843f26920f4a047c4c708ae07dc11582b5055e0acc331808f09ee1b729f8c0790492438c02e81f727e24442a4ac05d03ee01e42518697254a44942ba93e7112a223c46288f911ae23cc45886c528ae4f642d7940f0c7e1994891911f0c46449c3a887550f521ed419e87ed046608b420b865124b61bda0bdd0930aee05eaa46c079094643d4a4690d30482508c89294950ede449c31c862b1541525687a904d22460cdc1868a96a72716c43159392a9271abc3698662a91b01e4251904d0d2e11440fb805d291a449435b9493212615dc24288932817238440b940b28a5524e826948d224a524602e92a4a91f00cc98692712785523603c84a30aea4f9c44788f9116216b42a69103007a522e02e8070a91309049a39487a6661b12a42c0712907004406452a583ee0d9495252ed88a24bb23f8c697068e15f43f8838c8db31b644485443a886052a37fc5ff0dfd4ffe0fb93fea787113c33593c2a90315d4616547780f20a2427b94770df151fe8928773224551a62289468a5a33a1c741854125a20c342ac9122a8fb4c442ec80ef0a7d51ee159937aa71301ac94a455b8ab64e22a3cc0790d8a4f64334911f22464f14a3bc6d30ff24482974c69525d151d62278468a8e707cc112541383e61a64a0942798dae09e29f8d3f104594db603381f706ca4db29f8c2b3056a4fc2a38c69903e60894422887925d3236447a92e8a8df1fc49fd546783ee519aa36c77d224d51ae3fc88d511c221ac9fd54698aee12129e6c1f32799519e1ab9282a8cb) (q (ReplayFast.packedGroup 6 0x19ac9399312a4a71f7c31c52398bea06c2892d235224948de06c80df1f0148d62848507201d449e957909300f14496803850b2229448e2e38562a2434474872823d21a9447612082492195444615a91038d6608c287ac4a5093e4402871c6670d8118b631692f8a1a723bc00650938956127c889504d8d72124a800c0d901c64002804c6ab092511f602b847c9f4705f4a144e85a48a51f2741c17d2889033603080cc9d0301549de47f38d321fca38bc6990e2d341634c948895b7061ca1b490d84824f82480c3e52735023e22b808e91f3018c03a48f7806e01c2478c05900e11906029864091c7115c9e248e188a24ee2466c0571a09231e0f892f0918b1e3c98048c38bee497a460c5ff24a51e9e3c787a6841307c4104420783e2081a0d5c1970355118e227846288cb113c232446b889e11aa44fc375246d06f60cc81bc844f07cc113421f83e6087a242c4510909088e0f98222844307cc11041c9884607223dfc7910f7d1eee3c887ba8f731e443dc47a38f1e1e8a3d2c78f0f491ef63c887bc910312a49c9482f910220ba411c881104521ce463887290f3231c44f47ff90f21ffa436c87910d91fee46287fa916f231445b4895918a225244ec8e31139216e47b885a90e3240443847f792021fda44dc901113522ee48688ba90bf243442f48bf91c223c23f7c8f90fdd191646686448b77230c2dd48bd917e16ea45dc8bb0b7521ce46085ba90e322f42dd43b390e60eca3fbc871076500363fb800c8fdf1fbc00647fb8ff600323ffc7ff001929e60cd943091f717d49a948f580ae4fba1b7c45906dd0cee22c833a846b07dc11a48f383ea4e32102c6730409132e22d84ca8f631e4c3d848d9848e4c3a45ac41724b5222e3ca92fe89e7115c279488580ce4bba422c6ad25e520860cd882081e7067c07947278f2e1c9a12ec1f904b91f163ca87c48f931e543e447cb8f2a1f2a118c1f7046108be0fb822e835f066c0d741b1833606c20dbc19b036d08660fa8218842f07d410b421383ea084a10ac1f5042908b60fb822c88f3115c23c447f88ae11fa36ec7990db91ebe3c987ae8f5b1e4c3d647ab8f261eaa249c45909250c060fd83008a7f117429f421183ea08420e2c19d0389072e0ce81ca838706740e147b38f261eca41ec3e7246911ee22b847a902f1ad488e481580ce4fb213cc1f904f11d4e0319418816b1e5405a458380d64a4a248c457259511f622b84a327de0894422866510f211f445c85410b61040e02880571ffd023e276847a80fb009c32a823080f31244081807d00b6023c03c86bd00e215be01e84c08923023c3fa807c891f14d42c3408f82064444047805721a60144804807d00b601e40c890f5091e092487182b30199123e0819111011e015c869807d00a2402402d92a5224a15d406682b321c6310c0ac934b264d03360fb80cd02ae08b214ac14f004d040e081817900fa016ca1d807082070a5403e805b254e0a54081881721e9040e03e829500b601e48698699048220542b790d3052a116403e805b091e4fe403c8241020601f40c6904d052a116402d848f02a6124432386570b0600f42c7847b004e131c968456fa1a60a5422c807d00b6123c9fc80790482124435891210c8e15ac95d91250d324d1ca388845107a12a443c88f9220622e447a88670b1e1d543a9838d0a821c643da87b7085616ac89191270c4615ba40bc07d0322016c741807900ee21bc01e8037209a440c7d1854d0952069456d943114f1205603b803d0072440c82688118952523a081d1030952040a2b7c73d0fd915a60c887f4852b0a5403e849580b600e41a5c18d00e10a5614a90d30d7201e42589103092e116403e805b209a15349c9888511f622cc24a43498e361db2112c69903e6521c1124295892e12c48818103052a413491c807c852b125c258910300f21a640d4c66b02ff1d449c9410380f21a6403e818d0322413487a8241291d01f6849810321ea05fc03e805d212606a402a91110d724ab414a909303520154888849700fa013480486b90536438c08190f500ba07dc9ea93e904610a6e02e81f7056608c214ad09303520154888807d067a51720d4c10300fa017404788d90d724f420d3c29507720a6a0a3c7690f0d040e849818100f2424c081807d00ba015488886b9046644942bc8695255a125c25891030cd6002435f854b11aa448c47088b511e5040e8498181212601f411991250af207dc0479283067a017408193e5092e12c4a269102820701f40fb808f25060cf402e86b904664494849857900f2064c82693b3220612c4956407da126060484990d300fa205a040d3cb24f216c203ec053011e017c03e944b00a6023c03e805f0ad201c203ec07900a6023c9f884b12206113c24b805f08b21a640f98e851d02064c82680e70a9a4e4c019888b1106222446288f911c2210c3f7881510220034a1b810300fa3e8c0d481a7010240240a38349069a4bdc892434980a607cc113941b0289051e2b581470372031a041c05f252d020602981bb276a020c04081450ae615bc1a4834b10eb16ec1d9887511814eb602981f328a64eb49d753f1a7e2064c826856900a6023c02f80748ad300f401b93fb220615a47d153fb80f200a401e9103278712a49e153f180a6023c02f93f1069a44949f9c6b525594fc602993e5811e) (ReplayFast.packedGroup 6 0x220c232908d031a43142c6857725fe50561b9836d0686305a232c0330a9a1194a3a84cd0cf24edc1419132a81f48249c0c0df1fc548d691a92a58d221a6414d916ca46b13bc952923524114a96952920100b24c9e25a8074a54b23c434b93272636445495290c49af344ac44144efa702021401b805900ea125ca0791330cda13bc8f684570962480434b86c3119e4c6c895911522da43140fb82b31af208b2277d40f2266016401b8075092e4e042779209246e502c8b686910535503e02c803700ea125c9c084ef2412021414180af042a191c237829b23da48dc8b65381810a00dc02c938100e244cc1418ac3015e02aca03c11707e617fc90944ef810a00dc02c940700e24e048998283158602bc055811707e613bc909538180b208ec9c0540780b200dca038074a81700d433686c311a24a144198467262e133412f93b6a80f021402c8497096a12ec90091ed264e44ac9c0d47b22d94c9e335944aa5ff064c8e652a5831a204484652378d3248dc03892ff11a2233c9428713110242340c9818d239a1fc48625237806e48d692d8fe28ff300d4a3a82070a821fe289bd04101b24822281c699264d13f627e85c10a0544ae35280570e26505411151038582440a84bc577212d35e601381610189040e081805d1af244ac94a9006a257040c03c923527e2400288ac05528d13f9e39a86628daf0e5c221427f84fe1b5c7f35111882a1112884c2f50661404e35b823084b7096c331501187d20cca806c0f3004d40162bc87549af350cc6bc455d8aba11fa7ffc6510de93fc636d8fe7810e09726bcc07901b635e27c0d119212135e6081805d1af201e4081805d222244549c481029af34a5487048cd847a23326b3c419089124f611e942286ab171c2b0417f89a64c4a081cd6702fe12dca038fff200e040c3528354927715340be85ac86ab359c25b9007092e01e41aa8ff10aee403427a848486ab01e46b38629097a401425b9007092e016c80888f71f0200bc26a893b0316061c8018fe725ba0d549c092a506b6488480985bd0b9215d427d8d789277016c6f191090a8215347f38039254a03a4095893b127a2b8437f8026a21316c493c8464a02305e40c68fe7006615342d888b311624a1498d93cb27ce40443b89012a01b18a40c085aea0170a7417447c388420f4a274c44105dd05fe0bf8d670982501c7ff900b200e50640818d67092e01e431484e91fe206042bb940e89eb4ad444944e980f218a46f28de3007a359c24b805b246e01c40bc8191031a400c7f382412846404c806863d119e235438992b5044616c414e92350a82153c9eb84e920221f0c3448e8509ea11fa86cd3e70aea502a84ad2630ed93e9e33393dc9d07199c35f417f80f2017c0bf90d91ffd05fe6b384b100be125c03c817f2016401434c866b1d06400c7d388f71f021d4497b435386a605ca7d3c19328da3f9a741c69904824c3440888d1119e3f9c942871325ee3e0447b818d1fe21fc602987f082ff44246b384b100be125c03c94391d0623dc0bf912b009e142c94b86b50d62425489b8fa7030206ec1a6857925ee509c0a6417f80be23dc22c817f00724b74074938106aa488494b85c70b7a172432b8027257a0ee40da939f26124146194855e82ff017c285912b252e1a6433586b102fe4142a37c8d10d7d51b63148187283d3a0e6b3805f092e01e40c88193009e142c94b86b50d62414484a9137069a15e474154399ace12c402f943900f1507ea0f8880a8d71ac494b530f869a15e49d651099ace12c402f849700f2013c285912b252e1ad4358913722124c3c87d54578bde1582993d3272601403619e8225246a199c357900d0da61d8c3855453884e1884910544d8be213e286cc50b252e1ac486c544b919e4e52895c50b252e1ac489554458cd60892a1dd28511a24c32a1cc50b252e1ac48844d679ace01eaa1bc6690d894bde01792f6a867142403c54318af243b2a14c29f0445506e01e867f08f5506634c86a522254fbe21181c2a7270fb490950938832070a6b3d127280e401c9c98ff10aee4fbc84980790c52359c31c92f12469504e01993caa7df449c8498179272601e4a038ff127de402a84bc575212d503e242940b91264ad42d7540781b201e287ac2f701e5424e03c909321e9448617d80f2a1ef1dfc2b150cda24243dc866823f21b9500e2ff81b0a7f717dc2b085cf09f54fe62e48634a7e3017488851198aee15e488c530f8cd6341287ad0f500be402498753efa00e4fb602a85770d2e121444992b527d318a42d753e587360db2364c47b08f21a242b146c7919e18f6364863d0d8d4f8630d81c4a7ab233c35f53d180ba01d288ac50b0a124452918c55d2461449e02f92aea24b017c8045093a24e017c849867f288e449403c53c58d5a1b3a95dc6210395449e84990092575424e03c912700be424a9dec4c725794ee673e8e7f0bb100369d5800ca7670d0c1a29096a75f51cc3fd8842a73719ec367539380f24bbc01b9236a71b016c9575327a6664bfa987c4ab094a4412274c08909d2132a980c04f053e1a6411152ff8cd61b0a97bc4d526251c6e3c5871b0f114bc635386cf0fbe4982977c05b00e94b469309446a597090440852bb80f2424c87a867f288e4492952c0e9270205cc949c41f2507186c910525f8fd6112a92dc4d5005e)))) (q (q (ReplayFast.packedGroup 6 0x434a908d16d23d9483e01a94750a821534846818d025d45b602d940ea1a74734184908c88cb44cc34b8465001a467c014803d007200dc8f6908d1fc6153413290d2a18b41049008101218a483434b803b08cb1ff402d800d233e01d4038818d211a20448f684bb08c9431601d810100b600348cf8075097e11927b4c7450ac91ff602d800d233e3da47b390c5226600ec96c91cd049208f43fe50c5848a08dc121920d22da20548e650418202016c006919f208200a401e803b007200dc8f69133211a3f8c2a68265218a099490790d3848a12a480550c5801a467c24b84b72016091490650418202016c006919f218a4104869807525b212dc8e682492419434e22c805b21a645b49778497096212dc25a91ed241a482433586990d86496c4688fe3250a0214a058881226642340fa9222a41f4b0490650d380b61ae495681f708b2016c24b84b1096e12d48f6920d241218f4468928511024bdc84693751fc5431608080b721a64bba7d1c30911b22f3e971838e857749743de410182022f3c82041019f463f8c01b90c5001a467c02c807500e2125c0bc82bb22da014c90792010aee1a942428891112e2254942817b11ae23348e68193211a039c74081b926f20a741118237020244cc906844d097a4844a0991eca41f125c02c800d233e12c425b84b523da4834904823f246d0aee02c8fa31fc600dc03a800d233e0aec90084b508cb038c90442bb80b2440c9078fa31fc600dc03a8497010a43140068f691ece120402a85770d3a12142c68891112a4a1446b9235241a12f423286ad23da44cc1188679006a119c15d84cd015e4d441fb8292a46b0404621500b8cf24c5c93e9474820300348cf8249048a4734899844d020248427d1c00d01ba467a65cd2cf118d2f3e00680d7233d1ff6906916d08cb1ab434094050462085c921821486971a3410b41f187d6110c04ac3c1052d003604a9041069642343fe916d00ba003424b8465029601d403d91ed007600dc8998fe303e201fc24d920128ba41340af839b218a473402683091f4500363fe916d27e2483c04a9041001a32e20a5c03d097601d2015c68d042900363fe916d27e2483c02e834b211a00347f1803700ea12c425b91ed241a1a4c0d4400d8ffa45b4a2e833d00ba0d2c8468095208201fc0158465096a413403a807b0ad600f401d817902be47b489990c5089e07c402680e7001a052a3fec0952082402c90687fd097e12dc5e74d79850608523fec7fd00b6025491a90408ffb402c90690c50ffa0d2c846817d01ce35e404a90410d4a44de2bb81bb1d01402e6bc834b211a025434c900b048208ec8e69133089a00ec908854f226e480496c90c502fa4bfe88a857725bf4b7c44946d981ce01fc01586d8a5b3016c0c88070a26f017c03a90d3896a44da36cc4510db24452805c6991af20254820834b211a402c899803b102247b434682150506434a805c699009e00c433692d9118e097c36288cf0e26402c11152d98d324b3a5e7cbcf24014a9601d82109af3125c6bc920d094612a490091ed24ef017ca284d79892e02548208d7923da126c900805f246b01d401b90d381a23f8a7d1c033089e039c86994209af3125c04a90410cfe503ca23805f241e32e6287920089df20cc46886c0869700e427790c500b60d2a5e7c50924112b6e419820689df04d401c8095208206ec277920915b648042c68577179e483425f93d100f645b40c991cd06da0d0c5dd93e10a5d2f3e56d92010aee04d42c684ef2412025482081bb0302128c34b91151d0222444498003250a4ad45e784bb23da19ac23384cd25b12f3e5e781c3084602f465c4adb89de482401c805f264d203602f84b700e91ff6900875380be517a277c51b08cb44dc04ac059012a47b4a07920d09de4fb47f140cd8566033204ac0590ffa125c6bc91cd0ea645b404a80710326064484690c508ca2244406888911de2b6c7f184ef241a12dc90086a5222920366bc91cd00b202540388193211a153401987fd092e2204a3a920d0cf2203489944659af2473402c809500e206448628193211a1ff424b9285101e119456d8fe2812b1d4c8b687fd012a0164008803b226608ec90684b7097e4804904850701920ae490747539af247343fe849700b21d4c14d82b3241a1ae4116866b24020cf41ab90c5290a01542278193211a15dc7d14d79812a01647b48f671af244cc01d880d241a09048b6829b0566191c1168215042e0bd4140827507a6107c065480d80761ff425f86812412085414193808ffb025402c8075005200ec01c8037226642347f186790ffa20348e68d79848e08e4906875322d920362b490c50a9a2b6c93b94748ffb0164254920d094a126c90492c324011fbe266852a812b016497f908d254a48343a9916d281e47b4019854d246a004401d803722663f8c33c8d7900f605e404a91cd0612081c41b88ef034a042204ac6790a9a00cc22781f30ad24314073805315b620343fe88ef0fde20e44449317012a11aa6bcc059092e12dca3a8d79240148d602c8075092e48d2a07c03d097a01d2952c4ef1fc64a9497f908d00b220448f693ed807a01d425d80df24114bfe02c803900ea01c424b8179031a48d486291ed097612c425e920924024fb4906523580b223c491a920d0ea645b403a84b7097e4804a0780852256) (ReplayFast.packedGroup 6 0x56ae30f8159038d56a616a84110e0a48aaad3c41f02ca070a1d3c0a5036d09ce2e785c90b1509be13983a704dd2c0e0f281dd1605569629784fcab3717ec3f2873d2a8b0fec3d754b58bd252d4aa355038c025512934c6012a050f6608b833685a70f64169959a862f49a418b55a38d061bdcad0c6590e8d55763458218875f1804aae4315875e0c52acfc425059b1d8430e87c885930b341e082c8ab3b046453c556387e6558aacdc24d04e156663e78638ab2f14cc45d559582321582ac9c5f52479557608b9502aa631f9431c550387f6484aa78c3fb24da13c43d842ab8e0a0aaa5e8d4f12a622f42a78cbd129e20fb4a81550588361f8cab654f78be65572913c705244e1efaa78d4f717a253c4a82925f2b1255f2117c6b7045d564612682d51201563e3968312ab1b14f4079558b8896562620b82e8ab0f0e8cac2c7e7088d560e2f8852aaa2b1f8c1f785f32a2a1ebaac0c3ef0fd2529aabfc41707da55f61d187eb088d55ee20b95798746552aabbc3ef250d55d63f58636aae716fc2c555578c2a104c3a79556aae317d4ab7c7e32acd55b61f4839d088d55ae031822ca07b42fc0dd903caad3104c30a87bcaacf186431b556588361f742235563822e06baab0c6870429557e3b6878890ab0aac42a851687c70f8ca5f872d10462424aa3555d8fd24a1aaadd3990f4955661f48446aaaf050c3df921d037953c6a788bd0aaab0e7c223555380ce08b2aa8c3ed29d1553e2f794c0aa9b03d40d7554b87da111aaa4c2731097212c18b55478dc617a43d3554587f64a1aaa1c6190fbe18da462c5e9118955061fd81b29097216c425553f8eee1632a9ec72d29bd138626184e0aa771f94a6854018d0650029c1c229270554e620387baaa6f0e0498e46d7882a1b5a92fc3a324bd54d61f0872d0f4553dea7b8bd0aa670faca8694f8a9ef53dca98c1db1a7554be2408586aa5b172427f49078d0a50d2439c873120d54ae92487a2aa5352dc26d5527823e158aa92c5f52a491f6e30c87db0c6d54964109213007e027c0858026a9bf0f84a6f87a2aa47218c41455218d1211eaa8fc6b3045d547629c80f2aa370e8c22154ef8c2653baa8cc2912a2f1a1c10b55158836186422387730f91544e20d87e107d654461d18446aa1f106c1f587dd08925436936860105124a1aa85c1170669532e1f582e52995542629a8588a9ef53dca825507843a0d3aa82c1dd1ad553dea7b9503839e2d82a80c5f3298153fe9fc84fea9fb047c19a54fb80c6009aa58c64b296153e61d1844aa9ef4854a7ac7eb29e714ac31c54f183aa2b72432c2ad10a62192a77c0bf037953b603492a2a12b1abc84a54eb882a0e6422143b38c3648ca153c2f3043a0ecc42982a6a9d310541cc84468af702fc30987910e0a145c45188a7100a21c44178913037a15ec3df54e7a98234c2a72c61109865372a71c5a31581538638287bc9057184c0a18483105606f2a6fd269062553763de88a50a2d536e29a855ea9b30f0414954d38fd6534aa6bc125242553563718b74a9a70e7c22554d18e7e1ebaa67c8731229533639e87aea997105c22454c98bea4e4aa63c74f0f7553163f594baa98717bca5d85c70abd530630b8636a97f0f742f1809d297b03fc0d554bb8bde18da42ac855114d52e635a8818a96f21e448354b5920a227427054b38522095c37a54b18cb21bd290dc4150722486aa57c045042152b64028512a95717d493f54a98bea06d2a53c415072e111aa52c54d0b624ad401988892469528e0c4854d006649eca3a54a18d02527e01d8214a24b12dc892549d806a49cc93e93caa4470184911549b8d4a088aa4cc0eb0601525e30c87c8a92b019499f52f38d4e4bcaa46c8051179522698d9114a207018c881547f8d321b12a3ec699261951ee1a181bb16fd51e6191884704e14d0e9a18222a777194c9dd547780820852a39c68b042512be33f84aea8171a34a055333808a4cca3fcc6790ff151c630f92208e3f1c7c1804757807e1d5aa36c0450d160cbc10b54698a3a2bc2a2fc04308f1512e3369132a8731a34024847ea8671b6c12e542781d20c940975421864e085aa05c049286949c69388466a7db19fc25c808ea463011c918408f8086023a9e6c4e12703227445e53758d3e4f32999c681264f0c9410b5273861649ca971c06925814b3e33c8466a41b1aac90652738cee081a91bc4b90d9d484626286dca41f0bd41b5520d89660cea904c6ab0d9d480635c8230a3db09d41e951cd892e1b3a8cfd48300e545b69398466a2570164042912aa26700b41329316a1a7014c1a19472a18b1a2c10b47fd806a12743fe8206a11b16f42c5504182a603ca805c05b1fc7064403b4bcf8d020852400c23f28524ccc98647fd906623449ca44658b8e18d2080c0350cf248d4184888d1002081a006c00d233e040482092010ffa43148998465005200f401c803723da42347f1849b0a9a099480544658202410490090c508ca4834006919f179e125c24f849b241247b433f808f01ba3f8a5e7c101208248048628465241a44cc5e7867924212f3e232920d22661ff402d8bcf22da483c8f680e9006a42348699234979f44cc3fe800d233e0c0c88f8179031a064484691cd006210bc5e78206a46b1534a3a520f8ffa016c8b691ed006a483c869c88d1002081c038818d0322)) (q (ReplayFast.packedGroup 6 0x15ac0cf81a1033a505c01381f51ce219b411d822525d2013c0bd8deb27d60882049c19f034239247aa813908ae024c01381f71d3904e60cf85c50ba6068476581371c3a15842a6817d126e24cc0134137833e066c2e285d30256414409440939c92014c4378ed70d3201f47aa94171b660f340cf83bb0342115c96a8027052239c4016866d0476024c49084b1111e3b3a049c05303e6066c0ce892d1232257c4e6898d012604dc09c93aea82f125c25484ab1d963b4c9e1c68509d53d564378ed71eaa3a7491bd237263312a4641523796561a6451b86c51ddb3bb44684b2b84762caa7aacf551d9e1ae42e685d3239b4ffc2c592969eab392476b8697094644544488eeda50a00f401c8ecb1102387251dc6510df128de335866d1d96012473849c98d2a1b12275c4eb08f526d62eb85c5136921be6d9807d0bae067c2e281a1139221bc01384571d963d5476984fb09aa115c765865b0cf617142e98a3b0dea1ea4771855f0a9628da51dced30b9a171477686330c4e28ea7aac9c91bb601f4714c67b2b8926d627d86f890df27246ed807d0cf621bc76784b70d9d21be4e48ddb00fa19ec8e68db303ea39c401681f71d3a0eec1e68291139201f433d8df3110626d411c8ec710de3b2c9e5877f1dc521be2e285d3097a1dfca1a886f0ac526d62eb819b0b8a269c4a689b1013a12f425f84fb136937ce0fb8e9d00ae1a940fa8e71033e0674389931b222a4f9c2428e491dce15ac0bb835b067a3b1c11c88f49bb7067c0d09416964b189c6be49c9807a01f4765803b007238741dd83cd052236cc0cd85c50ba615342b08b251da64c6426a89c9012e2d8a592c67b0b9a174c25f86cf0d561aa47678ee70b0e126c2ba8d62906b0d14601407d80fa20d45928c83807a3b2a592c8351b663b6c03e8b2504d62cae01d8e70964b17142eb845f0a0220d46d98edb09b201f41dd83cd052e27260cd8b2b0072069470e4835906a372c06989c893a306745e849c9a4de380a41dc693291d20d603e83bb079a0a5c2eb85c5106a274401e80390a02320c59289c91be612fc25a8f1110763c22592c26909b22c94069926f1bb5320e2e2803d0072175c28089d104d23d5426c8b2519064cfc7144f55807a14ac6f9c0e11e1920ee33982450d2e128c41d4c838bae171422f849b0a0231ea629d2cd04092c960cd8c8293a300a42eb85c5007a00ec01c85011b7656f46d58da713a2371c59295c31b4e36ec2e285d30ac2153463f4b259b4e36ec2e285d3097e4b0c6df8561093615346b249d1848a231c41c92c92785237e46f92c908cd20d60d0819d079a0f0c41a80c70595272601e803b1cf1260e1ab93b0906b0eec1e6829700fa27244e895bd106a066c0ce8edf1b460a8c59281cf171520d62e285d700fa00f428083bb079a0a5c4e489d12b7a06840ce898318a6081441a88dd279e034c0628df298a700f47aa8e78930700f491b8e7909b2314c15089831cd948de01e8245046e48dc26c8f1125d63a9291bc2d918a52746ade85d70b8a3744748803d0a023c6426c8bf3048a08dc4e84f5589b22fca641c1a51655274675c92eb1ea9272601d807c9307314c2e683c304621adc3e68705190501f61dd83cd052e572491b83bb079a0a5c0cf83c303422744ae595bd00fa0b1c0fb95c680fb56f40cf81a11392260c7af82a11d6a07dc03e4983939206840ce80cf033e0684a1481f7004e115c4c155bdab9a56f46e555cb93a248dc1dd83cd052e175c0cf83c30b8a06842808457004e07dc1638edf28522724ae695cb1b95573613282691d1950a6a1482a3053e3ae2a14c5d70b9a17142e98de70542381a76fc1a1033a033a4e8d23707760f3414b85d7033e0f0c2e281a1033a3b6c6d98edf1ce22744135850108ae009c0fb82c71d3a272415280cf1bd548de1dd83cd052e175c0cf85c5034250a476d8db32b9a39c413589d109fe140422b802703ee3a7432b864f134e08ec91b8ed693a339c4135819f0342274426b84d91da63b2c22b80270c9e12ec23d55cd87760f3414b95c8ab9736bc6d18dab053e099c4e455c9833e0684ae55429a8520eec1e68297033e0684ae4826704d236acae5c21503ea193401355c987760f3414b819f0342275cae3c9db004d27460cf81a1139e274401355c3ab86135c2698dbaab87370c26c8f0c9353269c4d48026930706744e88983017e37cc26c8da2ab7f56fc122823f1cd956fe74482371d6150a60cf81a11b9650a401381f51d1a09941dd83cd052e275aa14c3bb079a0a5cadf8eb51b9606840ce845708b23c54795802f0d4a015cae18e8d04ca19e411b9317285220c2ae1c64d042950a6389942904464fac70155bf8bae067c2e281a103ee009c22b864d0a0256fc6e595c3042a3a32ae1c4571e2a1934359826513a2135479f95c31ea2571625f86ceab8709144d455bfab8656fa65cc2451971570e13389daab83091427788c6ab7f1934adf826913b556fe10a8daa9393067c0d089c9138a009aadec2671b554b7e2ba92df27cd2c0e0f78b0284270c9c10955bb88ba11642c455b98d0a1a0c2af55b783f207dc1624f698bf6023404285d9077a06d2093c1271ed156d6936803f24d1059e0b18167004d56ce12c82caab63115c22d84f8ab53093405e95a882d3107c30f8169038d56be20f8157038556b630f81590389) (q (ReplayFast.packedGroup 6 0x13b49a74da381aa368c79f4dbb859e0ba26d1c5d70b8a12bca0785010a5512be01b807481ab12bc7018dbb1ba203546e580430962017c6d14e91833e06840fb806b004d374628d85c50bae13e406a8e911b9512be06a8dcb0a36175c2e28dd1095e13e4748c037269d26364c693169ba33a4476d819d1ba237ee15c80ca9ba3374479544af81aa372c02184571d223b6c6fd8e8d033e06840ce8065018a009c6ed82b31d6a12bc7a8823b13813a466fd80d51b96146c1e683bb05a20a4c2eb819b0b8a068405880ab008613e26fdc0d51b96146c2eb819f0b8a06840208dfb25aa13e49a74dfb80be3cac02c85091c0537462838f5e81ab035470181a1033a370e02c80c6929f067c0d0894e9b7714247954daba842085c6d3c3250ac5368e6ed92ac98af17b41f387a497f713ac02f894c97e701ac9004b2ba7fe162a591d5571645292e00e801f0d4e2caa505d489119d26ae2518bd0934f0d9c11e896b86862fea41dcbbb0172328a03ec02d00fa36cc06880591bd501f606e80d700b2368a016c07d107613ac016496597a225364b284a91299259678484a31e21253624d8f2692471934327802689d71a1401e84bb09d500b6491802d079a0eec4b281f503ee0a44adf89a7129a099493781f71b5e0f0cadb8da3053e26aa4a6c19b129a07d404b8daa92cb00b44b5803b12ca03746d5496592d60eec1e6803b0522282c5f98039005a25941328da692cb282c1dd83cd12d600ec148803912ca00b40cd819d149636ec6e1806f18ad370e6dd85c50ba615840c3854d153d315e2548bd097e7066c0ce8b79039e2c42525c2651dcd282e4b5803b12ca00b41228dab01ba00b24b5c923005a067c0cd81a1033a009c32689c300e20b8c4b5895d039e262a4d4c577149525ae6ed83bb0786496436b8217280a56fa4b2c9231b8e00b493780d31bfd248e41d802d00fa0f341dd83c30cf612fc36786510d4e1ab46ed82c700763b7c14894290dee30041e683c3058e315c1dd83c305ba32cc3f38448907725946e1802d124620ec88180d31bf5259601680e1005a248c41d9103135120ee77685d70b8a248c0fb8e2d09f600b41e6819f0776066c0d0896b1076370c79d896508b2009c01d829100f20914588899381322fca4b2c83b1e8606840ce8f230a1e031c6fd483b924607dc716807d033e068441d86870076085c6ed8027280a116490d896513261354771499388b23a424b2c5d70b8a13ec0cd819d12ca264c0e88a0a907700b44918eed0bae17140fb8e2d09f601f41e683bb0522374401c80e11b8e36ec253883a9d233b2c7844dd1833e0684013864d0cb61be24b5c25f135e25ac78649af807657224b5c1f71c5a25ac4d784a71b8e099474449af83ee38b44b5819f0b9a174c0d08f19135e116435c8027007220ec1328e891d221a4c92d82491cea519c8e6483b9b56371c6e88da7048a20ea78cc4811dc609942838e909e1b370c132807892d725ac6dd4ef58d5a4e6a776c3cd0786248c356823124de0b2a6dfc0390329248e9378922935f175c2e685c50ba636fc13293b89247248c01680e1135d38b60cf81a108ae00f401349af924600b44d4c0db1b4525fe2848de292d7099473c494f83ea00ec01349239d5a370c016819f033617142e981a1124608fc11b823d1e7601e477a81f525aa00ec999844d004e3c347168f470ace15440d2896a924701f40cf819b078606840ce89a903ea1a1c01d8027042e253c4bf81cd03a2248c92c89ae9353370c01683cd033e0eec0d0829100f209944d4819b007238b4773c1a516213b8e6df85071ba13b2e2838f189d731cd43d74b2589aa2c926f9c2910df5320e3bc858a965719ec1e485d30da6198c3bf87790e4d28de35584ae936b3ae4754850f1bcd2636917822292df1a9c38549378a9626e2499c19b033a2da45ea81d31af924b6221842f034a2c5a48cc2452895223e023939e90df067c0cd8045025504e6369933881271a5c986402d90de3b5c0498ec71b6601f41e683bb111e04e40fa81f7052239c474e802d0cda091c34c892d13621b144d388d1119e02749428df308ce3b3c2588eca827321bc76b80931b66246476383bb0786110c09c491990de3b5c03e89d1111f12a464194168273066c0ce9323033e066c2e285d3034201bc01384570c9a3b2c09c82471ce2085c4478e1d0ac206942a6896a911f116476784571d9617340c6946d023e3924add8ee30aee152c5254139929e078c4d7409390de3b5c6d9807d033e066c0d080930272505c4478ee70322392448c823303263a7470e81a5125a009c22c896f0aee3b3a496c19b03ea2534490c23b1ce124664378ed7012601f409c94170322067c2e685d3034256ec2c4802703ea0eec1e682910cba193c03e819d17a212c425a89b4911f3b5c0cf819b0b9a174c0d0819d0e92223c0c78e1d034a0e6c0bb858708b2009c0fa81f71ce23a7411d894c911f3b5c0cf81a11c92223c01381f503ee39c474e866d04764cda447c17908ae11647658ecf00aa4b7c0c9854d1c3904e6049886f1dae17342e992371d3a4ffc09c858b111e125c251904d1d9d223e0ce806f17a104e60cf85cd0ba606741ab817728ce161a049c86f1dae01f40cf819d012605bc0b6833d06ae0d6c74e8ee702724c645958a371dda272209cc5d30b9a161c22c8ee70d32) (ReplayFast.packedGroup 6 0x37aa1abc687051e0852016c02d006e248c6ed8357078604dc1dd8443033e0684499802703ee18b44374933878604dc1dd84431243066c0ce894a8c5b1b3c0cf819b0b9a17140d0819d097e18d43168921004e24cc4cd49079d1208e475843c98792091c1208e6c879339d411d8ea082db130403a41378b9a174c0ce81370322241c0b681f727fe38b42c583c9129e41344b2494f83ee067c0cd81a1033a01bc6ed8027280a0e5c4a5c9331316078c4a54933839e076c4ae462d8336067458143cd89e24d3a1e4c6ad073650120b6c137032217342e9816d0792320c89243c9920e05b422c894f026e06741e683c90c5a12d4257926f17a212a46e380d11bfd18b64a7819f0b9a17140d0819d0c6a18b45e8806f004e248431489d09243066c0ce8971039e2662316c4a509523cea1e6c907026e06440c985cd0b8a174c342803d0962163c6ed856309261dcc2c543c9931a3a920b6c90724de241c09b8191079a17341e18921130625fc0378ddb139a05b43bc878107461f24176870b059d05b64e68ddb0b8a173431a85d30b120f340cd83c307920684162802d0e1e4d3c05586f30ef20dc40b687cd0f020e8c4998ead0c5a3b0a4bfc67b079a0f0c4bf49838cf60f341e184bf12ff12bc367802d0d4e0e8c4a8c2cf05d9248648381370322064c0bc8921092e01bc4a884eb12fe257c1ab802c92ff175c2e685c50ba625fc7208de31d124ee47098e6d01ce06ec2bb86991d0125fe2e985c50ac217342c4897f13063ac47228ea91c2e1a5c0739136930706744d489830476263472b854d037615dc5ec4951833e068426092d512a1248609b81910b9a174c2c48907033e06840ce89ab17a2253427592d5020626a424f8920920f04dc0ce806d17a204dc0c8806d00b2017402f89af001e064c2e285d317f625344a88907089a158a4d5c19d1d6226ac75449af8b9a174c2c483cd07860f245258779059e0dc40b689b5126724cc6fb8f351e5e0a941a68579194524ce1e185cd0f9a175c2e285d3033a24cc7b78e07069a15f40dd8bba9267143c7058577069a328c3828d3282db377c4998e50826f04dc0b689af00b2017402f805b1c8a39246ef8e51047e2b824d7c16d11ee00b21abc28f135d05b609b8dcb06ae390402d819d033e05b40cd819d07324c8a1abc357026e016402e805f00b6377c7228e5104762b8672b8a4b1267143c72f4357826e17342e98db31ba2380c70e835b0b0e04dc6d98dd11c0638741ab88f71b9624cc03d823b1b8e175c0cd85cd0b8a067425a84b109f618d4490898d09aa18a45b38bd3039a2b82499c07b1b5e175c2e685c5096a12c427d8ead0c6a3a9426a89329c3b17342e98e5704762cac7224e03833e17342e9819d02da395c11d8e4527fe51742c84dd1833e06740b78e57047639149f88e5f252a3944701822d05663742701d3f11cbe3944701829b1ba1380e7288e5f0342067411580c51ba3143c6ef4db3833e06743bc8db3224a05bc7288e650b9a17143c08e690c6e18ac2ba8d929b9700ec4af4db38b9a174c6d98ae70b0d36ce2e685d31b4712dc2c34ae78cf6482209bc137001e00dc01685cd0b8a2b9c220863713892b9e0cd819d2645274649080789247067c0d08922939b067c0d0865b0cba009a09bc5cd026e171431a89c58336067431d495192a224844bf850913523aa24bfcdff0476379a4a8c5cd0bae17142e9807912fe4ee2490cead04763cea437d5bf1dae248474e46d98d5e1c3a09bc4eb026a17342e285d300f601c424b84bf096a012c02c805d0b1204dc2b08951138a1a1c4af8215051e1b647888e3110de3c9a36cc1f30d3208fc6f58db31d9e1b6470e49c58ba617142b085cd026a16244c1898d10de26a6793823b1cf9263673c823b1e21260e718823b1c25257e142956092a3174c2e285610b9a04d42c48ea91d4a385c437c5770a9a05f457340d5833a035479f8951092e257c78a886f1d1a00d433c84bf096a3d447958697131a08ec1238eb51df6260c72d911511224a1491a8e350072064c09b49838322260c96c498d92a2035479f84b51e5612fc7a8895f1e2a21bc7468679092e51544a880d51e7e12d479584bf1ea2257c78a886f1d1a19e401a8497033e066ca3a92350a8238d401c813106061ff2437c03b01aa3cfc4a8886f097e3d42437c1f512be3c544a880d51e7e067c2e685c50ba6068425a8f2b131a3d8c2af854b138a21bc036818d004e396cadd89a8938b035479f8951131a257c78a84b51e561a5c33581f5092e067c1dd83c90342067471a8033246a220c98d91151cb6016c013864d042e0cd40c8839502d926364a880d51e7e12d4795869712be3c543358497089a3beca368e351022528c12085750aee3ad47b394911cb5257e4a880d509763cfa4a8c95112be0164701495f92be3c5406a8f3f1ba203446e5495f833a2f444a8805f09363caa4a8cda31ea2254478a84a913a125464c68dcb1b463d441e6819f0776066c0d0845725aa0a6401e802724de254499f8f2b0946257c04b89cc92a3380c0fb8eb5079a066c1e18f5f059e0a944a880971389263601b8da31ea2035479f8ecb1e564cfc7af869308b2374478a866b033e066c0d08ddb01563a44013833b04be3ad40fa8e031d1a013c152803504762632765cda31ea206745e880d51e7e127478a8dd1806e))))) (q (q (q (ReplayFast.packedGroup 6 0x521613e83d2a8fb071c030922082430fc409080a3035d515603888f7007206baa25c8fd288b242c5fd54418b8e071aa17d37b0385266e4cd8ff4a8530b646234ec3806e01ca5b3c3f11d860a0c1928b66a8433c147ae82471d31507e35b80630461506e02c8071002203129d8c05926f5447e9d8911ea82f1f84223540d863a0f4a9ffc2f707a54fae9fe9366a7bf0164a4253d588221c1430892ef244a1efa9e1c05b02e54ebe01b8290a747106c223486590ca541a79dc6211e754e7e02e9404a69f00640565343892e1b1243cc42510f14d063b18ae0a66f152c8d6531988464902980c85125df1c149774e918bf63a423a6c87b1216496a2c1c74b0e9a23249ea422d845e160c11680670b194bbe05e82aca5d30efc7a152cf82b2065295dc745023e0cda953c6af0ed921e6384870710f149169228132a52b109438482c70d6e1f3293ec3c1053149be2df8588a4b71844a7052478086158291dc4270c423d7a084c15d09121632082c1090006041277dc5bf0b9e14020fdc1fb1df548de1f884232ac648ec04f80a30b7a170c0e48f69004d48d626c91a4a45f16f4a965201877e0cc28f6c79904ae0f4a8e6c3f1041a1d0c199429582aa0a5289bc05900e944761068743066d41460a7951ca09b14842418512a03b4bbc0ca4f6f8a6a4e8a7b4c19f05ee490278cc0c31e313d9e105811b066d3d8e46294b71d010e9e09083a69ebf3d0cab14f5584164d427a8d379001e4dda7a3c719026d3d0e91080851d8d3cfe31092329e770f4c9108f3581163b1a457c8af0dcd3a062f486e31d013cbea0282ce9e57059c0e34f278c8e50ba791c3c707720cca78cc0c1004d3c5608680269e23071c92381729e1b0be43934137826e504a784c333066a011410a40f78ec203da77dc2f7004d3bb63a1878690f30fc4920925105f2198a427c2d5049a0f942f486e301363994427887909c13b9e08f8e689bcf17fc1f98de71182484c0e486ff1db7044401344c5858e3b6c165425d898a131c12e4ed7a4263b5c0da425ba4a2096c1e94ee380822f3a76fc041270d3b6e03194049daf00fc0574ed3836a484c01f93769d9702f405d8ba49d8f071c910806101913b0e1f8831923d93ad6021847e9d6300840b94ead85c60b6c5ff408381061302754c05d04593a966be80a916e53a861708c8c9d3b2b8436c80b48f9b188421387cc9d2304940db4e8d8e12198a744c2e3188d34ce2fd8d329d03026c270c51f09c139963718e649cfb095c9084e7984ae1b726bcc0411af139d61f98de69cdb047c2b2446f88de1a3a734c46d0ac908ae331875d04560da23aec75d0ece198a732c09b04e1397e43c884e9cb70fcc909482b881620aa400c6991001395e25f93c492e31a944b84e5183363da23fec6790ff93926253925a8a07129c2814e458952507a4c1c4a913051bfe00886fe9c831a4c741495d8cee257271ac3ef2b0d38c629a95949c5b1844ad44e1d87e6542a70bc3f92a19384e120947c9c1700cc91a435381da0d4a703c2472239320e30a8c8297f710345fd49b587ea26d24c5c05f1315380e01a92ce9bff015ca4d42138d16084a6fbc5e52a6937be1f795649bd70f94aa34de78bf6535a3edc5f30fb5378e11f930091c301544704ddf88324a0a460c19b118107260ce81c8931b0fb40d943ab8d0e0eaa190c32113191576344855c805701240154ddb87de53da6e8c6012a89371e25e941a9b8701ac82648f3809223ca445c41b1116524c3e44db7883256aa6d9c61b0c6d36be0da95b5015d34ce90981b5010a4a72641c4130f752fee30694c697b3186421087c897770fdca924b678b8606da570c621084e1f22525c4c30bc616ea4e8c5bd0b8e27363a29526938b055c20f8366936b1cfc3d649af87de1064ac349aba4422f424d4c2c705960214a7d499b8aea3ff2379c6f30f6126663af940c90eb109c95d47578986093443a43ab80820a3c10c4235846a071a0d6c3ab075222f2059c03f035a02cc3ab498d81d61c7a4c5c4b5095d1fe694288330ff11576023855c93070904a22497f80b603a40c6817292e344549ef90d292cb1ac4385495d861e081a4a7d487044525361a18224929701840bb47f38cd612a43f9493383762dea437c67910dd248e0bb819490df00d443749218d4a015c3899342920f10c450d48e9803e4d02437c46724fa4c5a25cc4b927850d5e335846681ab01041ab402d805a0352316c34d0af234c22ebc04512bd0f36024895e87930a2427880b0826f23a4a20402d833a0f345e8802d1dea07dc02e8e2d254e253203ec15f032900b60ce83cd17a201f40168dcb026e0f244838ae70bae3aa424f849b1d5a13ac75245d78b9a00b46e5807d026e0f2448383cd15ce06745e885d70b8a174c11c93b9093e126c03c84eb1cf10f3603e802d1b9604dc2e685c5079a0f2448384bf0c6a18b411c8079138a01b493780d91bc518b62e285cd0c6a3ab44e2806d24de03646f343cd879a0f0c1dd8137088e066c0ce862d00de1fac31d462d87860eec09b844700ba248c6ed89cd046222d480e43cd80ba07dc0cf819b03420674991892100de009a03ec1370342067403e8dc31bdd01f609b802d033606840688db7006e0a24055402d826e00b402c807d1d8e035c6f7407d805a017402c800f0c5a01f406c80d7079a3b4a316cde7047a) (ReplayFast.packedGroup 6 0x10da439cc8d1d4236646aa92f905d63334aef824d28662404a038d7c90c308b46aa81db17c207a457881e316e6366497c879102d248cc6c985bd0c0648f46868861242a4a7c6be8fbb0a5a362c2f484c31e9a37dc299887290c348cc2de923d1a1a56bc6cc8a6514c2355497c8ea1191a38b47b18ccd1afa2184b2a95df0702311a430c3b705f6230478c42a9a44a0aa2424c74529f920269cc826e8a87050c43b44d19542077c58f443d957e077c5a0434f966a077c55a4311969e077c563422d86220faca65834f294e596c9908ecb242a08b4686839d022e558cab6844b05064802116cd991afa17a44c68d8b17c218540cc8ccd188e34d410e879107c20ddc179872d074610f46c9822d22a2405402c80c526f200440d78faf152203d48a2831309a2150c40485ba887b0bcc1bb861508221d3c0a195072a4606f21a7c31129960fac9b88af10832077c2238b732cbe36641b98419199a2ffc1f58c4707c20e6469a821d05e64c0442b834f036a06bc2fd80f52b1e362a1a7ca6514c2028c04f834f0c3e3caa1a7cccd1a6a0dcc5788d930e0a4d72188cc471b323234b2e834f07da529c69a843d17c20c44686839d022e558cab683bf28ed0c460cc840d131a362c1f2879103fe1cb41bb82f30622215c191824d2af6333221ec4192af10d3eb2e8c8d2b92311c6cc932116e610646db80972ada364c68681ff2a220edc1dc94f905d210f4b2a8d35081a0ddc179874f2c0e2124487886102920d3c380821b059e59849528f9eacc300dc9c3565f873e3432b2ecaf103be2dcc9b88d6705d257be1f695ee99ff485467f565b88325442b2cd34b2b8d584670b8d66ab130faca74530188224c02182c305188d1e86ac48446860b07fc646426187ba098418583050f4121261ee884910b2584413756578a5a01e2b2ac9c5056656bab29c3ef2999594605281b0ac9f56d478c564d85120baaa19d4331a1956ce93695b51b5e4ddcad953258d6a4c92b25c24d05aa211a3fbc24d07ba1fda6b3c3ed1acd59263828516ac8f49a4ada812eac8b3664af4d5e919191bce1fc86f29d730fe475c564387f20f4ab1dc5f70a0258ec27f56178e82585ab20c6870de958fe010801b019158f63b093c6ac7711b42974129807e04a2b1cc7250a7a0c02b1bc2fd06d158d61798310a6bb10340a4874f027a4d721a4c78906921e2ab19c5610ac61d0423d55d58cae197438544e18042004c056414d89c235f20a4c60d2ba9001e0a680070291201e4038df6ac631caca04528d88324a32a66c5f92999546e20c951a8a2f130c28f8516ac5f366c3828cccac5b00dc056562b827a21dab14c2fb06d5589e6cd8bfb1b251bbe4cc85fd8bfa1bbab12c73d0f093f9e05a82b928a51bbe377873b0f551ec62fe87b10f5e1ba43778fe6ac471aac3315621876e0daab0fc73d0f55108621087632c3b1f843e4543386ea34d215ec2bd286550ae0ab942a90ef10343a7935d17f51e8643b89090f41507ead78157283e2712156c2910d0e0ab2b0dc041075b1a0410b42ad8076085a154c2ad075a0aa2b0cc76902be516c5f9858ca60b57842e79304ac2f11d4347561581fe563ab09c7410e6e3a32b08c79d0621583e3a0878aac1b17b407f953cac1700e40945609829e0c02b03cfcf158643fa1a5c0490695581602c80c8ac07580c66f83811a35580e1bb837b19d9580620b82e5088957fe009801b00e157f63a08662abf70a5c149948f80824312a14c4b50b112ffea14948f17fd53461fa94d0abf3010401f8330ab0b0fd4a7d84468e670fd41cf95848e5f1ccc31f872e9d1b1c1c746412b801e04aaafbc2cb058e018c9a555f58032003c05755f3806e4f42af7c4232bdd1b1e38984970d8d57c61f995eaabdf5154061805b038557b69db9220abb3576401d83309c07125c70155eb822e51dcab154b789be52dc46255e98dc635f2af3c25901424ef2131c2630f415796340867d066d3a867508d54abc714d4af0c46d2531577e97c87ed22f1577634186f6abb70b7c61041f983f207dc16355d98662215410a55d78d0e1bdaaeac74f0f7d574e17a87430e7208aa9fac79927e9574632886f6ab9f05940b08026ab9b571c03382c4ab9700fc0208336ab93311c16f8c8cab8f0b2c16286b328094b4e2fb92d2ab87109c7a155bf801e0322adec01100e153eea7d8dd0a867022ca1955bb806e006405552458c02066ca8192450da602d276dc73f0fb237421d3c5ff07e60e9a37fce7507e6066c2ff940711821bfc76d8e5aa8ef2154a3b8330ab5323149cc956490ab0cc43458334908f104405e87050c22147c261885485570aac423558786661a1c78452278c22489aab2c09b0dc609ba12ec25d07a555861268e64aa8f00e409542ab90a20aaaa0bc41b282d551620d95358fc255b2155c411017a0aaaa96c4192441549e2fb84f8aa4b1f3c7164e6587ca37ac9cc8e64aa1b106492c5141848e4502a0fd41f06d5542e2e885c30ac149c626c9270a9f70ca49344e899d123552a7bc8f7269f00dc9a754dd8c225372469c8dd11a5538602c805d05894e0e0ad9382a48b1e4c57080b50c421abc92254d9851e06daa42d4d908890c661f883192909535e1f8820b275d531e20c8446a9371acc3865493877e111aa47c2d9199952262e4809f25793c3629d875b0e723c32a43c2f506cd)) (q (ReplayFast.packedGroup 6 0x563e20a958eab970fac20d85b5088a0b94387557b8eea1dc4366867f2b9230bc623859f0b3230fcabd8c42ab9353ccae48c2f187e311c2d285991546310c4c68db72601572661795bf8b3e311aadec3e92746111aad0caa3187e16742f7855f0a6a310aacad3a32ad9536e2f794daab1f53043b6557b8bee536a88dd11b0936443aaa4c3ef0f591ebe3f487aeaa4717bc90f46d5ab721bd43cc86d4aa230bccb15550788461884a2981c7029e3c62374c7d90bf21ba457054fd86ea10daa6cc7e72ca51f1e21287c6a97b1b2c26053eb882606f218cc19b0632170c9f5542b872e50aa750c5fb2b29140e11f85028ddf0fe4377440b88163a82828c10f20a1496e208925a9d0f17bc6d9495d806225724d4c0571d0d07e60fc89a88af7104c2bd5415826a5052a5ac40d193d51e63b48586a8ef48c4198543d82be50f2a19c76d0f0d4aee1d092ba85ef043417b54018d1211fa214c42907a53ad635c866289ef13dc75a53efa922161a9f5c3f1064a53629d1c3bf076a0cca7ddc09b1f754e660108013015d3d561f882931eaa0a5a9bcc6010f654d161f493449fbb420c0d28fdc9d230fcc7485087a10e2ff61718bfca6c71a1c37e5361ab964dda17bc53d05ed4d76300926d010a36ba98ec67d0d020cca568cad1159e166c6a44ad18b42164c568530183ca077457c52f98efa0ce2820c09915f50bde17b9040865f00ac2b0832f0abd4b760f781e516a548d691a91bc9e2b00fc78a4eb58d0a3ad2922c0391e2a01da91fc4d918f540360c98191201948b602f9225807601d2900c09b012e2c128d0c03b226d1f0e3ca82f50f8546560c681c698a305642c44bfd85c22de25f7cfe717fa0b6416a8bee97fb314416f8bfc97032e0416d82e316f52e065cd82d917012e2e17082db1715421e5c082df171d177e11f8dfe88131024a8345dd8bc2177c2ee8d749517188c5454fe785c20b6c1718bec9d6300647584fbb8dc60f94a5a4f2b8036003c0984ea18c1e050c0de47378e6e57f22fcc5f92c3d3a6e1da87c89d13067415581ca9c633744a009502869f0d3c6b34c21a4ba1e924a5c6832b421bd2479c2f30fed1b6e0a686da90cb056c114836c854f2b0ca5781ae829b053415383a326e11b6e153842c845b17ec718414d829a08b436cc3ed2745134647982190d0e13e2216c8611aa90aae1af83d2818b03144a542a7829a1e54116862114ca109c0e3945303363a8415383f32ac64944042803705290a9e0a684270c423a849a0822d0556359c74482a7085a580c60c8c0d06ea3082216d01522f10a9e116814d0f2a2b8405a842728a6188438088650556359c7448a651d42071c0a7835f09a20fdc1ea934122060a9c383842d1542298436c442d8df635f47dd852d1b3232343719194854f34d47448d551b3234346468ccd188e10b43c7824d043a3a6c15344d1833649441e986db09a20af2750c22d0556359c9b14b678bf61582432c42703361e541fd925124890aae0a682ab1e55134636c843d814604540d7435f86be3a82155c14d15c202d435784270c4208b40cd83ed298e514ca3e8fe7069e0aac5b393ea869f2b841f694c7084e18840e3835b28fa514c05a819b0f2a3a841e982bd050e06bc16692dc845b08b458443118612421a116c22d029a106c1f5844729961124168837307320e8c1cf843d06220d3c31d84d105e6102410e8ae1016a514c3a48701016e219282ac0592b7a031a813c0112b7d40560c881c6a007004400780c69f5f57fc9e14f4d807601c2062c02100360312795cfe705d93b2e82a90770476411a752d015200608ec81346ef8de21cec3d646d99e321b62374c6e90ddd3a860768722845b08b4584cf2b1aa91c8e39183008e9b3f9ca7c422da642053411694f905573f9c174422d96e6077c578414d9b3608b476581e303b62c247a695030dbe0aac379926d013e0244934810b07f606ccada8a6114ca2f847528d8b052a178c0a6889911420b4c666964f27dd0b4e30880bd2c910aae1168f4d1612540c36f8dd11d96076c3a68ea124da0244934810b2b6a0fec0cd879314c229945f08c8d0556333475684232c9e0c840e183d304b20a52155c24d05560b4a7a6cecb1e57078c5b94b09a6c23b2a0a4c40d0e9e05245849506969f0f7c5a74ecb8e9a3552756d2690216593cad74bff83fe30825a7c5e729791d3611683ef0f221d34a538d35081a0e8c1f794a71a6a112c22382d10832105c9908be1199a540c70b926d075e066436f8c8d0122343412683dd05e651e23a6c3ef26e22bc420c81df088e11245b9837329f60b446e895031c2e49a49368d0d0e521b7c64680f501220c141ee9548845b36643a6822d10c3076c5f0422d845a35523a6c861045a4be41b98d5503d2101c1ed8af10e9a108cad58b4f122e21fc7448436969f589c1cd8d348e9b0f6c2038373199a3ab43a68436966b1a0c3a34b1f8e5a03d4a6f4abf8e5a4682550c5ff022a5942439d22d17f5218611692f91aaa298453281e303d2076c2038b7315e22f844308d3510e6485455092371f7614b4a1991c295434a7c6c583f71b32355497c8ead199a2a4468681172ac648f404f85bd15420cc41418c4706f6577a550c3bf1d8d2a461ed83751bee48fc98e48739a6a36646aa83db25f23a846468873084656acb138f63122e35f443f94072866) (q (ReplayFast.packedGroup 6 0xddc68e87691aa61664a618d548f5752143d591ab1a86126c2fb9527236a262c280510b907a1dc43bc867f07023f3c3ba87710ef219ec36686810cfe053405984fd107a0e04354910b22371dd43b887790cf61b34340867f029a02cc27e86a90f3a46a424d8819236520f63b8867f0eea1de436686810cf6053405984fd0d52308c41e911b18360dd488587d72986311a88dc14d18461dd43b887790d9a1a0433d867f016613f435487690ec631343e990470616442e8d691cf1f57126c7d550478cfe1a04892911a907b0534611867f0ee215943ba87790d9a1a0433d80b309fa1d247e683750706306c55187690ec604646218c4d164218343e9883d24ba54e27e6c67f0ef21dc47e745f98eea1dc43bc86cd0d0219ec33f814d016613f42fc8c23187e1cb47e68c1b06ea3f3e8d5849b1f9d3f363b48595188517e63ba87710ef21b34340867b0cfe053405984fd0d5217e48238d4d0e5a3f341bb8d1d0ed243fe2ca8d529f9b126c7e650478eea1dc43bc867b0cfe05343668681016613f42fc86a90702126c7e78fab239e46cc3e991250ec245ba7e7c7710ef21b343548fcd903246d27d5c79d1f5320648dc45f98bf235341c08f9fa35635b68d6879d23511eb63ce84d9238646e44c58fce8f57472c8d584a5093613648e091b513163f322fcc72d235616541c083771aa61da468e40b3aa0626d42fc86ef0f5a17f43d585f30166355469d859f1a9902ce6b68c2f16c233ec6b28c7d1ac20e0407f81ff013a411c0598f9e9adb35b4adf8c3e9adb35b41c08fab1a1935b67d48d6d060a3eae2cf8d069f5343f487f90f10a9618ac6c54305860a34326b6c1ff2b960c1262ec3b5076e205c6e1836689fb1dd43b886cd0cfe05346ad84fd1ada31746c6859f0b2a36646ca94c10bea078c5ba4c5d8aca04645ba94c303ce366227ecd6d15ea16942ce85a31b323654a6d8d8c829b1b3403d814d0ee219ec3ba95490ef21a04abd8c5d09fa1054abc8b7503ca36641d981cf17cd13f669b837709f931760a687710cf61dd4aa486cd1ada55ec35487790d0219fc7d48d950ed231749cf9151228a152c24d8d8d228e159408e880c9f5316642ca8d992986363262ed5491a6e087466884172af23eacaca8d1116ea580c64981ff012e3e7a313c4d904d6317227ed5bd1a210536afe87750d521de432586490d9a19ec33f8fa900f613f42cf9607029913f67d495fd0ee21de436686810cfe55ec27e910b08c2189a885c07b221646ac11c8dbf22ad189e27e87750ee21de434086a90c961924366957b1f5257f403d95951a02167c2ca814d1af645643b48c811a5607fc1bb90fc89fb1dd43b887790d021aa432586490d9a19fc3138fa900f65654afe879d0e5a13f468086e308c2149463191e522b214c227ec6270f3a1dd43bc8fa90a9613f422555fd8eea1dc43bc86cd0d023ea403d95fd2b2a1cb467d55fd8eea1aa43b887790c96192436686810cf619fcabd86271f5201ecaca8cfb2bfa05342c996271ad247443b483771a4957f603d95fd2c0f4564b0356278b261f44b0f55fd9ac21b8c63e83eb2bf9587e6b787611ad156963b18d249f53189c33f867b0d9a192432587790ee21aa43ba8fa900f605348ac94c32c0e422aa42c5cf0b82157a845cc870dc635ca7d4c6272af619ec34086cd0ef21dc43ba807b2b2a422c20b95792b4a341c7d48fab85ca52127d4cb6d190e580c0ff80971f521e747d555a58d9a01ec3ba84172af219fc3b88565023a063489b81c329c707748f5c1e51615422e3bc877529ea47ac84594e2a9eb531c845c44b07d60ba2313c6cd0c92192c3bc86a90eea189c1f594c729c645640a6908b23d5456603d915929e9538e366807b0cfe192c3bc87710d521dd42b2811d031a2034ac795090a6a16f42af51eb83ba2f6a845c7710ef21b34340867b0cfe55eca719131211647aaac7c44729d2106c3b654e38eea1dc43bc86810d9a01ecaca872d2c4d45be689872d1b1d45ae30b9508964b171c31946278c4e1dc43bc86810eea56f2313c7750ef21b34340867b0cfe55ec22594e3164a45ac0a6961f03fe44d42978626a2d758ac03d4b258cfe1dc43ba94c305d2105c33f87710aca55ec33d86810d9a1de43ba807b031a00e4abc95a527a2111cb01853122de0edc592836706ee45acac78d34a9c71dd43b887790d9a1a0433d867f2af6112c174841729c61594a618d0d00f600e4abc95a527a2563cb01853122de45ac59254e38eea1b3433d867f19f6341cb1394e32c57581ca7a56278d9a33ec2cf8d0cac3f31f4ae5c59f190d189e3138078ab1f18ac89a4b25a352473c8de8b251f9545ae8b58239061645943138d0ca2c3446c8b08239237145661f585f12afa572cac744fdaaf619fc34087790eea443c8d6823909fa4562afed4c717a156962b2898d023a5694add8074abbf17dc2af531fa63e11aa845c54b0a9a45ac84595c980724f428b5d1cb047245aa8b7d1cf226a08e48b750139b861da4a2e40818a96020227ec05d202619fc33d86cd0eea57cc17284fd2c0e14ba6dfd4911b7e4f42abdc67f0cf61b34324864b0ef21dc435487752b9255ecafe96072bbd04ae00d812aabbf30bcaef8aa2ac0f17c492f82e90c6e105c2e495790a02580eadd84aeabfb57242f883eb2b96563c22355df8b465682a42c3eb2909) (ReplayFast.packedGroup 6 0x16424b83cf077a0f143409447059e14bcabe82ec934f48941e280590b96016c02e948f079e174416295bd134e1aa4353859107422e04770850f1bd92e061e283cb06e22e04651ce610a1e37825c0cca31bd237c45c08e0c994756fc7518ebf1d7615f41a382a3194556fe2878eff1ee22e0611e857d2829269e1e283cf058a172c0e58e011db23acc72c829f134e0e740dd8b80934f396475983c50796269c77c55bd878a0f3c912805900ba0b1400f87990f2e07d43318681041a3b6492c8beeab4b3c4c24c8f3ca44b125c91249cd939a502aad0c4ab093e3ca2acac4ff09225654252849b1e495656785849f1e1d55ee1e783bd0422085c3438296aa7717542e183cd09fa13faa9ad2571d99549e0c4838aa91f125c9165487894a3cf299ec1f50d024cf27d5cf591e263d6c71987191f553ad63cc879708b23ad2a42c7950e1535962a58d64a84f1e5c3ca86b706ca1db29e7c045284d46ce3cc879523654cf63cc879708b2588a99bc04105064dda98fc2a11975119e26c8466a4af1e643c99256a4e71e644b2c79512c9495e14295d6a48b0d34726520d89463bca8f7c4a909563c3a8e8d1d10942129c78551d19e4a127478751cf894612a478551cb89d63d928e0ceaf00ae3c928d9c6b10e2946b63578714a2df1e643cb81f508ae1a34331466f8cde152c2698462a2c30a7438a51598d2e1a6475551579e5a13ac792511b9dfa13ac77b510f8cd619a478e47af87de1eba885c04f047e0a7c4a7510780ba489287fc6892a45411e1f681ae9f9f152c33a87308d4315d435087549f9b0c74a4c4fab861a04da4a7c699129d3ea621181c724ae488243cc79510f13e7e0e38bd09e470fd42f9953a9dc7109ca9a4dbf883658726b6c61b0832071a6b5c577000d25c633c931e91cf0c9ca474869847225c2433d2ff0aee190c2d6873111ca22ca320c05b00725162104c3430716219c10487130c810826434886711ca1c4c10448df834a041241ec497070f02cc1c345738a9e302a27ec283005511861418ee2870f1aa436743518d4a4cf2189c0b30d525712178c4d9005e237c9e742098e62190c86941e7806a49ca0e8c8e7040d05361879074824f00d41044125870210da059c14d0d021b343bc8771062604940598c2f1a760e1c1bd8add1a4a0f645b081e71ad60ecc5e840b3824a0c4c3ba87710ef21a0433f814d08c20d44178838706f607442b9859901662baca618af081671dd43b8867b0cfe1de43668681029a02cc27e812706260d44092846105e20e1c1bd81d10ae6166419b92bb031a34bc6c5883d0ec60bd46c791cd0fa6422c8f745739b0e4aec57741d18b3e16546c98aef1a620f641d98b7103a22f7a178d0ff05e10d463ba87710ef21a0433f814d0d9a0c4c09284611e460cdc327864d0ed20d44178859f0b46355456a8617031a18dc31c85bf0b82162402f920d13164af49224351a7460dec1a883d916a256ac0e88bbe88c34e8c611846118861da460d857307b22c84ad58c5d83a22e1a230c5950b32311cad092bb187d049e09287790d021dc418983370d9a049c230849b0a9650fc02e805f22be08e488b48578be2550a230c1270eea118241ec7790ee21a049d186cd0c961aa43ba85f12a8653046df94870ed911862308c390b3e16546238c430f5717c4a604127862619fc340877109361eac61f92bb024d1eae340814d06260494178837b0f5634bc95d83508f571dd43b887790d9a1a0433d867f029a02cc27e8313024a0bc41c383370ed21d8c17a833318ba1eac3e98d8f25762bda3d5c67f0d0257248b0457386f60df4551435198360e1c56442f19846353495d8ad506fe34743b4859d1aa504963d587750ee21de433d867f0d9a1a040a680b309fa3e7c18987491a7604946b287ad2c4e1f4c6b5961f1ade56942cb8add07b22d8420087ad0fa635bc30c85330bca0f6c19b80f50a96472c1788d610be218da178c1970f1e1b8c26784d918fa06ac8e6881b05e2217c45d857306a11eb699b91d08f571dc43bc87750d9a19fc35487ab22363f3a3d5d1ad09363ea2093caa32b42169462341258cfe0c4c09387710ef21a0419b812525761b343d591ab0f5a126c2fc91b48f5719fc18981270ee21de43408337024a4aec3ba867b0d9a053405984fd1ada1eac88d87ac8f571eac3d6cadd03c22d823d5c49b237217e602f807686271dd43b8867f029a0c4c6778c0f0f5620f43d685f8907b15941c38ac102322d0c0f394c31a191eb63b8867f0f565214366831319f605343ba87790d0219ec05984fd1ada446c252849b239e470c8dc87ad131634042fb85008f570c4c607814d19de1dd43b887790d9a1a0433d867f016613f4683883d0f56152c6b647ab9a0e1eac67d483d8d9a0c4c67d8c0f029a33bc2fc87ab86f633843b485951a1517e636683131f9a33ea189c7750ee21de436686810cf619fc0a680b309fa1d241f085f9185e34ec1c087ab1aca1cb48d591d10a9a1f4c6b7961f0ec61d8469282f30626215c42f889f0aee44948da47ab83de530c6b545f98eea1dc43bc86cd0d0219ec33f814d016613f42fc8565107a442c3d591071f56455c24d91b300be50fa7d5c7750ef21a0433d867f0ee21b340a680b309fa441c354879d1f561dd40a68377061634743b49046a20f35b4185910f0f3a441a3d5c7ab22af)))) (q (q (ReplayFast.packedGroup 6 0x16b6230868b0f2e1e4ca36950b0e8e0c9c1de8227019a389c778818906060e2434b85c3242616b478b93d911aa4b6c95a838f086607bc79085af0ede15d478f45ad9de20ef41e280d524ae36f44968ecc88c30e2434b80cd044e443c2308f1d0d8a233c98d91151c9e16b42a788671c4d16b678e85d10b86157c1de83cb10ce389c35085ad1de11a860c88187153d11861c480cd0d2e089c230854b0a9a38ec433930d1416398a230c5d10b86157c0668c3e8713033423084810b96170c2e88f130712157c7ac854b0d42217443385891cb215dc61d485d9df23d641de83cb1c6616b619a830d18150e2623082270f2e1e4c345946d2a161d1c18183270b5906a6193950b0e8d0336230822700760e24345946d089a431410a83030b5a033433581a91c4609041248e191c42495c9f882831c6e38e46d48e41005e49c2066c22708c200ec1c4946d089a431418185ad0d2e3bc4a9a824104923a9c76693f129163c6c72088cf263644542878e4f019a37d20d4c22708c200ec1c4946d089a431418185ad0d2e06a22d6d50b1e2638cc77c854d0dce3d6c3b785ac8dcf06242ba885d25bd16b677c83bd0b960f142e18f5d088e18dc31584331a950e2601d8461044e1e5c1de85c30f2a0f2c2e8855f0b5a3c4c7ac86750d423be43738e5910ce0cd47198fab042e382c0c494a3061a191c44494a50ad61db496d833d03de0e22433c05b100306347a646e79df2152c33a8481077a172c1e285d1026a15dca4d81830b121a9434e88671d663d5c1c093f108863522350c675044e4c9c7198e0b11124ad46b78e590aee24ea2d6c5d10b86157c01d82270d2e443c2d68f1d0d42445473192d90b5a089c34b85d10b86157c8878f1d0d424454731803b1e0209041248ebd1dca524492b93f11eca522c3738f6c8d43089c4488895250a235c7058e3b264e3c0412082491d7a3b9492b93f11eca39047b645ada21e1a5c11385ad27ba44522d6c5ad194617442e1855f00760ef41e586a11002398402d8b631d46092474f8071031a0cd49098e1904220c341418b3d034a36c25b1c05b007617541de85c30796090411f8ef11d92495c77e8071031a0cd4711921304220a0c2808db909b206945b14e619c8e090472648018076089c3cc8795100235bc723823f2b2a4c9c7088881250a234472092671cc135be01d92d88d43152c2a78e4f1d4e389c120818d279e3bc22d6cca3221e17442e1855f044e1a842d6854b0a9e3c7c7278e271ade06449e745ad99461a8401d84610f0e4b842d68801a5b2393a2d6c575044e16b445988b1250a4c6c9e5800127cd16b611388010b594b8696c8e66a5af15d475f45ad8076089c97085ac90031e4c3ca804b00b2016c6f08e671c8e20042ba8e4b0b4e1e0c31184410fd91a868878697044e15dc88a889111264a1495a88bf0d42152c23185a7099a4b5a350cf1f1d4e1c641a686a09947443c34b822700ba328cad29115112622fc97f854b0a9e3c7c71387190d420cf41a3939f1de2191c5cc52ff8076089c97092feab4b443c651805d0076089cad292d91cce393c2a592e10aea002496f55a5a21e328c23087868dcf443c01d8227077a0f2c720850f0da2234446d95a5031a0cd410b82110c8e097c141829b0dce369426c8df4ab4b0f141e5836b1bc20acc7544ca38d2e089c11986b72922569488a8e4d0492392c9f8829b1945569634b822727b954d67788f17049254d2acace4b24ae3972a4dc18325fd523e6188c2b0e5a301a993c03b064a064c98fd5ff025d48969ee88e0a1b323447204d6f9d4e341477840938e26233c0494d0580ae34126b5c7990f2a0ad615a949a973301149934b818e0a35ba230c03b075a12fc2304845858e4c7a230d1a100f601d4025805b02f2172c2408681288e089c1e783c50ba20e1c42282cf074214ac297859108c2188c5c090d91dd120ee36586628e1b1e643c986f488c317542e1925708c2140224cc5d50b8613ec06a84f8844f523c01d8227075a0d2c24c91cf1e511266113834b00760eb41e2922500b2172c02d81cb00ba126424d8f130e1a393a24cd48f044e0d2c01d83ad0422489402c82830932127470080d11b9112668e78f12844f489402c948f092e089c41d8b991b4e35ac34094472b2a12646fe850f1e8956566fa850f1e35369ea9d84909ad74744ad24b99844e523c5cc86810d1a47447944b99a91e20ec6e582270076125c2ea85c3042a0a0caca483ba91e489411383c5079e016402e82c50f2a1c4441d8f25134f37e42858f3090770f141e782c50f2a1c4441d8dfd1267141c704483b8f2a1c4428785091e89089e24b822700f51c361e283cf058a3a9c6fa8ecd053e08fc4994227878a489402c85cb00b6072c02e801f291e1e641e78797079607d41138df91d56394c3868f290d0256f433182c51da21aa414f83711e6e0d3405d8b988e1b489402d948f1ca6017475580591bf2172c1e283cb0e1a072c1b9824106860d9c05d8b7e844f128c113470da91e125c2e185d1239e4834a05844d1b4d089e912805900b60174025948f134e56f47008eb31cb21c3414e822707423be2113c6a502f20d0c1138841275606ec6b5470d9cb23acc70083c50b96072c3cc879507961744adf870d05da1abc1ce83711eb6164477c857d068a20eaadfce010a1e3d5aaded22500ba) (q (ReplayFast.packedGroup 6 0x7d4345946d1d6a198c717869103523abc9658ef682db0334792933d1e7a126411383bd07960ad46e284691e8205b47a4946d04265764a39416d9e1e19ac233928511a21ca42308ef71c823d140b686438492090476a93f11d5d11a63cc879326c5118678784d908c21ca478785c30f2617442af854b1ae91186787866b08ce4a14468879d1e9e1ddc7a586950d7d0ad60668f25267a3cf4787822700822b0c10a83030d163d2415a8325026e38ba1c4cf4b0eee3d3a15ac0cd1e4a4cf479e8041042a1a2c06a8f41093222bc0b6cf491e1e170c3c985d10abe152c61a8bf50dc6310209bc66b282604dc942864328dd033611380cd09320e24230816d0e1a3cf434b866b056a3d24381888510ba371456188af064a11a471748e1a4c23d12457c041042a2b0c1de83cb1dee21541248ed5153e2d8a381c22701aa1a1c1428ed5049208fc77b8eaf007608cc5cc957b1e961c0c717488584be1184066816d0e1a3cf433582271e8222147a286d1115e05b40668f410e1a3cf44428f450da2120424c838908c20ad47a4866b0d2e114411382831daa092411f8ef71d5e08cc7a587191c822344a0484c1145522160b680cd071211843868f3d0cd61a5c113885d1b8a0a0c76a8249047e3bdc75782330d663d2c44292251ca921760b680cd0e1a12044d980d11bf90ad633582270f321e5434588e11daa0a146bc8f411b8a1364233888711ba241c12f941d1e8a0ad4757824110b9241e345949e91c3092442ec44d1ded1c3606684990d021c34340816d08c2033424c8481044e1e643cb81f51e8220ec7a2885d0cc61aa43568f4b238223846e2961b126e239e2878dfc91c319c4233888326364f9a42ec16d019a3d0441d8f450da211843388681044e005c5e7825f10ba35e4457cdc509b2219e457846690bb005c5e7816d019a20ec1c48499079e0ef414b885d1e9e219c3c08ef690cf3b543408017042e007c1e783c5047a3abc49b82cb25d521760b680cd1e823b5400b8bcf079e0ef414b83c50f9e217477b8445120d21760b68461019a170c3c985d12666239c71785671e9215443ce8a5290771e64353948482db1e643ca883b12de118449684d309aa05b47a980d51b9105b6433883b08c224b426a816d11c2035442e48e19076219c230892d09aa2382433c461125a134c26a80cd09320a146e6933710cd24b606684990902089c4964a0b8f320f3c1e287950e161c4435982c491c30e240b685090d2e089c70289b91bda1acc1248df1046622147068de11f4e23820b6c389019a12048818a0b008205b2505cdb5047e36c24dcce011bda08fc6f4493780b200ec2e19351247a3d3241dc507019a118424c82270f321e5c0fa893b1ec2134c49b8f570d02290441d8d60926f118428380cd093224ec7b084d30902089c35e892d89823582108c28316c6084491e80b08e070c0c7a34461819a12643cc8793126e3c4c340892d019a3c3c38184610dbe24dc7898681019a3c3c24c87990f2e07d43538663137236f426b8a40937324dc789868103ea1e5c3cc86a70cc6005c10b821511d2033424c83cf0b8635e47a6923d1ea9118606684611e1d0a163cc87930d0e0a1437e49b3807605b602c816c926f033478783890b960f1428385091e3637d48818ea7048208fc7788ecd007623c480a8dfa925b1bd478b4389844e30bc1c4892c88c314246fa43898712033411381f50d02118478787990f2e26cc33186a70e07141c78d44618d021e643cb81f5138620ea1c4c0cd0932089c3cc879703ea118438186810712134c5058c2887131c0c340838901ea033411389372a161e5c3c987470ee21dfc1818f4b1dee1534373493781ea170c2e885671e92154461f4703819a120411384c1185d118606684990f321e4c23086a1ac823d02230c38901ea033424082270f321e5c0fa950b0d421a2c2a68c2b13721182350c38901ea542c0668481044e1a8435e84c10a9a30aa350c38901ea542c06684990902089c3508c150aa230ac260893b126d1a8607a83bd0b86024426a81b7186a2c642a880ff01f63d646048a9d07421c0a1c4c5c30ba20e24a36855f0d4130567b280d51ba92d8e1418174941726dc41d46a18d42282c1c44a9f822e02c2505c0cd28da3d244dec54b187d119e017846692771e643c996408d430e24a3680cd09321e643c986a109a624ec34086f5126f1a043cc879703ea3d9449b86630d4e26ee2838f60927724b411385cb078a19047cf492d819a120426048678a12381242ec5091b491c0e78089b70f321e5c1e283cb03ea1a0433186ad0d520da475e8f75068a3052350c0cd093226dc1138c2909021e643cb81f509821a0441d4389819a126471786a12a160e2461a854b089a38ea350c4d309aa16b671b80d51b510e260668481044e0ef43c983cb03ea542c1c4868b0d02215471d84c1291d0e2624087990f2e172c2e883890b0e38f42ba89bd185a1186a5e8662871338bc3cc87950a0e499c71c40cd844e1e5c3c98795019a0e2434b84610d1651b4a85874706060c9c2d6866b261a204446788d51c461c4c98d92db0076445470886a11c7a524470c8057044a088c1a8833d053a15ac9eb8e390e0a3132350c697222a384402d848108a21e643cb85cb0f2a17443a485751a0a161c4de8c451376386499c80711c7205e438185830715) (ReplayFast.packedGroup 6 0x34c798835701b7142c6fc40d3a206282a005c66b05e2034c0058f31220637e2005ceab22b2051a004c0090016036c0bf879912ca3d820bfc0050a36126449d4147847e392206dc0050a36126406d8f1701aa0a146de80e11d99036e3498005044e19ac35f88d1250a4bdc44080db182a51b42d640db844e1a4c002866b0d7e234494292f700be00ec22c851b093207d49e5800101b6035434382851d6a36d43f98db081b70ef42e18dcd0712142c702400b8012001428d84991ea603541428dc901c23b62004c459000a146c24c87990f2e170c2e881f50012002c7898f5709a61ac4331868b1eb2157c2a5851b0b96170c31a86291ae1002e0058f1b03ea1e5c3cc84590d62198c3458f1d0cce017c11385c30ba2157c06d8ea70d321afc46a92b5028e3bc4120890d1c9e200477883bd0796389c42a830d0ae5051e0028227264e389c314854f030e16c206dc00527e2440c76680db1be9002e005805f03ea3ad4345945d0d724a5c0a385cb0ba2519c595400b800a134c22c851b0932089c3cc87970b8617440fa81a905461ac4331868b02fe002c75e417f8d3205fc11f82131dc905fe34c86b10cce1e643ca86c311a24a140bf800122c2253a151cebb1dc208fc61c41a98352001428d849901b2037c70493371ba506a600284d30cce116428d84990f321e5c0fa86b10cc61a2c15181a91d790a8e002851b09321a64151824118710a8e0fa87970f32116435886630d16001411382a30ea24c4a151c22700661d4411384630a82152c71d93270569084e74188d1250a19ba107c29d2365002600284590a36126411383bd0b8607d401d805f0012199c197835909a60bc4151838904261a2c1078dd4854730e41688701079e0f141658bf319820a8c4dc435985a2199c02f870108b20f3c1de83c50b860d641c482cb1bea2fcc8858ea6871302149a88071004e042c909435985a21b7c1e783bd052e36f426b826919010d5e01d83cf0b960f1449b82170c8e0214038934b019248cc262432f8012017c01d8005044e0cbc3238e4111aa4ad40388179252e15ac9f4420f841e19ba197c00900760014380851b09320f143ca81f51d6a085410982831d9a49942698d850e0a3302109c03b042a097c3338005044e084c6de84d71c82234ca0e42138076085412f86930cce001411384d3283a236c4688e82801300ec00286d1044e3c4c33884d300123b6410982151af2097c4338dc884271a2c7ac80051e26134c28d84990353170c2e8800a80133c4c002851b0932170c2e880090d163d64005c55f0a9635ca004c0050a3612641688701078a07d475a949f1d6649941508cc0800b03340028009001606a4794400b8d024cf425f944702da3cc2004c0cd0012002c7858137a4e63c6a005c009000a033411385c30ba2002c0d48f311de604dc31e88d1250a2204715946d1e66157c4de413784920904109400b835204dc33380cd044e002c94288d10d7e1a548ac82331e6d084e7688d6b1d550026002800904250ad67788f01110251b47114213826e199c06682270b8617440d48f0b1da23904468928511ca119c4408dc11c560a0ca368ac3065e3ccc181854b0e5e118c3718c86841f4a1486c416d80761c0411383cf0b960f14883913700ea3aac6fc82cf00b60a940e580bb1739002600281a9019a089c785800928c2234494280cd1e16002c0b6888128da38aa0b6cef31e160b441de83c50b861744799855f0886152c2178c1e8017033478582270b8617442268f33282638ac2af93268013033409b82270cce3c2c1788dc10082113c36885cb0b861e542e88249047e3bcc7558233089a4b6402e8f371e66394c2c8855f11ee1c642bc854b02f236240048a470b06002a09bc0cd044e06a47858f2d0d0e495c768820f1e5200ec10b830302da0924779844d064a3ccc09b8e2a82db03546e0802f041e3ca41098f31044e5184468928502d9084e06a8dc1005e083c794866b24ae3b44113893b099a0d5c94288d101a637e48818eab047e51fa107d2570d0e3b4411383cf078a12fc72b94471d562114798420da8764f2a0d4c4b5245905b61ab84cd127500163cc879309321a840b6825f1e1e0334792933d1e7a19ac2278459044e1e642ea83d10b96170c0fa81a91e92083c77b80051e8a1b443498e4111a2233c46d92850dca119c6e282831daa09244df88c90e321cac7a58c0f041a4c92002c16d03ea1e5c3cc80cd1e4a11643588663041a4cf479e820f1dee190c0d48f0f0cd6089c31e88d1250a119c6e282831daa001434c8eaf2206035c6fe40059e923c3c9428f3d0cd6113c2e187930ba2157c9e5854b000a118c6208c0b0dc258c2107c0cd1e4a4cf479e81a91e923c3c3358227041e3abca2e9467067a0d6472a8f4b0e321a5435f88cf11d64012107c0cd1e4a4cf479e81a91e9205b412f8f0f0cd6113c11381f30d32084c10782b508c23d143688e4111a2236ca0486e50e321e741c44461a67a3cf43358459044e172c0fa846111a24a142338dc505063b548858dfd00ca02148d980271f524cc2230c6990d7d0ad6109933d1e7a089c3ca8e2f28264a144688e4111c1084e99e8f3d0d3207cc335844f08b2089c3cc85d50f2e0f442e585c303ea4c945cc86631e9638bc35887192826485c7a241a9819a3c9499e8f3d08b23c3c3cc87970f26))) (q (ReplayFast.packedGroup 6 0xd44b842b58be256c211ec423038d089e2c98a50830b208c5254105834a06140824211a5ee129c3a841f58c8e28ea0e8c345054208820d4c677006a07447e7417f81fa03e458d416d98162c4c07d8a9681c3038424f84ab216a06ec81940e181c206ec81c84a32061038685c84a32165036e25e867f288d002e01a9474801317cc3d740058ba2172c11380050d1a45bc00480e102fe3bdc0058541287254ec76a816d1e7a09240d486b90d6e3c947a5858701b506a62c78eaf04923c948e094230e2e3d2c3578f4482db0384004800500161504a1c953b1daa05fc77b916f044e4cf435486ad1e4a3d2c49e8eae80170384004817f1dee00148b7869106960c0c11385cb078a0f2c2e8800b1e7a4cf435486ad1e4a3d2c2c3836929361b9c72a897f1c5d002e070800902fe3bdc002916f044e002ca368e2f031205b47a286b10d661abc79291c125be3d2a0b6c00901c205fc77b800b28da38bc0c4800506960c0c11387930f2a05b476a82490c7a235496d92b5071e16c421584310c461fb47a7416d801203840bf8ef7001651b47178189000a0d2c181822709fa0f346e28f411c82234440788de80170384004817f1dee00148b7869106960c0c1138f490cd205b47a281a9286e3904124800b1e8106a600480e1044e00148b7834b06063d2433483bd02fe0f2c19a8ef70d22234446788e526361cc438c8f4b0d6a1adc7928eaf2382526c120822506a2395419e856b12fd05fe00480e1000a0d2c34685c30ba20c9c5cc8f490ac638bc2a783a1030e2baa0b6c6b10d661abc79291c1047a3d2a070c0050696170c2e884bb139a01ea066c4bb2815012635b878680170f3476a4009801607d4002916f009205b435b8009019a0f340704009801200140b6916f0d5e1ad40fa822702fe24ec2368c2e82ff26ec796416d8092002400586bd03520012070c3191d3e090476440cd9d6e090477e4049819a002628d800522de1a3422b87990f2e172c2e8858f287254ec00493390d6e161c0248c4301a605fc283816d01c23702024c5cb000a1a342c785d122de002435b85870016146ca1c953b0f32115c3cb9339009208446c382b51dc2092477f844d17323db42a78e38856b172c002868d0b1e17448b780090d6e161c005851b287254ec3cc84570f2e4ce43ca80490422365c1a585c30f26141c7688f3704921edc7798f39073e0a8e31a87ec8423034c124817f0a0e3bcc79b857925b2394a0bfcf310aea3dc2069ced10aea3ba2004c51b000a50e4a9d868d0b1e002c35e916f079e0f1406982c70d7605fc108800882ff1d243b2817e8423001400580d30d1a163c11f82111d5505fe3c687930f2a30fc6268c4b1802310c2f286110e0a10442998f311b421efc28294ce81a7172c002868d0b1e17448b786af0b0e146ca1c953b00161af406982f1056a51b45cc878681a7172c002868d0b1e17448b786af0b0e146ca1c953b00160d2c181822705461134069817e85e3172c002868d0b1e17442c3851b287254ec00586bd03ea089c1e283cb0a92153c178844d06d21e243e7832f02ff3b447648e9f02fe3ba2197c7930f2a0c646218c1b189a312c5fd925d0f3d0c6611f82491d450ad67158e211c7a0ad470c42f19e663b947ba8ebd056b15d411f8c4285470a8c0698ee4854719a40698ed11d3e3ba402b823d8e324f9c9a6873081a730fc6c3823f25ae3aaa005c1f5000a45bc1a5868d0056115c2e583c50b86174417880d3097a3d4c79480d5079a372411e844d17320c647ac85631c66153c00582a30d5e3d6c2c38575034a2daa151ceb31db20f3c1e282c71eae0a84662400b9e521e643cb800a847b001406984bd03ea3d4c1e68ed905e23ca48b7868d08ae089c3cc87971df208f4759800ba672002a069c2f10a3600148b7834b0092089c1e283cb2816369c06982a31e523bcc35486ad1e6e0da475583451a490a8e151811f00ee0164505828485470ef41e58745066908f611e94230a0e3d6c3578f5681a70014a0584910d1a174422680d28423141c75d41f5800a00ac36f83cf077a084414b82a303ea282a151c00500561b7c1e783bd04220a5c15a828503eb00141a5804908ae0f2c2e881f505450ad617882b51e610bc600284b124590ad610886df000a00ac1e783bd052e05b6002816d09620d2c0248457079617440fa850b1bf20a8e02c8085269601c496a82951e2a03ca0b6d22d02d90a1628489328423146c0028da7097a146c2e585c30c6a00141a584fd0a3654eca1c8e9122de0ef42e583c50796033442492e70ece1d947a68faf00b2072c31d41a9a5ce0d2a0bfc2412845051e2838ed081b715d462140d39732232a066c0050d1a01242e185d11b55002e2838f5680133b442838ee0800b001428d8499019a0f3c1de81f500121a0499e8f0b007652841d680d302fe3cb414b84d300163cc449b80da80171e643cb800a81a70024066933d2942097c7858681000a146c24c822703ea0a146bc8f2d1b8219c42698467110e23743cc8797283a3cc4005c6a71482198a004c005019a002400580df1b81002e005803b000a146c24c85c30421002e00280cd1e163ca40bf8f2d09a600ec28d8499044e0ef42e181f51da2002c6e080d31d5608fc28189b71bf201641c440d3819a089c0028f0b1e5205fc7968ed10016370428d849900ba) (q (ReplayFast.packedGroup 6 0x12a41068811261a3de471f88d1065203a40c792850ff2002c01f8541166a1eba027d4b9009e1ae435584931ef63d747628e6b0af20d349d682430f05013ea5c8f7b000a3a642e585d10c4e3d74336804f1392233c38984931cd6162c9e08dc31d89124e0e882a5807a402a027d4b91ef6189c7ae869503a2172c2e884ab1e9e017c99f84eb0676124c7b98f6b1c1e162c8719467119e3b1438982a5009e088a313c7990f2e19fc47492ac89ff4f247624243a46238fa0e8cf05000a3a641e783c5079613fc777824303a2016402e805b1c1e0b147628e6b06ce0a7c4b541d183a23b149e485cb0ba23ce4110844527de3ce41108445000a3a6478284ff1dde090ca1394811ef511162e583c51f3d088600b81f70f321e5c251849b1eba3c84356867f0cc507460028e991e0a13fc777824303a239ac1108f39119a21a441f88330d49088600b8e6b00a63c141a183c50796086c1b387990f2e088435a8445107a02cc4fb8662888b001474c8f051dde090c3cc8f5d0f16260c4d688e31e410886735821b000a3a647828eef0486172c2e88f7b0b1615e4a0a41d184363c1427f8eef077a0f1422283cb03a2210445f8221102e3dec1b486a3068a1e2400b87990f2e4024355856b0eaa1c647bc867d0cc610bc4fa42219e0a13fc77781d11086225442092db107e20cc10d80051d32090c1de83c5088a0f3c79c862704423dcc16382a10d4a10bc65546a5800a3a6424f84a309363d3c7ae8f2127da13ac6ec82051ed5189e10d8f05000a3a642e583c5079617447bd83690b0e0d144bf8e3f0612549a110c0570d4a001474c8eef0486083c19e842f289d083e35787970f2a1db42b58485094620f47ae41d1800a3a6412187990f2a074479c80571bfe4dd49a3829d1ee646b47bd41d1800a3a6412188171ef61a8c1a281d10442083c7b944ff910e3b1427f8f050b960f141e5862700b2016c7078e6b06ce072ca3d462789fe3c140028e99077a170c1e584af0c4e01d2443c4ff1e0a001474c83bd0b860f2caf993d10c4f376401c8e3f066206dc18481a5162513fe27f8f05000a3a641e785d5077a170c1e58807284208e471f83311d8a0c24af9805d1dea37640a58f6b053214043138f20910b016ca2c44ff9e0a0014442888728423d743c480171e9e1e643cb88af1d8a07dcaf993f10d6e198c6ec84ff1ee61a143498e491e4122be0028e990cda1a6436288d1119e20cc38988d90fe238fc73580e900b6205c0c689a91e71221e00b88851e0a001474c87990f2e0ef42e18793079617444438ec5047226c44578f7b0d52198c33e931d0cfe3de42af948e915f0f141e5874906d2304a443d5f31dea13fa442cf4f110a129479048859e9e221401e849f101a3ce2442c4ab1eb9201e0028e99100e3c1411c95c91d89201e0c9807a8f5f3c847b580051d320f3c2ea83bd0b86376414c850104d648fa27fcf6b1e9e001474c83cf0baa0ef42e184ff1bb20a6426b826b18f511661e383b90661115e05986ce82ff07fc137416d82fe05b2113cad1044d04e600b86870271089e6a58d510b2e2b4a00fc41f02ae0e4c9074017803e29943d7801708b2296c403822708ae005a433c90b24b515f62be8f7a90bb18643e242118cd60842424c7e729f121163f386f2900f007c53281e512ed0e461c892e490031f9c4da47f38ef6157a38bd0cd0e2e090c122823722951c5e38b823922811b5e15986d68f6f12fc03a47af83ba26821ecc39d07b11e863d0844a8f3f38d41d187e72b151b5eb1086d68f1b0fb436b475188221c1405e94dc8e63001473d854b1d291cbe002807904ce3b5233bc3cf0ced1cae00282908e2f44e411d91768e1b13547f04703872e22d231dc3e90c751b9e16f81ff1f391b963358035048a45b2370c807169d1b0e1f5951a8d633084ab446a18fba4a2a33bc005052511a617284688cbf1f9ca74465b87da110a32ac41b0fc255e2326c4270599190e39f87e71ba1140e20f8157241d11763a28e6c88af046422b445988b2117428142dd83fe0b7486e445788ae11745b3463d87f606da31dc391222116b621395aa8b070fd419a457b884e3b1a2a4c3db2a55142e1f092491bed140e30f8c5088c71064aaa42b5873e556200fc2b5003e12fc23144619b662f4215ad5310569116e261851f0af50ad62308a2f003e12fc9b5845b14360ad42814505897e18e215ac65b0c9a0ad490a86f68713185c2c3401f88c228bc00f845908ae1304294838908b7286c5208a6b08b61f4c53895430bea140e0f1897688b717a422b845d1ec6276c0f481db03c6250c4d0897707663a84ac985f507ee280c52889f11386484c1bd82f3163d0e2600f845b08ba1e4c2f98a1b03b626840ce8388803f007c326865f0fd6140c30d84190c6e111c2f985ef07d2141a281c5050bea140a283c7470f1514163f58637003e186430b86550cbe14141f78447082a557a282c7eb0c6e18e400f85050c2e146c53586550cbe1e2c3c487292b1e0fac52089db09863eea282c7eb0c7214a423145039342073c4bb401f8746005e00f801700e113f630b858889331064a384491873a4d12234c417265d118e00f801700e9118600b801f092e01d21d6c433075910c630d83cd8bea18da1d6c43522e10e2630d85d886b31dbc05a4357884656aa197c5bd24250c6630e85d885e3) (ReplayFast.packedGroup 6 0x37e4729803700b23f8a111c9191b61063e0c78146828b172c1e289aa8053051c0278029028a3a7c0c7c569044601ec152818e844701740a541b7a7923b420c7c5cb078a090a0a2c29f04761a640c781450d8a233c11181b6848706447cf4223a6361e649398ed112420d4435780d2836f0a7c0a2821b079e0f143ca8ee1058e06da0a2c23b0d32128c2548ed11d9a017c01e84eb1dba438c4688833040a36d42768ec30326124a014c04f053e063c220877704861a6411d85cb0ba201ec0bc819103260bb4177858b053a097c111883f108220cc9d59317000200a40018031226e38f47088ddd03760d340a242239bfe088c02991271ca5090e0a38243094612a4151805d00f606440a582a586e2473a151ceab24ee3a9a14fc243000a128c2548e7f24ee39ea121c5cb078a15a47cf418f8efa0a120a3c04f0442063c0a382431db23b5425582431db20014739866d1d3e08ec34c877d0eee1b147728ee911a2233c419871312ba4f0471086411c950a16002866d0cd23a52134d47f0d8a1a5475f4147831e08840a38d6b1db209a476a84ab1bda0a7c2848ed0828f013c110818f028e4f241428f251e8a084c4734285809e08840c781472792084c14289a68427017447c82b32905051e76a8ee1028e084c14fc5cb078a519c7cf421384864f2410942438b96170c3c9879508820a8a109ced91daa1284768418f8f321e4c1688213044a090c0c7426592321a64277418f842609940c7803d0b960f1480a8072831f063c5e84265831e172c1e2805b1f3d063e110821309f60a9402f805d094e08dc1e782d1078a016416285cb00b608942e882650b122fb40c7829f1bf113eea288212894f3acc75584a11d5d099616895a104c9124e2e185d10d910dc62e585d10466162c6e142a5807a001403c8e8b0956172c1e2900b1f3d09a63cc87950d660b0438a42658e5e3d02107c00504ca083c747426584ce09946e642438d0a1bda112c005079e0ef414892ed0ced084e11082251e7a3c4c10983cf05a20ef4002829104be3a2c33c80352be63acc11b9317106220e496482691e52090c0c98e33094a382a134c50922563802121c0370bf1084e11082251e263cf42528221044a3c4c10987990b861e4c2e886f72bba56e46b28f58844b084c16880050f321e4c07180791e1e00d412282251e8a1a4c12191ef0dca133437e8683041a3d22121c00500f20914787803504be231c41988d123de5182112cf0f000a01e41128799078a1e4c9be82430c9e56dc93586f5292a097c26691d110dd089600283cf0baa0ef42e187930449090e1218a0b002e00dc1e585d1010a4034039424380b2282a112c4fb1be5084e11082131e2647bc0028e7b1e2e099c1e782d1077a0a4c63e42138b86175427c82d10442013c00282250ce209a434782a506e2084c03c872f006a5702109c371000a129c12182131d290dc600283cf05a20ef41498e8b1e7a099c2698c80854b005c2e185d509f200141e782d1077a0a4c3cc87970d22198c1528e8b1e7a099c26989ce854b07dc34c91ef1d5e134c51142698efa013a121c671006a099c65c4225800a3d047478f53048a129c3be80171ea600143cc87970d1e3d9411286910d32198c0fb8eb6844b00147478035041908863c0804e841f09a46d641d199961c146cb41b7970232ea0c7cbf109062fda027c0051d3207440278f39031e3d740db88071c7e088479086790936382c441931b044a3b141078350844b07440278f39031e3d740db88071c7e0884790849b0a9a17442e18561102a08941198e6b0afa358a110c18f1eba19fc0db880703a2170c2e8803d21ee50d20dbc18f1eba013c79c81d10b9617440db8779041e161c110849b054a3c82110ce6b1ef60f141e582211d8a0dc41a68c16836f063c7ae804f1e7207440db820f8ef215d47bd41b7831e3d740278f3903a235a40db8f730d3a083c44b817b044a3b1402b82230f2a1c1461942258b96174440a8588841f0d442428ec500aa205473541b7802e35a40c78f5d009e3ce40e880051d321e643cb85cb0f26174435389b118621dfc3318f790cca19fc79081b711220d447628815016616420dbc035250a20cc005872d040d063e0278f390b961744251818f1ef6161c2ba8c2d031e013c79c8f7b0aea128c2e885cb0b0e001474c83bd0b86201c11d8e3f1d8a57cc6ec81b7034a2d7a0c7c1d1000a3a640c7823b0449063e1078f73009e3ce40e884a30d2e001474c866d0ee61b147bc88d1119e20cc98d895d222a143c71f8e6b1c1e063c0748061135208961198ec4841f013c79c81d1041e3b1411980170f2e1e640278f39041e3b1499c86b303ee128c35e85cb0ba23dec2c385750f061cdc3448d631e42153471f88071859083e25180051d3219b411d8057041e3dec4e493d327cd083e02b80051d3208ec25186970cda51fc11288cf067a4c6c107404f800a3a6402782431eba08ec27f4243809e201c71f81d1000a3a641de85c307961744355877f1ef20ce418782431e42159c2a88d068487005c71f80051d323de418783cb077a0ce43cc87970b86174433f86630ac6153c4f4404fa9723dec2e583c5079617440278f21048639ac2c585791b863b141b8834d1a4612a48928f5c8487013ca5c8f7b04864b8c7ae4243800a3a647908679006a07443cb87930d2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39dc73782410352390c0c18343261506a60028e9507960ef419986bd0baa172c2e185d10c82158c70a854f19ea128c3c388172771031601480810d7a031432082230f0e205c0408029018a00141e583bd066633ec00283cb077a0ccc1e785c30ba2473c25584a3007a3c94799807709d606347968563092638ac276854f1b820a649c540c580520204062805f0d7a4fcc3c340c58052031404040db848e08ec75140c58b960f147cf85cb0ba216241e283cb06ce00141de8333241a091c04e84a303163ccc7558e5304120d0c2ca8cdc813b128c13440818052013c2e583c50ba20314040877b0eea027410782230c82162c892824304d23e7c24f849b0352036c0db42699e660c2c7794243800a172c1e28e7f1f3e127c24d80791cf6036e27580da841f00a40628081009e1dec3ba809d000a0f2c1de83330b96170c2e8820f0cfe00f451b94350b0e158c320826901b6090c132d1370205036e01e80db000a0f3c1de83c527da44dc14c8dba8487172c1e281c70ba2161c1e583690b861e4c3ca86350fda099403d898d048509a62e583c50b861dec2e8867f007a50d42b18641038e1dd451b85871b8e0f2c04e8369000a0ef419987990f261bdc25c8635242a44dc08182650487090c9808c0c84cb337c66c859919b9090e1218ea3248a3c0a121c2391d7e0d1c723420f87960314027877500521dec04e8005077a0ccc2e185d10abe341c1e583c506d200141de83330e62090c2a58f011d7a083c7ba424387960f141b48ef11d4e083c78f409d800a0f2c1de8333079e17542e583c50b861e4c2e886ad2be64e7c77a86cf05320dac33f86410abe140411192b1047e3c5c6e6809d0a963d9204ecc5f167a027467e423f9a22318c3718d00841f08e441a41b79dee0c2c7a441a99de20c2c78e4081818a00a40278005077a0f2c040877b066502060278029018a083c02d877b0b861744040867f007a50d4a2c856281030f141de84430eea016c3c9877b047e1e543f685d10b86157c1218081036e06a42178f00836f10bc77841a98a9633d424d92c1085e3bca040c623000a3b247398ee51dd23b340c58719006a06a40408239093606dc74f42438ba2170c2af83c5077a110c67483c5077a110c67285cb0ba24b042c3859519d5083e3c9804f0ef600a411f83c5077a110c2e585c30f2a17440e387750b161fb431a820f0abe090c6728ceb0b2a33a2121d1251a1617443bd85c30abe00141e783bd01a6090c132829305c2316c2ca8c5e84cb1e643c9867b0de9090e0028799079e0ef43c9883b048619ec27882910ded090e00283cf0baa0ef41e285c30526140416d95f705c2313a107d3ed044a13ac1078c62847f1dec11180390eea22143bd83c50b960f2c2e8836b0b16449411085d10b96162c1e583c506d608fc1de8443000a09941218e431cde446421793b31a3109962e885cb0b160f2c1e2836b1c9a3a8c3168f02848717442e5858b0616398c75e8f75085e0d0c2bc8d18847f00147648e7306163b92111c005044639dc74a830d1c29088e996830b061e388a107c005041e39cc6da826b1db90886356939e831f0d1c75f4147800a3a5c1848e3c828b009c04289aa80ef016c03b40c580f600a40628f3d000a3a2c77c83bd0b960f142e183cb028a06341988e33242618d4184862919f22d04ad081a5102e37247ad95f31d660da41a28cde828b0f142e58f9f0052031479e80051d163be41de85c30796521c7898635032a18a491883331eb20c2c68640c5800a0ef41e580c500be051c0a28331023601d20a3c05f000a3a2c77c8309287e38ca0a2c3bd0b8617440a3818d1c66484c0a28f130ac215346834147a87e0652062cf29000a3a2c77c83bd0b860f2c2e880c5031a0cc471992130612051478985610936153467a41459c66001474583cf077a00f427584931ea613b46e48299034a09ac59340c59e5200147458ef9077a172c1e283cb0ba239642c481951f3e15dc01c849b27a23c4c1b38eb324620d0c1998f5906163372014c04f000a172c2e185d1044200a474580c51e5201ec2b481931cb216243be83a11c6615dc7ac8563061e153c68140c58052088402781451c02031406b8ed8818b051493984410ad20dc406241458b96174419d86b5224e15a42c540c5879e0f144a84029831e00a40a3804f018a088c16883cf078a49cc1638445028a064402f919e844708fc002877d0eee0a144c582231bae3afc1328e96844749cc14282d1079e0f14163823f000a1a5436088d1048620cc1118e6e84871a541e782d1077a0014148805f050a49cc46888cf10661c4c6f193c104d2083c121829f12324c5c6e9800126e90a7e0f980051d263a5415086d10e32271ca044269879e0b441de800505221e643c984eb04d21bdc899864706763792134c4a91b79090e0028e5d1d1e064448c8ec31b990316014818f05a2051c02780c504861df414291cf22b208fc002803d094639fc75586c111a2233c41987131232378c6e08df909da4dda121c225239d0316014818f009e456411f80050b960f142e8877d0eee0a142c3826911a2233c41987132636090c75f8e971e6e378c2ef88f512324454706829d067a375c7338f430189090e121823f800a091411f8e6e848717442e58587000a09a446888cf10661c4ca408e7f1d5624646f193c11b82) (ReplayFast.packedGroup 6 0x56d494181c7010a005a23ec3f91d721bbc94386eb009d01de35792870da601da233c76317b1111603292ae871b4c442ac87468717185c247432da24652ea145c04105160cb4aae4371808613dc23f86890f65005e00b922286d3005c3744351802e541a0fdc01703f50d3600b95ce852b005c14a42a5802e1ec2151c0171d590a8600b95d2853f005c7464285802e584a133c0170dfd096e00b8de6848b005c78c4243802e21e2115c01704b5089600b92368427005c69941f9802e07e2104c0171331081600b8bba836f005c11541a9802e1d720b3c0171115051e00b8166826f005c94d4133802e4a7204ec0172691020600b933880ef005c099404f802e198a013c017004d00a630e87610f89002e01e84788003005c000800b013a01dc0fb80810d7a00a43cc8797026e1e1c35b94912026198c0a286850d2e051c0278e4d1dfe3bf488a93d31c81051e3ca9260826f005c0fb87990f2e1a2475a9339026e05160028ef3048e39fa09bc005009e39dc77f82451d92084c2878df0809f001412382491d2639cc109850f1bc9000603b93c90001012e731830b1c99000600b800b013a01dc0fb8081005200143cc85d50f2e172c2e185d100024ee434b8049009e04dc35b866311c619941119395008e233c98d9115090a390c025805126da0d94074818d1bca3c6495141378ba2175400285cb0b864ee402485871859013e03b80010ba2175400285cb0b864ee402480290102002c04e86bd077a0f2c02787490b0e33dca3b8786809f01dc00080050052002c04e81f70f320ef41e58e970d6e238c1998c06809300142b585750aee3a5ca138e42800300a4005809d000a0ef41e5800124620cc46038017005201dc04e87970f3207dc00580010d12198c91885d10b961adc2c380492902013a080c86711f9013e77983091c5501260a38f028003005c040802900ee002c0fb86bd0f321e5c00086850092198a000c029010219b403b809d0d7a013c77e8f2d1eca1a5c9ca830b11a2233c419931b0f0e081c88a80011cba12142b59426809f005c01480810cda01dc005809d03ee172c1e2804f04d2088c34b9395008e234446788332636081488a81011b72393403380e9028904061858e6300ce5162027c00507960ef40148333013a33ea005c09d00ee0204014804f026e06a4336800b1de23c2c1238697272a234446788332636236488a8e270c82393a005c66d00163bcc34b86bf0d2e234446792852636220488a8e230c823932005c247293a19b40058f33020223444e4876f1e6d040608081b71c55002e1238101293a19b43fe939506062344942800b0a8206dcaf98208836f172c1e281b71f3d08263cb87931c7636a43a384670d0638da0dbc0e9031a00e43fc41a9800a17542e585c30ba239ec9dc80050b960f140d48e731f3e2f444d582b30fea48cc75441a98d2e19ac0028e77077a0f141688249272a20444678e15263644542218e43031610bc0c68aca826f4f2403b409d80ee02040d48029010201dc0db81370e5200141e583bd0666128c25593c91cfe0274792824709d63cb41048f310d26438c4688833040a57cc6e04209800a39fc6b58ed1044a099c63141b7a792483209bc1f7026e483478084a91d6a1a24778413783ee128c25584a9026e06dc10482431d6a455c8e742438d121a0c78b42099e92472c78e41378952128c0fb82091d6a04dc34492731ed9082600b87990f2e473c7998f310d124ce20dbc4a3000a1a4c9e491cf1e6639fc91882471c56438c96688d883534f248e740db800a06a406d8e768353001412382411cdd063e80e807a818b52e42c44077810200a402787930f2a03140d4866d01b6063c320876f00ee3afc7518e190d2a23640c48811106e20cc7d18ea7256a2344215803d0d121b143f694350946188c2a08eab036e16aa03bc18f0c820ef40d480db0d320824711829f006200f4249868900ee50d40bc81b3048612ac77b911b09da36e462990e28487150433687990baa172c1e2879328fe26ac46888d510664ad446385b104be188caee93872c7508261e583c5031e190400283bd0ede0da40d480db0cda0f3c10482431c7a0a1401e849300ee0a842558e2f09d613b471b82991b5209ac63542a1878a34145e88e2b2b56449a142ce2709523492121c3450ede38f2104c6990cda23640c48309102220dc41992db11a20e2ca3f834509561dbc7a58f1f09d6438c006418f878a06a406d85cb04123a8c7238183031e386491882851d4d063e46c8309106e4b6c1c5876f031d08260d480db041239341218e230ede4c3c781429f9c46204477842438b960f1491882851de108262e583c50412090c70892311c9e0a162548f9e848723640c48309106e4b6c1c5876f068a399a104c66d0b9617440c1834300a61fc44c1894d107e2104251883327564b6c46c838d0ede162c1049231224e38aa104cf1f0af2076c00341a9800a39bc34c8e77048217542e585c30f261e542e881a91c86190470a8189102239ec01e8689286a15043b78e97068a082446a90e31d1e4bb42758dad041f037c03c420984824b6c95a838d08561fb4311847d0b564ee40dbc56b271906a634c8241000a0d0c02989831cf648c470a88ed0ede15e474b40c5810200a40028285018a39dc73782410d3206a411186411c864efc3f841a9800a)) (q (ReplayFast.packedGroup 6 0x1ec60808b5088cf1f7c23346ed8dda39f23d7c4b526fd1eb60028e7e8ef30014721426b800a39ca130c26b04c11d76a3e8f1084b7501c12d41b7883a06da150c41d05411cde1f396148e63182c826472f88224bba38ac411244d1bfe20d87e105991ba67a1959c8dcb4aec015845c8da7564c00a467b8f26590a2a1c2f30a8519861cd96188caf1f445fd464f87e20cc231ed5730c6515f63ef82cc8047180431e401d8e0a02fcaab40158046005400e8070818f24fc0ea899c8047008c2be87cf0cae193c1d18191018e186433093070169031e50b80c714cd198636986e5130d193e32b857d0cf615f43e786390046193c00a801d0cc217bc3a387b70f1519ee3e786e88caf15f43e78639004617d414686372982171c32b864f002a00743308075029612fc75087470f161e0c1cd876c8afb15f44e08023002a007438a86ff12e60a3433d872f0d5601d233dc3a30cf51bfe38a857d1382008c39887370dfe256239bc7150afa270401186570c9e19842fa9215051a4a7c1fb94c10e5e1d1ca53876d07461e12398c42b05c6076c3989215051a1cba398c97912a6251c1c083b31d0e25544b384010a151c563ef87eb0e2a15f44e08023002a0074397852900e91cbe50b8a6705c627b41c08a6d12e628f42038f630a16275c94f8a4c8e2b008c533936b0afa270450b82e303b6267430d83b311f64e744aa895312ce10041bb850a8dfb17c4a7f457d8afa1fac0f18a168afb078c0e780230dfa268c50e8db3074615f237ec1a30dfa279437fc3a30dfd1bf60e781a30dfa0dcc1cd83a313ea261c1798e872c1a283237ec9c10046193c00a86610dfe261c1d98db31d0e1bf49b287470f5a283237fc57d0dd336cc278457d8c72008c32b864f0cc216f42be95c50f151b960f1894689e326740e7897283ef17bcaa140cf8fbe1932063c7d314d900962f7863280471f942f98023019e0feca81959b004a36ccaa18639036a13c46d78e1729f2267406381db1419031e1fd85f30fca53040fb801d0046031c6d795d51c2e0b24a7c81db1422287c50386d113bd0096067959b004a591a32ec1990c261b12067c0cf0dfe19740e6893e8cbb033c48d81d50dfd0d8e2948632819f17cc3f28db306c6550c37f86e90736560439780cf083a1b92067ca1f0cba195c00e802313be1c540678705017e40a2397c1db0dfd1ba63f285f3298236ccaa186e907461b4c37f4719a12e3e0237fc5f30fca36cc4ce436386c6267237ec377070227d21b1c3630dc91ba632b8015003a009433081770eda0654b1281308dcb38d4369436386e61f942f98657002a007401283b5299a4a1c09886c10c7206540bb83631c521e22369c1db039e2562368c5e308b51b260af945a8d8b130c9e646c18fca5402359c61d2c791aae29486388d3b066c3c983fb24a10d9e3e88e2c85fb0ed41b34139883a094c165819b07ee0f4c17d82fd0272027c05180268d1f188ca348ae2866b0bd41c983348afb53143a345698f1e1794438455188464a0a28cc60b0a42120c28c4101820234742a885688af718842bd4551820234742a881e91591159e21185088aa3040468e855103b62efa2a8c6771a7217d40808d1d0c3623ec31b87cf0fca34dc2be83b5084652a46538e2d0aa231ac29485668afb17d430d86370f9e19dc69c89ff2506071ca3e814f040a31ac7168ca7048a2a842be8d2a8cef1f7c14642718c2e1f9431b41018d3a34d43f58677177e1a3c1d183ed088e112c20d84171a72329c33d8e171a6e1aac67082710cee2efc1f681d5159206cc69781011bed1aae33b8bbf07da111c225867b077e1aac1418331022e1a3a355c6772ac652ac9b8467b87da1e82138c67b0d3a34d479187cf0cf6374430083ed0d3a34d4909832101ea52ac04887292a061b7c3c9819b19c21aac223844907a60a1c1b982d1049631ac1ee8c1b04e207fc42546ab8d3a34d43e7867b0c021aacacd94c124be34bc698859715911aae20b867b0f9e1a9670b82e88d3b19dc0ee8bbe8cf734dc3e78677177e19ecabc868f83aa2b2233dc677177e106c20b8d39194e02e433d8d2b242a31ac16a871101961c1417490228cf7106c69c87d11a6a1f3c2fa94c11a62105c6538677177e17a422dc19908b519de4ff86770c5b0fb42fa94a90c5a484a33bcd350cee2b2420c83ed13fe19ec69782130c3e166c6984213a44251f4109467b8cee1684564467787da06cc6db8d2f0b2634c2331c53d02c6162a316cd6d094e377a09cc253058a493c09c82908c4f0e840ca45f98c321f8c20d87c88bbf158c447855e8afb17d42ef86370f9e130c2be8c6b1ec617e22bec7cf13fe08143ef8d390afa1d44653457d8036208405187cf04a616445df841301765374380857d1a3a105c17281f88bf31f9469b45df8a3618d22c8c61b039115f64ff81ef03b607a469a8bbf1592186c0e482048acf159c2b4c1ef1a69159e69c8d2b0a3e208404f80a30bea0b6c20387911a5627fc0ed81e9177e2b2494f82951a5e4f842f180b70c221c1416988470986228c1d8887129ba14cc3e794e68aa31f4c0f18b511c5a31ac054852a8a13186c9418017038d13fe30b83cc851b17d4ab3427d84fa0a341e944fb984631343e98c4a89df186438844b980de01b401344a7810a00fc00b44a1a4420ed40da44938be6186c1fd92132952) (q (ReplayFast.packedGroup 6 0x28c44b094f11449225e3098a58912b146c9b588cc8a27115422987910c1a22ea26fc8950a26137c51081f7141d225626f8897149e22f44be936b0a36065c2f7845508a2114c3f594c529b236cc3018a73134a1e3c2f68894917b1864a62489789be225c45e957114a922f63f5898d09260a344a2859d1465225e26f86132ae2297a26fc8cd112e1fac26f861b0c5a52ec4b444df917e225c24984df131e26544a4898d1179137e3f5849311be4dac28d88e10bea0fb44c6957929d2137c51348e1912e25d246fd36b0a3622fc44b87eb0926114c05d81d517a220ac48e9551125122fe44b861312da2924316898d132e075449c44df882e137a44bc897039e267a44bc8cd0c361e4430987eb26d653146d9851b149217c43068897146922f62ce891e915f1f946d948978bd6225a451c7eb0799225e227845508a6065c04c88968c27185c30985f5115d17a622784530bd254a44624613917a185c2898493089e115422988bf0c261e44451895b140a28240cb85250132137444c86111175228e451897491bb26446db89308c27144c46e86ff12fa184c0e78db7134923764ad8a2103be073c49585ad131123362898a18919317cc3f48636917f176c31b8513117e1fa44ad85eb141122fe45f897b0bd6290a309c61312f922f630b85f1115f18dc453c5130fd62862451c1df039e25046db899e911f185c9e34731826e009c23b85608a2b00042ec4513911e28fc2f885132a8629bc28a8493145a1484229861b246636cc50087cf0ea2278c21185512b5602dc52c8731114a2fea2d1c8a30b46167452448a3926a165449c456787ee208404f92130146159a447c515099a124c0f189750ebb14ac47d433ba74a16243b2833a8a2b076c4cf44cba7c61d7475884ca8a2707a44a044df88a627f44f080bf1056530452444938a26114c26f851b0a52145451f81e312ea228c537888f14d2124c21884230f9e1d444f1488f83c625d430d84530fa61d447b189e313b2108c2a8888f038d228e28981e30cee25d2447c5f507ee208400a921289bf137c0f1851289bf137c4ba88fb133d145626f899e89c723143718905113a138a289c8cd09be146c29485150a251f8e3f485f31b65144e50c8a3f089e1144229899f1bbe223c05b85eb0132137444c88a10a26182c3088a5f1b6e184e0ef89448a2b184c50c85b50e0214a428d84df08a2114c3f18991148618b46ef878f12c602dc0cb85ed0a2a228c438860b147236dc0ef89308fc716d4380841b0fc6146c26f844f08a2114c45385eb0132137444c88a10a2a144405b860b1bbe0b344cb48a78fc6137c447828d1291223e31689748c27545450c44df89be184c3ed8a6e89bf184c3f284df0c2a104c30985f30f36114422986390a3614a405d8513114e20bc0de94c1111d137e26686150f22184c2f9819908a2114c45780bb0a26228c453889b10e220bc2f585e303aa076c45e87e92982137a45ec92b141e55044ad4897a7021372309c8c90a5228fc46485290a3629a444b861303ae22f2464c8c90c71236e22a84510e9e15fa464c7eb112e075c50c43638be20d8a44bca6903b6225c294936b03b6286244bc613112e22be28f8a3e912f066422a8453117a282449888c9115e225c2b488a2917b1e3c0cc844f08aa114c2f488bb113213740488a19295622f2469c5f1254123369b58a189193263445ec8bd117f17b42f48962917b1e3c0cc845508a622f440288af88a2114c05d8512912f1e3c0cc845508a2114c51a85e90c26225605d94ad117922463f1863689bf113c6ed83ef0dbe137c04894ab12da247420594a712ad223e5218a39081604ec0ed89fb12625604504488b8c3e5422443c0bd01762e9a13dc27b015d160e17a858290e3114c22a8870910b0fec30095b291072ee40ee8d1a90f3186c1a681c690df0fec9ae48698af215d4852486784b24af2425c3f70369211e179953c9087094c1674841877e495241fc7df10b9129e85285752151005600a84a68973005425c4077802a01da23ec01508f9159e00a85668a1300542844139802a04e2109c015042518b600a862c802f005400b4369802a0da21a8c01506a10d3600a834c852b005414a42a5802a0a92151c01505450a8600a82a0853f005414f4285802a0a12133c01504cd096e00a825a848b00541224225802a0892104c015041106de00a81b6835300540d44167802a059a0a3c015028d04de00a8136826700540994205802a0812027c015009d009e00a802684fb09f410a47cb8b7a071a3e2d04520a608ec83246d3882248aa278c5f5274d0d869d19195066d031e1e185cd0f95005600a8a1703de078c0f48a6112e61b4c49f401586c22984063801509e1031e1b08a610da6031a1b0c1e503d607744b9893f133a36dc4c68a570b262932063c0c7002b1fac2318014845f51749f7420baa3e08bc3e241fb841607ea1aec36106ba0f4a37cd3992c8d0cbe19781c6861f196437c42f1861e0bc241ec4bf095d20ee02c940e906b02ccb0745bb8bd2130c2dd48318dc652da40bc3fb26f1201e009800f02e51eb607a81aa8103498404042a1872a0a8213ec00504f909a613487ac88c70fa423147f9833a4c62337c4a50cdd1b261bc95108d3b0e6c36446638c3e198a249c69d09251fd61f59600872310541c841278cf2049a3dbc61527d5) (ReplayFast.packedGroup 6 0xe360ac86b286e3106430f88bf0931072e0ad80a48373187c0a381ca811306e40448a6285ef1d1477341ada5fa15fa044c975035a0bdc0d6847f011206b45348371075207745e8859f13290dc604481ad14d2113c1d483ab24d249b4085838d0912029429183710c5607740f791e50fce26221d5c3a9037249a4936810b071a1224052852c871b49a41d7838d075606342c643aba4da113c228876f0eee205c27b83ab23b2468c880830b0b410ea6934926d2b6a56b4085808500b2009a1c6d503089e114493684f70c564772052c0a1014a009a03bc7c100ed06b60448a6903d655044a0412383660ed4ad54089824606b404482f7871a2502112c3750a150226315879b01120fb473a844f08a218a411289450dfe1f8449c834f29d216645e8891f125205c40a190b1216e12b485e42258b4a166c0ec8225132e1bfc4d242258bce0892044c79b05ee16942cd81ed03b22814509808913110bde0f7892a844b28cc0448a5e835b07bc2f0845308aa1e3c3128123044a23f445d8199035a0bdc4c6959d075228244c48aa10d0908960d6862b0bc208944c681b302320f543d187291ede07bc5048a131cd2166450243a983de2882112c1ad03de0bda0d6c6290c5618942f0878f089e115422983ff035a22ec44c84dd0122144a0d6c1ad0c4a18ac31483ff0bc2128436f85e9099a0664112860908e6066411294390c56138c021809f0752184c4ca43a98bc218ac1d487a30e5237dc4f7811709b518264e989dd1302164c2d689d4844b4a7c4c681ef139506b6312862b0c520ffc2f085e90f1e113c22a84530c12024426e8899113a22ec0d687a30e524a240cc822508e729544d285931bee297c45689f2844b113c0cc8473022e48f471285bd0a9e274c4ca809f084e0894763447388e6293a304c62b0c520ffc289d56308e6567452743ff8bc217a42278453120a227426e80912b3a558c52785e113de0ffc07a81af07ee2762271d59d2872558c0cc85e109c6144c4c0898507ee55341ff45138b26109cad58a5889c756744e9899507ee0a649f181af04aa045414a44db87420cda1ffc44f08aa1cb46fb932b0aa50bde17b83ff0b5a136c30486ff1311136e2d6861d0bc21e3c227845508a61bfc5078a09131217fc90a94070332272c4f388bb0ec20f9439688a911fa154c3d180f50f9e3a6c90943ff948a288452a85ff2502167c9c980a109c628ca17bc2f70caa297c2c98a548247048c1ff447f94b2164c52743ff94b20ffc23f85930fa218a428981ef09b5144e4c68a4e89b7283c504929f0bd2272a23fc59b12810ffe52c85930b3607bc0ee84db08fe26241ff898d123d136e9409403141e0464495447f94b2166c2cc859303de18a490a85ff0fa21784227845108a6029405084db126a24ac497892507da4e4c23f846d07ca4d6c09985c72bbe1d4439489270f4621c447e80691e0e144a26dc0a1014a17fc14a84db144e0bdc9c984e3821612e226dc98d0366046450283b528825782250c44f08aa114c26d889d120a06b43d243ff932e164c4ca42f79426164c507412382461f4430385e10f1e115422982f7131a06cc7b783b507aa1ca4ad587a311fa22ec0cc81ef13110bde09187d10c0e293c17b8db702b256acad683b507fe108c45684e300ca032404281b50b7e12849d244e38fa2181c2c684a18e921eec48788ff1bee07bc4f342f78b3e05e43e884a1022e0bdca0395630122138c1ce819502ba00dc013809f03ba113c46e89810a4e20c2271c2f703ba263cab18091280e1784271809f097112863e886070bc21e3c22a84530b4237dc25088fc8b4307744c244a1917606644cf44739bee27ba091c9410b4a16840918a4e871b1684527412383b2048c453899e82471e6c46d808903da2812044c61f1cea14d42fd819b0246487c909856103621d041da83bd08e60e340e38089028d048e30f85350226048c2508e51028e009c244888a8943187c29a85fb0336071491084a1028e0f14a3248db83da2622369c24d0da517a637185e8919b187c24c841924da49a445fc015038d22f67a19280915b056408b8626914f187c23f41118a7a058c08890f489c7113c2298989130226443eb84e2912f422c3d2489583662a84ace83b70142414414a8027076a01640e14871884609140e147cb8fce1b6a342c0a10c270a549f140eb9ace10641f6819b2a06584413c82e907a603ac12245e78c4211fa2c1c13314f115763f686da88ff0fb420c821286e30fec30083710046011c2ae847f0d0a205a1a6c34d12fd0e561ca85828b4710643e5939289bf118c1a744938372298a146d3e324da49a400a94528373168c0dc88a709be124c44b859514660a344b045a38372229c46684df0a82184c24985e71452297c30c9515083629742d186372a0a55f42f889eb07d628e41f189d48bcf06e44538493117a28cc30c86392b0618da0dcc4df112e22540cb85e703721654306879110e222b446684df0926263c6b6813511b6165c4fc83b3125d06e624981b917a2225c45ec59509bd225644a85f1114e225c26f8493117d225644b84df092622542ca8a24912b225c46684df092622540cc88bd0c5a16544c748bd89be124c2ca8960912b22f444b8895119a113c22985131132137404894ab12e922fe2ca8460917b225c26f85e50bc6229c24985950c72)))) (q (q (ReplayFast.packedGroup 6 0x236a101c09f0405238e0ae805f0b1123866a28d3f1bee339a1a7c3c128fa02720b1c61f084648840e3816304890116022834f29c5151610e872e869f0114409854511320d3a46fc05f0b19236e0a980269153027c1484545808a204c022834f0a8a077437f875f114f2fa43e88be69097054c08581949027188c9b8480d813a0f4a3afc7e72a6515160ee9215008a2f54022834f0dfe07745d3859f17d111560f78bc8869f07740f78bc9008b067430f81690ebe0fdc90a834f0846094c91081c7018211540a380a3024206bc42580450b860a641e994b1293111462088450869f151420c8db70ebe23341fb81eb101a1f3c2238813069e212657b87d115e920360f58545101a36dc37f8af6901b07ac2a2880d0ebd204e30f8419038e058ca3e819d024202747a1927f208e170c18d480d9b6e485455b86bb8b3e2b8a341c09f257a170442545458a8a4d7a331c59f159915163af81ef0c56181421e95ad0b5a188c2a28777259e01640858027010a49b43f645458c0a1d6c21e88ad2b5a056409183f70c3e151496780590216009c042926d109616fc2c4880d0f1643143a3868326cd181621e95ad02b2163433193a500ca16fc01380851095151621e95ad02d255ac0ac861f0a8a1804934926d1ba24c1c23e810b013e1dcc3bf86bb00ca009a2a2c3732b5a05a4ab588ad024616b490a85dd1026357c65b8d471a42353c6138cf30f1e0bcc3968df7043a181426194df11fa3b042a2481386e622b4ad583c1024648541fb81691026229c42487732bf64e94341853b0e8d229e90a88ad1026048c2ee83732b5a05a405b815905a222a445387730b1a4e9403285bf26f6212a454cd17195a307410e82a89093177442488a7914e0bcc2cf8c9e909335146568d3f10923072453c8a70b3e32d2453c6070f22167c65784c30e5a37dc7bb94df11fa15162a288ba90930b6455f481399ce167c64c475f8ebe1f660f787c783ca2d6a154c7050552496a3afcdb70e430794377c1eb14fd190e32181d1054a1b0c4248e1707460fbc3d046c383a21f9c152430f87a60c84a4c88170c960c3a321c2a503a20fbc321926929b25154350c01b001e04ba312c039263d008e300802281d756d430093930f261f9ca6c864301d6591c0749092854b0a9445345fda9e218e2152c8a909260742033c0670589080e051802684030804101862480471b0c21283fb03361e4c76d87d9054a3744a8187350e7607d414f822b10260c84180939900450a961fd87d91ba217f415287350d411b0e3ec86ef08fa3ae4350c29f0ebe1f1a089c539022503be39080ef0a7d144e37886eb009d074636181d105a2144c92f86a103a1229e46d8d528d431a846a946c383a21b0c62182df19151b0e6c986c30ff707745ef46c38a2622a40e882d10d851a16211825307ee10f41978871048a0a54a449220865f053c085832e8c8b1064abe41d183a2365227bc5f10c5e14a428a43878f0a0e1c3c544e3a69e4d2a0e8c4e30d0a0742271c51309ee138c32281d10c360e8c3f5861308c653143fa85f11af6342c6c383e31915191627b84e303a21914342c1cf17bd19163f58513074653d20e8c4e309ee074420b85130fd655e45b841d189c6144c27b81d107461fac5b883ed242a1e82309c7eb1b650746271851309ee184c3228b710fd60e8cac983ed294e1c44065828103a240a46988d0b06ee310a322c61b0c5a10645998b650fd655f4a62956d07d62dac59f87fb1659184e20d957116662d94abe83eb0c2513de28984e309ee1a146a981e30c8a236c30d84232442071c060829515422dc2322c64503c6236c5b88567114d1a1633b868490630ed47a144f789ee1a163428d5289ef20c427b86451aa513de41884e30a26237c27b8c8a91bf17d490a82050032006c6a981db17be4d4c46ec4b90a55236e0ed8bde906319dc271cd9303ca138c5b84629823a0652271c8db03ba138c5ef8513115210ac31488311132229a46dc8a903ca2dc432a8512917f21c42e3810b224122a66c981ef1aa510f61fb843c914f322c7b18d7a91330e8c45a46299aa6364c31481e516e118a60ee8629113122961749290913b029494047c18f820c0244ccbdf0a26222e1f682e92a3518a628992150caa18a46bd4879a4ba37da314c4e31b2e167c665449185ca1242312c6250c5120c62ff928115424e4c050810b052a21c23ffcb4d167e0ddc58e4281817602f45d1427584ea0a041e947fb8e5a55823e0c6530cb21ece38787cc8d6b045c0ca46b3822a028c82345138a262bba350c2e318851a160f18b708acf17d42b346458fa6365a044c0890ffd18a604486448c4b02243fd4613909e2cb2289c1e90a2517a63e9859e8a272bbc28985e88c13060c7e545e983be2dc2289c5130bcf07545ef45a58982020e35a80828a27144c3168d528b430914af3440985e61022289c5131b25167e16988a524b514768f68e892c7e0c02289c1eb15dd13de6658e2d1b2d138e3e88d9689bf1f84a6544dd88361f84aaa44db85ea5952250c7e109bd124e2f988ae88ff108c2a881c7029e0912239c5f52952484c01f841f10f202149414455a4d20054936445388361a82228c7050a3a5392218c7e50861113e3f594ca80cf03b403381728227044caf043ff8fd653a2044c08903ca124a1d5c7650eb6013a1d4c6f10f65) (q (ReplayFast.packedGroup 6 0x191c935465f82a258a230cc22f0b15184689a844121f103ce1db80f2857b004c007817685570af415545cd8b9a1844123823922cd1846894824121ad17368e290f904764532063d3bb1e4e1d1a03bc5c50b9a01dc06342fd876e0bf217dc2fb021e54722ddc39f07de1ccc39f88cc80ef01dc3e4433b867656b22a9c41f283d14461c98184899f101c43943e38702142a0c2c2f52be10436086811b004d0026578818515c6133c004862d0c2e154c4b5939715ea1faca6094c508c616fc53f8aeb15820264261861107c62d3c556881b2996242c4508511156d154e0678af6899f4bec00483e78c2e228a004c00915c5076605d840a801300240e881d915ea0f9c57b84cf12d24bea267c3ed0c5a2a4c3f594e91592050c05d801d0f6e2adc41394cb11363a0455643e7aae24bec30d85ef1121076600481d10fd62bac57a85e30a661e3c30c8af70c1a0764316846314fe2b041f3819701321cb407f8b4f1036207c41188bb115624242a984cf0f4d076630685330fd64bec54983ed0332104ca748ac9028602ec0ec85ba8c33002457a8aeb0fd6106c30c85f92ae2108426e8a7f25f62b0409680991bbe35b439683e301fe201c556935107d63e443b9844683b320bc0de400995c653643f192fb1bb61b7c3f187e9001254541f794ab0c86024439f81d90cbe385ca65844b06e618e428d8af712ae2a3c559801d1589255e3c885e30a66255c32e8a8492af1c1429985e30f2219744ab496b8be61fa4a604957950a2a24543896b15051d8e5fd921d0815132e261876311f904ce29a85ef0c3607242a880c102c604cc923858288e7512c462418595c62b54578818526d2078c53f856707ee10c455b847309962bdc4ab859e8ec7182cacb418595e24da40c2879b15c62b540f18a7f12da1f3c4ab8427292e1d8c265496d9ec62ab20c2caf50be62ab4571861b0fb62bdc3c884310fca3c8c53f94c129762b045778aeb0c1a06120a3c61f028d06160cb94bf0a6606124b5c2f3029125a630d94c492cf259c1bd92c492cf2a641c08ab892cb20bc2dd49638772096476b41d98fca07624b0ca77159e03fc55d495da2e245d426a8fb48d031a0419c44cb8fbe02d406785f50995256e3ef959e92b31d8441f495795ee2b543e98af4899718842138795099525563f3846292a7496c65649518b2e2f6a48fc3e929d1233648f88008ff318842138f3528a511c612c84708faf0b8464a472b87e2094c39587f8872b1cfc1ca47d587de197a326c17503d62b8a0bac9510f9e204c0f581750c9a0b3657b87d515a905d64a881eb02ea204c21182cd119a22323e8c7d118f21f5c64b47d18faa1f4463b4951902607ac0ba895102c607947b18a7f2b6a2bd24a8c045155921260f58a92859b1f3c1668848929f07fcb2b41d987f6180493695b524d253340ec4499972a1b8c5f34471883a4cea1b3c4710ac905d60ba86ff0932253c1b381eb1561253e24c8d8486cf12640ba8045129e07ac55381e514f623341b38ae4929f07740f58a8c91e7087458c449989321c860f58ab6893305d439081eb1026233424c8849016e114457b488d83ca29fa044c08911191046208879111e525367b18b96927f026c82049338e0a2fa2490cbe7118a2e521f3c3e71265247e1df9586902324fc2c3475b966e1c145bb4687813a247a27bc7cf09ed03ae4d780ea8b771e3c2dd427d8d0e09f235ac32b0eb51a3e1ce86b4880b101440844dd87d21372130c78f04c10cb62f7832c82db05e40b6420d8952083212dc2471f4507b60cd825a82eb24840ba81ed0d1d248648381748a23104438287bf0a221d24a9746f981f633a20bac1ef02e9051e0a381c683b353449cc812e82eb05d40ec8ad482eb05d437c864d03d62b345578ad715b2130c3e8875083b307645e446f9a6aa05d493683fb0c025344a6680450df105d60ba80450f9e4d5c0f581ef10de2a945668aaf2b222b5a406cf0d0e86013a0bac04502ea188c296804505d63e0a18cc9210631116601d803908b2535a3b5c72310190c2e3b59636829b0c2c0a6413985ca11a4114813886331e5418c49498b7a4f6a4a3c5bf0b7a16224a2c241227d01ce29a8943128201ca12ac2552579250e01e80390ac1250602d805f2a1124fe9b68588927b02ec05e8ba8927724d42c544578eca115a49cc03d280124de03c8937048e08e48b14937a37608ec8a44715817a1c5249ad2e30b0d24ce1f08b428a0316f42e485009263191c7ff45d38ba62482497c25329c201d401d93ae925b48242c6492b833e4afa38dd4b3034d141e38d8506925316fc47494ed0b0d0a5e14b86870521249e02d9454924b08a40b5945a92431744b1c83d2923f009c10192bc8d070954341491d9a8a1f446a3491b817602f45cd40a787e2029a48cc2db05c63002408c40708022f0239dc58b0b0e057499f433b82b2187c19d4563826e158a1fcc23b10210ea61fc873b075124363a3878691f305740a988f8920f149c6a148f9840649b2378c6010eca1bc423e48ed8602194ca0248e7a87a4f2434e422d91ce08b2474c5bf2119239ea908f6e91cb0b8c16c8cb6902f1e0c19487888eb70014a064727880e1044a5a46cd8d961b3402746f18eb61dbc28946eb869643142af453b9bee35321d5c8170de21bac1d5853b009d144e28988168a7714ec39348db82ba) (ReplayFast.packedGroup 6 0x58fc1da81b50e9b0164052473f8b26190a384d23302ae22fa372c87917f51b5e3f0874c8c9b078c5b644cf844e0a921fac3f516b910361cb86d706d90fd65948e2d16610cd61ba84ce830b07945b68185083236dc2c98e3503a1089e4d781d0842b07bc59c418583de2d6a08dd25b166d04460c2811b0222193415281eb26ae39d40f7821482234d5c73a830302ea2a2c311811103de089a10ac593159d074ea6a8b688237046c10a81d285f3501cab195f52732045c1d083350e12248a10ad4072ac648f42de830304ce108caf641d3830a140a08dc3a1030a0c0c58182670dca074c0dc8351023600ec19b41d3830a0c0c5818267084656ac0e982a5081a079443941d3860606145818267114e1cfc1fa84232b560e8417781d30182030c086821483a7108c17c87a703a61e1a28cc1c70f8e1f4226ec1e503de2d720c2c18509ba0fa428c83710eda190a32cc90b17f6040228cc1eb030a223226ec813030b14640c284192b561b942068117247a501c32c9046881b1e6c0e881e511210aee0f28b76830b14640ee830329c6501c0c284210f822f520c2d4e309ba501c08b9047247a16f42df85190f360e741f481dd082e0cd40c295eb0c4e0f1c9db822f059e1c045f481010d1e181c20682ba8a33242408b923d280e411c2de8519121207741d78be6921324244d781e516e924260ee85bb17cd23ce2b58184919b106c6f787dd073a561453a48c395f626345c7468f92422f5219ac11707e6066c17a841d05420cd20c2c3a1022e411ca0395f5273206140bb868e917731bc2c98c70914f0e841fa8793114e0e52384c3a11e1a1d8407b87090e0e0a7c40695e50f0d22ae49f92011721229e17a9383021a11c60d0847091375014164473985de571a0dcc73903712166910825926e5085619b803b042a2f3c36c87869093351c5fd8d168ff751749cf86b70b1906e63a181b880cf019c1e941b983720a7c05a47f9a556518a3e8c1c3038e4e1c91747c7a45e010c4a442a1a7ea0a823d3c4232b9a070a1d3c2e117f10be636c8f09078e0be495382ca83a70f1c1dc931d1e1106e63a187390ede06e2033c3c700cd06e614f87cc8223108c08883a7048a579c0dc417582ea099c42481d303d629fc3b6c1eb1cea22ea390c9650f4d1b6632586470ed914761a287b082eb05d413387fa82eb147421082670e4207748f58045099a05d41d787c70f9e0e741d786d9114d1f1e5ca959117cd1f06ac88b948e43077439047b385aa4e3a390c2670e422f54a0391ea8e5f0794586472184ce212228ec2670a0707bc0ee8bc88843099c0ee8ba684f748f42e1811703360e741f4841505ea1e3413a9108810f57e4043827a84cf07bc1338421193a32cc0f28663166d108639082678842140c13381ef0a3a1f3c67783a325191476210850304ce07bc28e8cef07d63cfc9f1814f084e1884a3e94530f2a06743fc902707a61dac3e0470f8c42109c3ca834f833a10f41fb832f246651f4ae1834f0ed606bc1e987cd2776526228ec2670f66108413392151a26167c68044c98d661a0c14a90928843099c21087b30f9e07bc3e38cee8843108428181ef04ce1f4467789af1b6e074431084270c461f846df80b50d5e3d0c763870f0e661324397963b0a391cbe2c9872e8fa31084281826703de195467747258e4a0c023e3c41911491086281842104ce222c3d9451d83ca2c9c5a295911675108613381ef19e638b462c425787d6188421093030fc236fc31084270f2a067474e82570a391a867c286a1285d1ece0f28b428e5f079459e450384ce22aa1a6c34d05ef4ec484942cda54a1c5a031c0632b4d099e16682671dc6099c16681ef0c42109c7af87c684cf099c26e82cc84cf0b343108427033a514c9f1947d0ff258fc13381730f860fcc9ab42678c9a099c9ab42cd859a07bc0f282f70cc62ddc33184192ada1f3c92c82d11b6e1ecc28187d11136244c429859f0e5e23cc5a447d19b6e1064ab687cf0a06496416886c310b2226c48988530fa1216620c811f0e8a274473488c328fa01d23e8c5930e5e2d2c10e8b1a8f67106417492588cc748f4a039563104619662de8519a76e54b217bc2f716b60ebca038823123a1f4428c884f1abd14661d787d1280e592c48e42f78cb22d7433180450a062d645a38bfb1226201417b82d316a90bde2818b4717f6244c4028705017a164c28c8b5705ee2d4a331ce2d1651196608b8e5b0b7a0fcc1d0882310b23d7a166c1e503de19643e7846303de079432c81eb0599196653e89550cb207ac53b8ad90cc648547168aa48cb30fa40f58af714fe0dc473a81d10f66167c32c47b39cea485471687b286e319342ff939306e206d212ec5d504b922ee2c98aea915707ac56048a19216334c5fd8ca691371ec45fd8b709123164c5b648738b262dba3d9c593155119662c98ade8af7409c9bb453fa7c6053ca2985ad0c421e540ce85ff112a15ec046c08d0bb214fc32986590eb21eca42cc3bf2bd520be2cc92dc8a070fc41d0819d083e0bd428191cd23da06a2411c1172ac6396c051809f0b7a0a54b0281c49037501c9b095628f932b1c579874f15d90aae0ce8795084e02d4570945305564f8a3d3c40f29dd098e17983dd10fa098c42c96348e6317dc39842638f1e21ec43e832311fe098a18bcdf70e5a03fc18b4733a7fa))) (q (ReplayFast.packedGroup 6 0xa94109859315790d7e155807706bd08560f2821486bf07bc0ee8baa855707bc0f2807705562d6a1a7c0bd15f90aae0f7807705560114315800f14f90aae03b834f055629f21a7c077054a18ac545800f253e0c062c983668557109c31083030f2a18ac0078685069d09e61708c8684af0b84556407780ee137c315800f04ae514c9f187e10dfe4d0440388f084af01dc31587e12996003c409407780ee099c12b87dd119a114c352836880ef095c3ee841b00ee0fbc181827904ae114c3cd841b0cbe0c0213ccae11bde114c9f1945305560d7c3b9867b04f2552212bc2570dfe166c0e8425789421be4133830304ad1be6409951309431be4250862b001e223237cc7e10836229437c444985d2112237cc62b001e29d237bc1990e411ba607e8b6c8dcf07740f289af16151b7604d86e68daf4ae45b480971901197ea8782e88ca302f45d0430194ea38d4180464b80b605ba204c377081114de56194af0361149e1fb819b050609d410b81af0c963f32291c3431835136e4b084cf0df10a5614a81c4899f03e407e8b56898f2ca459c81ff162d13162c98cae88ef0544890445592662e9a104c6dd041110863828148880332cc6ae84511a850ff63828cb28777254c6a340298ec21cec01443939b2235d42288cc685af0f5c16b953682930bcc0a4438d8726136a18bc3df062d0dc62f28846862b538c99042ff87ae0bfa142c3ed06e109d6002827480ef0eec03b426d8842326a0bac30302e903c60788724844f00e409741558b7a24a2007c285001e26341c6400f83ba089c0ee8155001e2f6a0aac1dd050a0e34007815507fa37dc482884d1206216c396865517d209b47168ba684db0f741d183ed082e196c5c382d103fe55945ea85ff2502484c04880f5062a09b21fec00f17ce1e7c142438d801e538a180c1dd0e5d08ae180822a86d307740f28afe86cf07745e242dd87ba07fc16e431186ea2efa17fc40129f90bee0ed8b94840358d43a5820085bb0ddcb1a429f89da1582142c1dd001e115212ecbb717ba0f8c5c44227801e2e5210cc15105f506161c082dc82ab003c0888bb2826f0e6c432841d0cbe009a007c00f026e514c3108227204e099c9f18155030a36dc79f81110c4614b429183a30fc236fc41a91c3043201e44bf8310844f003c36b8137801e109c3108185026e1ba43ec4137801e061409b811906a256740218284826f0614007838d044e030c0c280c1026e003c21384cf105e01bc25c829505de414417d82ff078e4a54262825d06ce0a7a142c56504bb097414287cc844f514c0074155801e05540c28623033a1e54310842728fa4f8c0a782270a6e173c1d187e11b7e1b5c41a81671e8658ea0aac185001e1884213815506b356740798f4284bb0a141ac42319df64a620aac155001e0974088823107fa4f8c2138795033a0d7c79d415584ba08c408883fd001e109c3108795030a188c9f1819d02aa053c1af822727ea0f4c2e78259026e0a5423b85652bba00dcb1d425d8462003c0c281110c460da43e683fd084e1e540ce8733277609741fa88752c7e3cfc18043f582ae582212ec3d304ba3fc4b1d4369801e1f340c28285066a0d42118c00f06d20612113c5f70bb2131c398400f801e08c46db82268463061400782a5024607940f7835707e9004e179837510ed003e0c28623001e004caa0898d0fda14b411881ef18e908c637d82310a4e482c0f786078dc6356a118c1ef1a85004e0f287d9083238d40078b69165e3d8c5ba400f830a22540f286070746106471a8185001e17dc31180130f62055c91995af021e171c2e4938700b258ecadc86f70ca20ba4118942a8c0f003c0c2862303de2d1c1fa81570736004c087400f83ca003a2eed0a10aee462208ed0bb0aee47da007c00f166e2ddc7168b2e801f061419e856b0c46003c1d18013023a043e438810f032904762118155029e25fc12292210b8e181a009c11d08ee01bc297803727f5003e0c2833d0222177439e83fd001e004c438801b021e14e4303d5e100e9004e211819d029e0a54122871f10b1003e08881850e7a0ff43a08423033a0044009800f08ee1cc438f93f50dee00dc77d45dd830a0cf42b583350bba21c4087853911951776211814f12fe091446585c724410cd608e84770ac905261bb8148861f0f5c19a4185830a0c3c2d6828d0a7e17742508d8d0c0e07bc3b6460783de34fa2eec185061e16b439f45a19522040229fc0f30a7d0c3e30381850b420c3c44585dc8c0f0c3c6c745dd83de32bc7168c6e8b43148c187818501e60d5c3218111015e17742d087090c0e0f84197862303de1c9c3dd8bfb121e23fc44b47bb9ec6319a3b6cf6311751c9e0798c7f1a7e0fb461a82a7129d1c261878185022202bc6c6460798be33f47b18d088b4336446448f631aed02be07980ae861f0614187876d0b421c242c98643030a56b4ad583b51da616fc0b48db70e4e099c30393a50e921eec48788ff1bee04440f78cb50b3e2382384c1850eda21bcad6873e8b4306141ab873e865f48cc38485bd022a00dc0d840f3954203cc0a785a1052903ce2118871038e042c19785c701e50c3e0c2876d03de0c3c6db95ad06ae351c63c8cb710de56446af430f8e7e0612057c423033a1e4c93495b524da0a8c1fd80af04b20c3a3b6c1850bfe1cfcad695ab06ae) (q (ReplayFast.packedGroup 6 0x4a7c6fb8cc28697003c16b82ff19620c0c03b804528a61884213870f18aa0d2c661959d06b215ea1a5c00f05c21e3c39685e50a7e32fc7328deb0762132a180c00f008a01dc3cd82ff1e7e157217fc00f05ae01dc022898d0832330c32a8ccf05fe3294abc87cf0dc90bfe180804485ef003c6c095611921018e91985bd073656bc0ab841f00c50b560078d292b2231a2126c2d5049a1c52031c2ab06d6018c1db937b03690b5e00780770f36011416b842b0aba003c2018f3f27c6514c09a80b70db60b6c08087cf15220bfc43d885110be227c3a487cd0e024e3c6c5929f19190b5e00780770f3601140d182d70aba1b6c4c687cf06021ec40b98bfb121e23fc6fb821285af003c32a8d5480ef011403b82d7076618b42fa84931b6619dc0a78ca9196a1f3c66a8bef061d0b5e0078ccd00ef011403b83b30c5a17d42498db30cee1f3c6ad82db029e367c1878e2d18d9053e47d82051042027c0a781bd803612e20a7d2150a5502369f1814f084e514c3ca85f50c36066c7a18ec72b3a023203bc04500ee06f400786db0f9e100cb1781730c1a1ef448b887f05ae0a360078c46837b0114007828d1b3101de00781bd1b32003c4d780771ab10a166a0964b18e501de00786db0f9e01dc7168c7280ef003c90a8076837b003c32a828d1aad01de2cf8d40808b06f403b8045050a072c94f8b8b174e19dc15d929f17d22e541879591177e05245ea4285837a01dc02281cb0cee0aec1428ba685771f4c5f4428580ee01140de828505ae2e1a142c87d11fe37dc5ed41cb801e2f820dec1db00ed052608c9239073605220bac50b17b9052610c81cb032901de03b8ba700ee05d402281990c1e05241f6898d2ae2334c66285330fd6529c44381012aae050c3a7840b104e20a42b488030a1a15fa0a4ccb300ef05d403b81bd2ae20fb45f487eb294e2e1c4998149177d06f65e4807782ea01143c781990172103c03b83ed2ae21faca5381bd02020bcc20588270fee007464a4077817205d4022879b0cee0a145f782eb057656746ae8c7503de1bec03b8d4285772fbc6ae8c751a9a07bc126872d1cca350a142d29f242a35746a68d430bca116a0ded4c9021652ac90a809f097253ca0bac00f17c2003c666800f02ea26346aa4175808a03ac109800f0caa103c05c860f0db61f3c6fb88fd104a242c0de85791906366a022c04502ea099e0ed8be682eb05d45d381e50cee334c3c883fb29520244aa087e52a061b7c66285330bfa18e4660851b0bc619720f2c00f199905d61fd8045085605d4a5481db03ca1ed416d87e52a0659341e684ef019624cc443902283cb01140ba81db0cee2fa20bac00f10c201160f282bb04ce05d4668804503ca0aec133817507da0a14a538be70e0a02ecaab8d36857707940e18cd103ca070c5f3804503ca070c4c683ed01720a14a538d8d0e0a555c3688d2c850b07943f58267801e07946cc8215801e1f2a109c00f1b15079602281e503df48545f782eb03d71ed4065871107fa246c81141e5808a03ac6ad926d24d2042c3f295032c9a0f34a7984ef0196246c25c809f17de0ff481141c9a93210a20bac7e929e24daa022c04502ea01140e1c75f0f3d05d632a8d9e82e7003c6cd4045801e011407587db1ab903ae0078d5480ef181c7a89020808b355c33b8d5e801f07bc0f2800f0dde003c03b80452bde204a03bc00f01d601dc022411b86ee150a03bc79b10260a140e8859b1026099c1f08285083205d403b85ff042a22f42e38173156e1e6c0e885e10c56496c48788ff0f461ca42cc855f08da2b7203bc173156e18ac35d404583d62b54007c62b001e072444c81c901d6070c59b80770236538c133862b001e1e6c02281d116421ec432b874f1222218c204411ba9c618ac08d83970c56003c2a983c7246616f42e395af2c7e409c0ab826707c20c0c1f585e1121e23fc3d187a50e521b7c0ca813105ee157c1a5829880ef01dc15d41c3839218ac075879b001e01140e88077253e48540e184a10992099c05b859306ce084c65e8c351aee108469342138c56084c2288cc486cf1284180c157246607762de82f724fd070e07581dd0c56003c94f8bdb0c56003c3cd80450b260742060c4230386071c06080c30b8e16f42b141c981d62d6c315879b001e01140e8929f03921a1418041c98c56003c90a929f0f3601140e88401017a1312075c0eb16ea07ac57a862b001e4a7c90a80450c86356c1b381c9099202dc2c980770c560e4a0e4c1dd17cd03ae0f581c901d61b9c53f40eb8392114c0758812839307245ad81eb15aa01dc3158623001e4a7c90a8045120e190c18084a10e2214b420080d707fa0bb48cb440180ee18ac20044a18c561a1400741c980ee367c0ee81eb00ee072426e8a81135e2c3a0e4c1c903ba07ac03b845301d62a52229c62b0ebe003a0fdc25307e21cac0fd829088370e6c0ab810f8c52043a1b4c0c12bcd0d9e3158899001d0d7e1ba83708557055c9f242859b6e0a1210ac4190bfe0fb4940939311821a82109c0771b1d072603b8d5c82e701dc57b411187ee080c927407785561e543158213022201dc0ce8621084e099c9f1945303923da49218245008a05cc1d081b91ecd01de03b8502842707bc31582ab00ee08541af8213001e07ac55d42138556099c213862100ee01141fb868503d6) (ReplayFast.packedGroup 6 0xdac09a832e83ff356c17081d883df0e6c20e95f52bee498441e850682b7007420e8e3105de2212092c01d008a1f3c3f282650c1a056cace839b0232065409a81b307aa05242fa929f12c610741d981a305de57dc38081ef080e1ef448b887f03b6421c0928b8683df356c0f79569122a20b405d87b682b700740ad9215154207fc114c2ef226e0e6c15182a683ff01140ad8aa1242a099430687e50f9e0e6c00e841d076617d44698529050a172426880a1247252a491783b707aa568c17781ff080e06341b587492a72243c48b88ff10fe0d646fb8279086e076c1c08b8483ff0bbc6ad8d4d184631d439681ff05be43aa0adc0450fca0ecc33b85f5003a0b6c0ad896305de492c1cd841d05460b14165926324c24b443a3878706ca065408a807482b70b6c29582650c1a01143f287cf0736007420e83b30ad60fdc12982050452056c43287490eea0dbc497805905a20b3c38087b9121e245c47f887f05ee0f5c203843707022f440708b8685ef14ec5e580e11a790b6e132860d008a1f943e7839b003a10741d981bd05b648e4a5483b7031a0dac3a482e105ee54e2170cd5b05c2320c180890e86b3324c0c28c4a865f356c17087b7104e0c0647f88e11bee231463742db808a17d400e81bd12c61f94132860d0f9e10741d982ef2bee1c0416d84070f7a0bde48788ff03b61a3a16dc2db1ab60f8417086b10bca3532170cbc31ec62e3a16dcd5b211637dc47e890b2ad22f220dec2051042027c0de42d783b62e240c28b96854f2a8403a42a3883a08a4a169382850b234c25c85c7021611da132c265008909fe6cf817f03b60762132c3b30cee35740ed8be884c70f4ca4c88ed24c621020d6c5b9035902be2028bc1172e0b8405741ef91863d8c5e141eb979a1a1407981d998f23d8c6a3417f929a2f5a022c00f1a1a003c0bf801d008a0fb420b898d03b20a9c0f583a30caa55e432d87cf04c609942ff939301ea07bc080837706e2362a0f7c00f07c2306461e81ef1891099600782d10f361becb22826503fe56a430883771a5109960078c19189211cc61b4263801e0f846348c85192207be39685e505fd07ae022801d082e38d404641d9803a2264022417f803a01141f6898d0ad61c0c3c694a7054e0b440ec8655065e07ac14681ff02fe17fc9408aa101424e4c08584b90a5e09920bfc00f0f9e07fcad4879b2bd21bec5e98d71001e07fc3e7872d1bee44c447e89050ede2094426800d2aca05fc2bc8d8101a21eda0f5c00f0e0632320ecc00f008a1f546cc41c99d02397cab241c3801e1b6a022c00f038603ac022800f003a072407988608393003c00e827b0d0a02e47b18d7c83871f3c36d40b9801e3232057c3e1086e15242db826280ef44dc803406391fa20940ec4045801e01143da855d01d6011400e806300ee02bc00786db0f9e076c5fe830f177901de007801d0d0a10b2031c00f003a0a8c2164045801e366400e802302e500760319593008a32740319593008a01dc31683ed2afa105405c8bb3003a338203bc0630bea564c02280b900ee36cc0a787cf1c5a318a03bc1c3017201dc0319593008a07243e981db1c5a2e320e4d59318b2213c0f78ce68387018cac98045040a208494f809f003612e40e18bb10b2a2eb20e1c1db19d2165467240b980c619dcac980451a2501de03186772b26011403b862d07da55f420a81c31a2a2ed400e8ce280ef018c33b85f52b26011403b84931b66053c68a952518c901de03186770bea564c022807707ee208405c9213050a0fdc2fa819b0f261f9475c950304fe072203bc07700c60114ac98bef05d607ac16ac1db176502e61cd85f52b2608140ad805d06da1d9c05c8285976a076c67840b98fca11f203bc0630cee564c0228bb703b633ca031c1e5001e011403180770172198c68640b98caa068c0b9800f0db61f3c5f087b101721d8a046c00f1b3101de0318077011a0e84a039563104648f42de85db24760b5c14282d50e524ba470e42d587b60b6c17b87d305aa0bfea2587a2850b003ca0382851ab10b5e0079407075e35fc647964b1b39023602282d280ef011403182d307e6501c0d98077011a09ee0ed81ca811b003c4418bc71a82352c0a1860f0a661bda03bc3af00ed018e022806305a6021e13d851080c7003c022808724663cfc03185bd0e9248f467684030119021e007804505a6045c1ca8077010e501c16b81db17a617a45f242d7801e01141698087247a176ca038bc71ab2116c6a0408787e6045c1cd82f52212066c3e19563280e021a03bc00f17c6076c03b42d3801e3432046c00f1a1e183405e87050f7e244c42988050f660b4c67f8c6080ef003c6ab83af19d9011602282d7076618b42fa808d00ee36cc33b814f0f9e2fbc1808119195e33241878ca080ef023416b85f5008a0ecc03b8db30cee1f3c6fb88a111f9023616b85f5008a18b41d9856b011a0bfc1ac83671b661f3c5f783010232363c1878d2e86cf0d6417f804500ee0b5c2fa862d076636cc3e78bef0b410d6602282d70c5a0d6418081191a990d6616b85f5008a36cc3e782ff0ad601dc046862d0c3637dc47e890b18ea16541ac88d31a750d66ac883ba86970ed476943018bea186c91c883124250bfe022814f05af003c03b82d705fe32c41808ca50696333c3e9830f17f60b844878c5511fe))))) (q (q (q (ReplayFast.packedGroup 6 0x56b413d4109a4d2042c936874d10dd03de2fd81190a6a56744a1822d109606540ae80a481e713b4a2f40e1801e31cc5ff8cec8087003caed8c7280470074321801b07ce003c36d801d0c86006c44c86610746212c35983f703361f3c021843b0a4e008c00080e124fe16fc2de88e3013a1dac1e982990b0e1c7c573878681c3212c0cd809f050e1c8c07b4023803a190c00d88990746212c6db80230971010e3e7801b1132007432183a310961bfc35992151b6e0fdc32d83c1021214c4079809f0406236c02c80f70eea017c02180e117a104261d1884b0d6612e4084809f2a2e07c2084c3f71096196c25c83c1115103cea8c81f08047032c341401b803a190c90a801b001e007432180230ec21bc42ae406390f2320a011c00f003a190c079802300c6157207bc8db004e12e42c6848b1031018e08d88f924d249b42c682730216080c08980628047007432180f302361a14129843d07ee008c30e842501ee174c39d858b0212236c0888682823710f41fb876902be04dc474809f036903ce00e864301e61bc43b09215022a006e2fa93a7040a006400d88dc822b003c2ae40f3803a190c30280cb003a190c21e83f70d06236c2c6827311d2484c02f80f28223094c1fb801d0c86066c21280f726624d2c95987071bf60b0408882970d3a1bd42ff831882270574032858c81e70454085868680c718041d4801b091601ac23e80f31082018c1d540f38c02094c1d4879307ee066c93192a90a2608ac15b95fa80c71cd43d48e79009d010e0078ba517a6167c5f2401d803a010c08b8045082e501c91e8491208e16f4af6801d0086011424888f2808b003c0219593003a0e840228063247a16f407984232442206c0dc855c81e7003c03180432b26011400e82f90ab9018e007804500860e8400e9593022e066c88e9563247a04842de85c10b861574129842504863da40fc92f505120822022c3af00870074022957f0086018c00e80f305aa33ba057c7e50bf9018e02180af0226046c022801d0cee34440ed8d130fa6018c132806f0eb9046e022801d0ace010c16a40af808a1f94057815b023502be3f280ae8227010c6774063976a2e347b18bae8087011400e957f008a19dc2fa8125008636cc1e686390b8e044c90a94f10d5605d4031814882eb17d408c829f2b3905266a685951a75044e02280430bea36cc092801d0226258c0ba8045024a010c089811b029217d46d9867700c7018c0ff826080c707640f780628293010c02285f51b66049400e811312c605240bac1b32b3a0ed4afa82ef2cb1052602281250086044c08d86770bea36cc31c851b1aba1e446ad8d4d1a862f2463a85330bca181c04d865c8237007493695031c6221bcafa81f505de226a089c043008a02be0de94f28087049402286770bea00743e787e5008603cc90a811b023256740a487290efa065409a80af0226004c0804113808a19dc09287cf0fca007402180f3242a046c0d983d52b3a17d408c81490e521df40ca805b014a14e41de819b0ac2504430180af05164d2c2b584ed0206044c09a877b0ede356c08082f30e9e2fec17f8877122216cc1848bd1100615fc2519088815f35740ec810106ea076c0574149919615942e384ed0c69046e0228043242a007407987e50f9e049433b806304c2011433b81250f9e1f9400e804301e6485412e806380c610140ec81010fae0dd40ed817480c700746908d5f1a9e07ac0318df68087049402285f5003a046c3be817712c60bbc0a48119036656742b283b52bea010c9bb95c68293011408d817702fe1f943e781250cee052413080450cee04943e787e502ee06120a4c1491ab905fe00e861b084640520a4cd9f080a05241718c4c82ef046c1b980450fca1f3c09285f5003a159c1fb929f242603d40bb825d04ce04040ed837117b505de02285f507ee484c07a929f02360dcc3f287cf024a19dc6cf810106e2363a08dc0450fca1f3c092856b023605fc3ae817704520974130c10103b62ff4187425d84ba356a0bbc1192b3a57d40bb4229808a05fc3ae811b0cee17d46ae853705de0b5a0bbd239032a4e640bb417f808a17d400e811b12c61f943e781250cee08a40c282ef02fe101c037806d04ca0984380827905920d2c1634279a80a088432986470d6e24320bfc0450cee04943e787e5023600742fa8963045206146cf806f02fe099630d847e82ff076c0bf41859ab6061492e853a845306ccace806f076a57d49bb8738830b31d47b18848823701143f287cf024a19dc2fa801d0ace0fdc102929f242603d402e80590236101411482610e020b24168818484c318343de890f11fe099c6fb81db17b508a60d182288237011494f801d0ace1f943e781250cee357408d825d8a76196447e411b9a3e309408d8bca845307643d8835f1b1d061618781008293076c12e4125808a17d409283cd0c72171c0c2811902924a7cace85612bea052a0c2c045024a00740c2921515421aac11441ff8fa6099a0f7c1db057507660ed8bea830b011409283cd0b9218e41cd801d083a0ecc33b85f529e606f44b1815b0a6e0bbc0f792392952042c1db84b9257a02dc0ec81ff09f6061417d41ff85de14dc13f840706b207fc87791791f863bac130838103b62de20ffc1db17f9076617781d909f6350c36e8c7483b3356c0ec81ff0e92) (ReplayFast.packedGroup 6 0x84c9c980f506e1043e179808d03861f3c0708315062e0d5c10986c30fc205cc43b8135021d00b60d781c30f9e027c01582e503de02341f2802d04e2501c0708315012e0d5c1c686c3037a051c3f08172828f17b45fd82ff121e1ca440e87ad066d00b604681af03de070c3e7809f00560b940168147037a1f840d9817301c20c5462b835711fa511436141b3a80e48f41ec801d04e21bec2df85bd0ef61dbc0e886190b9906be0ef936f001e03820d1c7751b45051e20b83e905ea0a8419940f181e20f4a015c09f05ca00ac9524041855e0d72015c1af05ca0b440158041062a07f405c8091011a39d40e187cf2b52051ca039370828f0f94138820904de1794aad40418056070c3e781af05ca105c16883150336558c823928100121ad40ea824b03b206e448081f8805706bc0a383e905ca00ac20b800f034606cc00295bb008235e476f80ab0c8e1924a29825908e21c2c79741b3800a1404910803b033a0ac49ff8244834709c414680b1034614b47ef91bd293e52840688647240a40ec14d824122c906be4008147882e0fa422387cf0bae03540d782e50dbe07f4168814702cb02e404680e1012e202462b414785ca16ea09ccf8f03123f2a076c6472ba1030e24c8bd48147074c5974067827604f45df401787960014198400f87da1064007861f28fa36dca2a400f883218b4321801d002e028c03381471d623b1c31080c304ba07c4007824d04c1030e0b280a30c86005c31680c30f9e04e407682288273030c3e7816500ce005c321862d1c5a07ac364859703ea39d409c41658c5a10640518643003a005c0a38eb11d8e18840b94147814610640ee81c6827338b40eb40ed8d9209b473a85970401030e31681c280cf190c00e9215002e3ebc03340a38c860074af7409f8882070a00bc419013e4f8c31683ed0146485400b84490f9e05cc0f280a99c5a02e200bc09f212610640e385bd24fe02142d1803f07da091400b82b129d5028e04f8067a12610640e385bd24fe02142d1803f07da3b4c033824504a6005a033c62d0832071c1f690930b7a3b4c93f963f00cd027e321801d07da0594a2a401788320fb40cd809f2a5a071c076801707a6170c9c9409f88320fb42de85cb12564e4a033c0a90386027c20c80a3028e1b0c00e83ed0336080ca3e85bd0b9618849c9852d034606cc0f08441047e094c061813900ce21c211fc419028e0d320f0c8b50e2209e48df41b38832051c1b988b50699068e28f81c883331f3c0e14185897e14aa0bfc4bd007a50d20bbc18904cd048e254927b110102d616980b51a2217cc0bb88af176502d61698177176602d44b4817e816b048c6858d07016a165c560412382462d0c05a81df1581048e0d982d302ee2ecc0918b430c5a05fe67780b503d22b02091c0b515820b4c0f0817e816b05dc5d982d303462d0c05a81e319dd02d60c281231a0e05dc5d9819919de36dc685853305a6377c20c81a31686065c2f2879b0f1e186c31b86390be2146c680809904f602d4689860d2afa0fac11f86c484f702dc380860b0986523428b419985a605dc5d98199034718b409b412382ee2ecc16981231d0d05de0bb81a2801f003c3e44279801e58ba004c00f001109ce007830484e3003cb224267801e3912130c00f155509760078ab484a3003c2d4424f801e16aa121c00f0b5d08b600785a68457003c2d84229801e3292104c00f1ae108160078ae88403003c66141ff801e364a0fcc00f17a507d60078c6083e3003c57941ef801e2bc20f5c00f18d107660078b9283af003c64241c9801e35f20dec00f1a6906e60078be28367003c27f8d0c82ef003c68685f50366342c30b86370fd605da0d9c1d5003a2b020bbccef02ee075c5604185801e1fac686412382462ecc0c28cef131a068e0e78b42830b0b54091c1851b6e048c677819983c62d0a0c2c00f1a1a1b0c00e8b4303c605fe3f58cee82ef003c09b8d0c82eb091c12090da82b745a489682392391052672c85771e510506a0c869721a104fe042962c826f17d491e8042824b185c469404f8f2e1e6402741218fbe141204dc1211622026c58c4121812e264a08dc1e31641044e2129496821306a41554095876a0252080c00f161103de7d681a520a503860078b7280cb0194a3540a1896a50f2021c023021231d402180e1015e04240508bc8815f007432195ad2b560d5cb1f83b50e9a52a2050c043003a190c05080e10c2e234c47385ff0c6e1f3c33b8109015e066467783dd1ab61e3c6ae841302020bcc05d8d4d142a1cb46fb88fd12062094485832310b61edc6419569049e09440a0813f068e1a6c10040a182323dbc29a81b32b3a578c1db80a101ee0644ac687310ee6237a070c10901d502be00780af1aa9010e00e86430086185c2fa86370f9e008c08981091ab6350c7b18c748087003c0898109004631cc6a08d5701c2010c0e4411382120074321860104e203aa088c01d0c8656b41a595aa8213007432181090bea008c08895ad2b560d5cb1f83b529521d3476941118046007432181090c2e17d431b87e50f9e4e9c33b81a30222234c473811303b62ff40ed840504ce2ecc5ed82250f61044e29a81748223008c00e86430212185c2fa86370fca1f3c0ed8b9517ce3d8c5ea41098212076c007801d0c8616b45f04109822a008c00e86430212)) (q (ReplayFast.packedGroup 6 0x7ae129896282831af40a040ef8b0203ba00bc3bd002d05fe33f817e82ab3c8c00f412187060df4601410192ce07ac54d40c7a10a04047c64069854a53640e84029803e256c4ac87df00521d84aa794c124a60854474806925861e0c36080c6821f129402240298052007a067d3c70a6a24d2014c61d0ec21f7c23380cf021e205c09081fd0c6605b4014815483fb1d843ef810f102e04843d5852a821f1f7c3d587610dfe1f7c4ad857d077e0ed417683c112b23c8c08781fd0f061e243a182af266a48645f741fd82421a9c36787430d01043e087857d07820ed41df895b12b23c8c23387df0c3a1d840fe833906621d0c3bf83a1266a082c90c8939057209143e282bb830e002215cd067001a450c8cd90e723021a8c1fc41fd8afa0ed41df89590fbe1d84157885503fa1e22157c7df064e1e0c09092f285571b0c152957703a10aa65ad81cf17910a9e5e181cf16a90a8e25f82a18c72007a14fc5770aea428a14dc529003d0a5e84f8579231d0a3612983eb082e0f4a145c19f0be2176430d933083f307a40fc4285801e0f9c0ab817084f702ec05e8b7a842b185c10a427988aa073c3ad41ad8186073c0514143801e17d4004827904f64dac28d8529008a2a4c30a80bb050a1f3ca6086430e9e120c0a1882b035a102a142c00f152602ec13d827907ce1d8c321427f8a42011213dd57115ed09e60ab8ac884e74d949d342718be2007a035c01f0d7201ac30b929684af095c56a426d85c609b2137cfeb02fa3fca100c20121f509b616c8cb282df016c9e1929302dd098626b923484bb17cc00f40278b9e14f412a8026847f120c022422982f208a211bc6d91dd907960e98fc509a63f22022c1e50089086e2f586c48427534c00f42038ed20bd43c48391263a4f120ffc5f11b6507be1cc876912761e22094c4e10251079600f936b0396560c23041cb8fd6007a022c0451a7506f633b801e835717c43e78db28333566400f4197a04e44da0b9c493003d01165e8801f008a05cc19d81f50a5602bc0cb404582e610ac1528045032f078c5b0417383d22b720b6c5bf1649045e30b863c822b0dfc66b410ba0ea01e48a4823702d904262e486368203136426b907a8037564c00d40e189e2007a05fd3a7003d02e623d90ff08f102de0fa801e815318d400f40978c2e007a046c19100f60644a3388150ade522a043d253003d010e3f88241277d00aea8c8094803f021c00f83a3005500b61d080b4803f007c0e187e1005709740e58043047e040200fc0b703fe00740468101005605cc05b81ff003a0c5404681e50846007c0de81c30f9e2fec48788ff103a03842159345116a110c05a80b907aa0bcc04b810b169e17b43d1821303560c34016408d816e07fc00e81c3015202343f38100815305cc05b81ff003a0c5400f81bd03861f3c5fd890f01c2065c3cd811501520b4405f40a9803e06f4a8d950d07d602a205fc1c30f9e02dc0ff801f037a05cc5fd891310a6151414640b7816e07941ab81cb03b603ac01584170cb60c5205bc109016e56b405f81ca8213042416c828c821305cc08481171b6e072c30a81c30f9e1b4c18a80b9004648f4ab1884b0b7e16f44718202822f045402183af0201042614e8278815302d420880b8803f007c043c1ef03be07a49b880e1001e03aa00fc1990152007c0438045022e0a9200fc2f504c20c540808f3f138a007c90d817304361d2416893d5005502a605a81c3008610ac3f0810b02e602a40708315246656bc2e385bd016e09b405c8703051a0794388902724b60b642cf890f055206a447f821b0dda37dc62b82ab0212084c36f87750dd6585a136c0971c5a079420d86e1042502a6021878d004602a40154261873203ac1cd81e903dd09760ed80ea8087010c0804117822e057c313424d8bde0d54a5d424ba97604b2031cb87189a30fc0318c4a848b06a45fc86e3189508fe00e88ad054908a626d84cf1671059605a80f902c9085643586368247153409142099f7206948304201a38e08ec8a741fd8242511a0fcc3fd1ab906060c58181214d07d62df846483e3061c0c58eca83d7259c1c28aba83c321a48db41dd83ba47fc2bc90b483bb15d42bb90c083b3454411d815a83af0ed493e41d3a35246f426a8fca839317049fc41b991d24e9a0d9c35d2aa506be0ed81cf16b506a60d78bd50352075400441af835e350c0078b690352077c00441af835207a400441a9836607240d780b52b2606a45b441b3839206bc05a959316d2078c6a141af839206bc215813703c62da20d7c1c91a8606cc6db8bd50c2e228c0d741b38392350c0d98d2b07662f540ab81ae836735ec0e481b317aa1f8c6c1800f16d217b41ef8419039225a4abe8d7307d603fc3968c81012e06ac40f885b05ba30e20d9c01d035f073c5b441a983920fa40e7864517a9059637480b482af0fb41ff41478a6a14f4097410f8e8a548a085c10b01d61f9c046410b8fd61f946ad40f59e46566c09740c191d212d49d3409f8fd6118a016c1c30f9e0bfc43b8729026a0302015c21503ca0b9414680b9005a06bc0e187cf013e00ac172841705a207bc13980b5011a56a40e480f5037a042c18a81652b5e055c36f82b10572103428c92110ede1dd40d4846f0a5d042e00e85ff03a24e4c0858925113903d604681c30f9e0ddc087898d0bfe) (q (ReplayFast.packedGroup 6 0x4742bc85752165045608a81a78af215d47fa412180ba017c02c80dd2bfe042c9e182a524a60b4406f80eb02420b24129909505160704154813b1335042e16882ab01ba494c06f80eb034e094c09082bb0c72042c02d81f509f9042e06e82ab05a201c447b8f4d289211642b7829102021dec11082f507ee038c08541a784a65174244848711ee3d3414881a7076a4aa493242bb8c2e037416883a501be03ac12994d700e24b6402f953f02da1622090caa305c62b5208ad0370aee3ff2080c101022a0b8c0904115820204546088379180904561c281148557037403d42a997920b8c5c3428b85a21e9a108cb21039e2e1a107c2d11f05018e03180b4840b00dc89b41f783ee40ac022903283ef082c160902c8383070405d8bc883830b8c05d8b8682f7068401b901c829f04dc7eb820b1fa504de16080451fa1049600e86428157096412980aa81d7246407b40dd803e0b4492f80dc81bf037c17182df18e9037e1d38c2281bb0374016812481bb037409b80ea81bb03dc168810301d6099406e8c2305be31d412994d681bb040c05a8b5b184603dc07583b31a3a0ddc179861b0846071c09a8357054a03742498d5b029e037c74381f70f9e21dc6ae414f969e49d439b412585c6046a081c14f0552078c58540df9a9a0b8c61f40c982f622e2046c32d003d0196a21824280ab01947ce801500aa01e41559001006e01640468643010b02149a5816301910236042962d2cc2020c0e886c30de5020e092801e80cb0154107401580aa0aac00a90dd00ca12c4870857521da1ddc150406580aa005486e8083211e0234865856b0206070406f90e10d3e019487440df80aa01e415590df01be3e740e090e1096e084487241c1802a0d6486e40df802a43740d080550ad6040c02c88f681070aac2bb90e1096e12c4a1880550ad6020a00ac0550ad6040c03c82ab01be438425b84b100ca439486f90e902ee1a4c10890451f3a005484785a528610546469801e81bf15dc84780550ad6040c03c82ab04d605447d7801d003e07240fa80df027e021414584b882a315dc8478495208a062402a856b0206016415582bb21ca12f486f854d02a223dcaff864b0012070498288d30409054602a856b020601e415581510972021406fc0df1f390aee2bb908f0aea43b4a4882ab1c0e1b1c19e4055855612fc25a84bb21ca438486f82bb21ba05dc82280550aee1254847434b8316002202ac2ab097e439415d90dd0976437c25a90e10d2e0d2c70990cb02ee411401c948b092a05e4847824300aa0d521a5c2ab0576437446a92b50316090a15dc2bb208a0aac25a90e1069a0d6c15584b521c2068415d834b20890d6e2b5857706b50aee15581a1003e14a415d434d8556068400f852900120d340c39044869b0aac25a90e1069a06841a5c4bf21ca1a5c25d90df0072522c865805705ae224c95a822d0a82152c1a5435b92fe423a1acc1a10ad615dc1ac834d8aea15dc1a690ec86b33ebc847434ba1d60ca431242ab803e0d2c87082c121ca082c86f8dc702fe17dc15c807909ce13ac1358e7106b60d64155435b8c2e4b4a1acc3590696438416090e50416437c0bf857521da1dd43b8832c86b30d2c87082c121ca082c86f8dc7057201e40bf85f709d6155c32084fd211e15dc155434b803e017c89392c1297220648728647008a0d2c86f888f0b1d0d2e1ac807900b61904822834b00f6052c960856b02f2437c09190e486b3043c0fe90df146e43921a5c05b06964e34870434b8572082c03c814b21bd0cf619e836506950d5627a82d6869b0d6c847434b91ea432a030c0cb019201846b641e1894e15dc0f043478bea0074a60864286730fa41ce87a0865f0faca5340c181821632193cb7d039e2c4a156c3c1055a0252191c7e929e506861d1802a833f06840cf84b8817300f405c43198c2e18e431b84b524dd00ae016802b06322c2c0ed8b5a86030c0457c4319805600b40f182a8862f185c0a584b103ea1622136c1cf04d90a9e0f182a6862b41f40d28fd2861f0a9c0ed8b04860b2d5c0ed8b068603076c58b42ff8af23e5a17cc03d05f211e217dc2fb0572082c8f042fba3b2043c8fa42f98bde58ca17bd11304164412062c61703ea03140dc41098b820422151cf930aee3ee2136c1e3178908768bf820b23150646160917a829f076c154402d826e007a015c01f0322186c9f081c7076a00ac2fa814f015e3b4a015c02b005903de1368c228057064400f861b038e108c9f082ed01ee409c00f819127c2186c0e3842309260c0c1d98ea9226e234c9a8802b254a3f9c36b80ff0f020a8a07fc6fb1f5a3e747df8fbd0476091207bc01f0766064430d81c708463aa49f093e303260bdc6138d2116ba32dc472821d05da414c07b80ff006e4d446a793a1226d0bde00f83030322186c0e3842327c2065c00f81910c36071c21193e10326234c037935105da0ff4983802b254a2fbc87482f7098d00ae1e083b500550bde0e3842307fa4c1c83481a51f810bd62b285351196371a170d13d041644ea16ed1ab041646d216dc4970d7d094624b82508487125c12142d9892e51d2116c497045908ae24b822a85af125c24240458952011216ac52500890b4e2ce8044858f165402242c18946011215cc49f00890abe24e80448417126c02241fd89560112021c6990085) (ReplayFast.packedGroup 6 0x7569a9801e83874e7400f41b7a6d6007a0dad515003d066e2da801e82eb4a3c00f41618bde007a0a4c61b003d04be3f4801e82231f9400f40db8fbe007a06bc637003d034e319801e810318c400f404b8c5e007a024c5f5003d005e08791a2801f0e2400f4005803e172c2e186370baa0f442e884f7000a005c0078ed300920f1494187930f2a0b7c3f587930df60bac5f781611db9012600f83c50b96170c31b8799079e1e5c3ca84e9058a02041654005802e04bc00f85c3002e484c2ea83d10ba2172c31b84f7004600141e7879300920bb414986d502221892024c01f0b86172caba400f803e172c2e186370fd6007c02580170b960f442ea85d10b8618dc0078023242613dc00283cf0f260bb402480d28097003c0978016801f007c00785c3002e06d42e583d10baa174431b81f509ee1e641e78797078a1e541e58ed32bea012c06b81eb0cb5035e17795c7059649840db404b8f321e5c1e282e908862fbc3668ec904d6091c76c4021a56e4d0a007c01f0f260f142e585c30c6e17541e885d109ee07d400b9213000a0f3c00780210092012c01180d385261b54312404b8b861e4c76986fb048a381406b8edc8093044400b402185de04bc176400f801e196a00bc0210342007c01085cb07a217542e885c30c6e07d400287990f2e0f141e5801725761fac36684b50976542c2af818d0ede16240e3836b0d8605240f080490335005e00f85cb07a217542e885c30c6e07d43cb87990d9a1fac0108005078a12d425d806f002e034c02582a5287a56ac2c481d3092a088c19380db02ea3c4c0a2c54b03f5012e05a822304d206342bb804b0ef1034e00f85cb0b8618dc3f585d10ede161c36180d31e5215d47ad40d3803e172c2e186370ba2161c3618179000a0f141e581c3092a0514024801f1846050c217826505da034a0a2ce2304ce3bc2024c14501b6091c02441c3838e0dac0f08719048e066e18083271846073c1884017803e172c2e186370fd600141e283cb0ba2005c199818d0ede16240e386c3029207840c5c719048e050e18081cf03c62f22010c01f0b96170c31b83c50042050c00b803903164c240e387eb2645062e00283cb0e8a0cca0a1c01f0b960f442ea85d10b8618dc0fa84bb004200141e595ff25f20ca42af954682531a649a14021803e17541e885d10b96170c31b84f7001207d400283cf0f2e1e4c25a84bb0042542c094818b166a066c148801f0b96170c31b81e903be050c11187eb1671050e00f85cb0b8618dc22082290285066e00f85d507a217442e585c30c6e13dca7b418b803e172c1e885d50ba2170c31b84f7000a0f3ca7b829882531e4c37d812902af077c0514129830e38da010c01f0012172c2e18005079e0f441e287930ba204a4096960b00721b5401082990a12075445580c31b99050e00f85cb0b8618dc2e88e2b0316388c3bb85871c7a15d4361412f803e04bc011856726d104be227801e81eb08fc8c540e9841e08e4170403f801e007c0e182e3028603d416981d0801f007c0e181430bea55c41f6800f03d60b94131803f0c2e18dc38884550882249c0c0403f84c6007ca5581eb04ee0b940e18143299200fcab883ed001e066c074844108720f342e5831b050e24ac0978639299212eca6181570641098e00f81c303aa050a0f5c01f02ae07aa074c71101961154074818083d70ba420b801f299252ac01f85f52ae20fb40cd81cb2a961aac1e69377273257d40f585cb0636098a171c3e7003d0b7e38886fb018611547b041c38386007a16ac18d2851070e3f5834681eb007c3f38347038649a4ada926d0c7253c49cc80f483871f9c0e194c90046385c22594fb2b3618920ecc0af01ae04520bac1d902ea056a164d4a727a20bf2153c2a7061d0aee8d8817f23450aae0c285070b9a191c9cf429f885e0a7a011d59300450a7e8dc8435052f45cc219919083b3076487e428b97e62042088c01f2b26006c9b440af853e0a5a00dc01f003602bc145401b801e0a2c00f801b0bea0442154d2b705b50a2e00f828b00b6125447b92388517186c9f081c700b20ed4a2a426d8c123e62089c6a7003e1b3c96892f10166044a130c467003d095e8f3870d2409076e16a81a882c3076c0b04225a30e082c8c8421d806a11aa107d171041645ca0fdc26d060907d63e786310a2907b61059202822721740898f2683cb553c00f41d38c2e517411784fc8383068400441ab8eea161a0c8d2a5294208dca4f416f83a609840f240e981d205ba0b0cc750c0e06a207ccb6f01f203ee68480fb168904d60af81338ed223a2009c1910266004c9b44133803e050c97d8013803e00240d58009003e17c400981430fd636cc97d4013803e002456a9369262a101c30d8a7f242a10c4556825715ea38b455b81ed084616441b480b5038e04d40998aef00262b240b080a50b060702099c01f0c3600240f680b502d204cc564822515d5070657583e31545064657b801f10ae0022090c21d008a0642085c01f0fca18e4004852900f500be335802f05b1040630b947881bf1dec2b2407185560374038801f0a52002406f80eb03d2077c0ea8b5b0ace0aa2038c01f01ba0aac16892532bfe042c15293c3024201c447b801103824f7c801842301be094c0fd87f9074a04042b781e10442425493241c181ba048447b820e823b)))) (q (q (ReplayFast.packedGroup 6 0x6549678037044601bc473803b008601dc0bc802728ba16143a9805300ca03cc06441418472153458d40f38a9a07ec066c1cb0f1103261118065019247a418a851d22a90326123825b0856317418040658142091c022907f20ae0d1403240a1a112416c1a2823900cb2dfc0e78b1480a7088c050805320920114827405380ca069402940a19f4a01147d04065a19e099c86a405380ca4414029910c80cb01142a6912f068a2d2a029c241068a2c52013c1a100de00dc01c92cf004e3e2c068924b1fd9009e0d0804300ee01bc01b803b0072239c96780270442014c111854d062607ec0e5821480a7088c83c8fd12202454c0d2830904721ec45898345066e1dc48ed4027834200e49678037044601bc01d80430ad605e4010813706f201140d29101048e0c04215825a8043475417b90811fae0c242a68105101e22cc1274003808606842b5817900ea12d425f8003031a00bc01091d521021534019825111664a1440782d90cf203343389113218a47e418180d5020a3f5a010c1790ad60684021818d005e236c0af8153012e01d40cf805320f2090c459883311b2440401082410492454c8bd822f273e3aa415985cf0c8e35e443340218ad6090c45888eb1e16025c050858723b61a54010863f0cca01943338755293e085c8eb8345013a0fc418f80d504fa454c0d982bf004d028612188b910da52448a98699004219940328667042e475c181876f12be0e3c14f829680a705e42b581a100860634017815f00ea19ac0918243116e235c7099059273e1a4416d402fa34646c409190728007010c03a84bf096a06842b58179032a0324a3680cd0142014c8d191b1214a46d42a5824f116622c4942942505b200bc0018fc7276a021481240a1814201d2066c06523aa19d48fe40658cd619a48ec40538ad6014c8ae915f2136454c2a58243116622c4942942505b200bc0018fb1276a021480b4053819a475485a91fd00a60d0c2a5824300ca22cc001928505b1033634c82410041032603a8319096a163425f81a10ad605e406680f3236242d406480a122b9032611c805306860324869821f0d3e0a749fb91fa81e70c6425a858d008606840bc80a101e6468c8a3803504761a64106876f236903ce336858d0ad6091c3b7802104861a64459915322be20cc0f340cd896a12fc0d0856b02f2444c879909106da4344050c0a10ff501de04b816103ea14d44a0894306be0b5403a4043812e010c0fa89410295010e01e80430d1a0334139404382fe025c1b5803d0342010c88990f301e6239c008913700ea01dc46d829500ba42448688129837609041be40f3812e0dac0bf8043222600f42b5817900da12ec0a88317016e09cc49c818d02be08bc3329117209605041544043812e0dac22f81a10ad605e402182bb0cda03cc03684bb02a20c5c05b8939031a057c11791b520e6451c34c82a881e7117c1b581a1057600f489b81fd204a46bc07980d11f8d010e0bf809706d600f4021812911ce004489b807511b60a54819805d216a06ec8ae823906fb0d0c5bf4129808605fc04b836b034201b425d8151062e02dc49c818d02be08bc19b91fd21020df48ae404382fe025c1b5803d034215ac0bc866d048e010c80e807d032a12ec12180b7116e08bc46b812906fd010e336836b007a06341b180b70976052c079913700ba0e0c0218fb101a2405a1c1cff501a23e5a1bfd15d20b2434446c92c704850df618482390ae50086010824286db1fc4064c0c904850aa62a782a904a10dae01e805f096201d215cc457004624b2153c2a70cdd043e3ba858c803300640fe836a8033006415c810f23a900661b691de8023004400c807486f30de4105804521010de683e82c120f10dd6838820b20e50dbe16091a286db082c8f9436b858201148e943618a9a07ea153d27904850a3e28f81a8837314d41af41938a3e0a9a023c0e103ea0db4150818d03721dbc023836b026306340c980970072058c0e283612c7e04c2023c0bf03ea0db4023836f031a04cc0c9825d04e224c437d81b701c2372c147939f02370dd408d8c2286eb06a406e895d0a3e0dc64a2919286df0a841b68775031a06e21b6c1a1259e03841b5c1b70205011e02384f2802f0dac15c801686d7469410591ae86d30da415c810f22f50da68c4820b22f90d9e02291a2804719f40598784803f008c00f41d383a6007a18cc319003d02e605c801e862f0c5c00f4347868e007a1b2d16b003d0306060801e86c713f400f42f985f2007a1afd457003d0406080801e86470c8c00f435daade007a0ffc1ff003d0186030801e850b0a1400f40c5818a007a1add44d003d0426084801e86b30d8c00f4215842a007a0b6c16d003d092e125801e849b093400f4117822e007a1aac7e3003d06e60dc801e804b009400f434d92d2007a04fc09f003d0cf64b5801e84e709cc00f41c98392007a132c265003d0cce309801e865b159c00f432989ee007a193c3cd003d0c8641f801e8637232400f43118dfa007a187cdb3003d0c162fc801e85fb0e2c00f42f58aa2007a179d4db003d0baea64801e85bf35b400f42cba986007a162cddf003d0a66ac9801e8527560400f4291aafa007a143cddb003d09dea60801e84d752ec00f42698766007a131d25f003d08a69f0801e844748e400f41f5a752007a0f5d365003d) (q (ReplayFast.packedGroup 6 0x2c437d824501363f547f08fcb02ee3e3a013c02700de06840018481039609dc2df836302a612e46db8131031a05740db8263287a03343b2939f02120b8c1f588b5013a0a4406592bd077e036404883310422032c168851b110e0394752880b103a02d49948377169e1ec2098c0030902025c0b0853503ca123c1b2818d2721003e256800e825306140db411f8e2e026c07f40a9823e05844e8845d097602a208fc45d023e0e84070412382aa04b208ec2df27c608f40fc411b854a0c6c0e841198df6055c09c40b38cfa02cc0e58784800b0ef4002410f89c6139405840fd868e040a07dc22d24f20b6207cc0f90aea0bfa07ccf9b0aee3f6a079c2e717de0a8a071d0b5008a42b205ec0bd173d038601e901c8193146c15040bf84ba02fa052c0e10249002e15080b703960294004800b05f204640b081d50205031e13f811c814b09c40ea80bf0542072c0818125002502263ce808881470acc17a40a19e4e066c36c408981f60c0c07e80f880f302ec328407385de210c176404d809a039c044846a80e3143c8c14047818607340514011808e0042017c3b50559005e0db86c3005e049400b80b700e1005e0ed823f058e00bc00c8073029248cc6a6822122b61e043ba801723ee0d140f18b4a80e70b1c0fd4071803205843f940658312031a017c00905a6019404b8071005e0062038c0970016058403940658d860a82029c0530a5609c400082ef003e0194038800100ef0bbc00f810280e31e043bd805300960004177825f05da14ac32986bd033a48cc211826506ae071c19a8f67054a05fc1fa8275047e0d5c1528265066a13340c682c7187e01a66a6805d05ba0aec87982f120e501761c0837b19b5014e000865305421dec3c082ed05de014c0ce814903aa108c13281c304e2071c7b3817f03b60fd417d8275031a01e40a680b480a71aa405b800f024a040a000c1b70746072c354821500021ab4353818503fe492c02f884529960cbc0e8805300b60af403a4053910e069a000c05d00f600040e58052800301ec02e800100a50196187810280a700f40d0901d24620e1a000c07b05de0bb4129805d0d4e014c35687cf00961e040008dc709ce00f40bf883b203a0b3c1e1855a80bb014c295807b0086049402e877b03961b0c17682c70206099419a864d1a990176354807b0086049435382710342017419086ad061e492c081805f299609e202fc2e90f42105c926405d83da47c2029c27f0d5247dc10591e302fe503c17e806900b60472021c09702a2009e01381cb005a010a023c0470416469a021c04300061204013953f032a00e408191372b59010e02181590205011e24082af06dd010e0a9805b031a038411180a50a55009e00382a080230d9c8d8400784ee09c429540038086009c00180070022011c0224011800e009c00180430022011e35e80218982121c03780970392011c1ad80e1034206dc081816302b208d4ad682ed010a046a008c0070d7a009c00181c90086011c1ad82a1016e038403b81a102f2239c0088075287e0cec0e9962d007606dc0fd81db20f6469403c80c90ede153c8f04007804e000c0e48043008e0d6c010805323aa477c0ed804723ce01748828673012e02a405b805f0b0a001a02fc1a1234e025c2b5817911d206340af822f20fa45541218309006208e456d88b280bb011c8ef81c906b60384916800702b206dc0c940078ad605e412188b1284a42bc0d091a7016e025c05480e10ad605e40db813303a645541a181af000d014e3a98097004e000c017c2a1016e06aa010c097004e000c02182a1016e00840d1802f0982121c0378097015209742e285c30392011c03b81a100a60174967819511b6161405081b700e21e1c34590c52452527c920880d1cf20adc161806500bd02860e480cb01420366174828304a90286443805e80cb03648c9405fa072038c80f405d805e014c023856b02f251b402e81b705da01c48ce9193054e466a02ec02f28da01bc0e4804706b6038403b81a104ca017495288b503260514903405d84ca025c05485c50b860384086832b063a09641e984170205014e04b8135015100be04b80a9026a011c01784c100de07241ad82a1016e01dc0d0856b02f2074c0298585032a017c032805d0a960944459928505b219bc01a912880cb0a84070876f0261017e8dd893722c6148c85c405d80ba1dbc8e4405d80ba1dbc0ad405d8352134c12b90bf010a40f45bf834322cd014e05b81d3008e00bc04b80a901c206842b5817911d24e940c6805d0a9a014a02ed0770142413a029c03305b2222495a8250805f19e433891288043009c00181c90086011c1ad80b701c201dc0d0817911ce004403a943f03a658b401d80210ea6076c03c91bb22c6420c7ee814080430a8405b80970ad6161c00b87750041009e02180770342025c02d805900be01b402e858d06c656b447385bf01ae009c08781f7216a47540dd8bdb0a961dbc8fe40278d7a07dc1b38045215a04a48a94003808601dc0d0856b02f2000c0378037007600e447392cf032a009c0328053005e048c8784065a0e641c43a9804520ed00be111856b00a61af4017945d0b0a048c7e29145034a08ec066830080a7014c2c284572361014e02991a30ea6469a029c22300a61d4c10a854d039607ea029c22301e5009e0d080030072) (ReplayFast.packedGroup 6 0x40a18149006e3d0c7db81a5164100de21381bf0e2201c480d4015801a15c42b68575003e001c001806f02f205dc70d8e1f20da524482982411c26015c46888cf11aa260c94288330e264b6c95a8341067e37fc115854b0a8e41ac01b8015218a0c0c1c784330ede41ba01bc66b006a081c4638e03060e1d5a006c1a1005e007c00581790019002e00184bb096246240d0917500de00bc0008007006e002c1524037816e06848ba80a5005e007c00092cf00fa074c1b8814280170294000856b0aea4664a488371028609a40ea80870db207aa001c02f0002000c02182a50016449c07a802f0086449c09084e709da049413881a1003e0b04768917320c23b3c0038209006e012c194803d008215547424041834200bc3c3403d9d9e3b4407780a90ab2463418680b4806f0684000829716b5002e0d0802f003e05e4005802080070684017801f000614ac8c98021058200f423d91890c8e1232001c02f003e000c05c8481024100be00f8001034200bc1528043259e371c0dc8037030a0004052917d06c2418a01bc043051d00be0208055006e00ba02ac56b224a015405783130bb90156020801f03420384020856b224a068400f8001058e01548bd8575230a1dd43b88225011a0eb46a6405580820b1c00e801f0002015413481fb01be093202ac041041615ac892822105c208842b5912503420104107836900b6007400f831300ea05ec8c7803b04120d1402a80e9162901062b59125097e01048c4857505421dd48cc4041897e0a3c13881d50057029401540378a3605e425e800a805f146c0ed836900864492010d17d232645d40bb9062803f0634003400da2e245dc133905c800f00bc0068007003e1dd40608036803f001c020876f0e92036c088800d0f9e000400f8143024a0a647b78062803f0104006801f0d6e4e7c3b48036803f003402c8037000e00bc036800d062e0084040802b0532007c29b40598342003400080770e2d0106006802f000e044406081a1032a00043c3946d054a04940208059096a4e2414789370285016625884b5039204940d0806d000209c40a8817509f201ac0a1929701da0a2438b404183c2062c0ee402f805e12040019126805f00bc2958043001a00de092802a805f001c0bc802f0eea002c00c402f8002031406382a4801b00340a48151045208f40cb400d845205240e383b5001a012400f8ed2801b05cc114813f029208f49f18269000e1f3c0008179034200bc1768ea9051e06a4075800d0ad603043ba80370132130c59b875116ed0036114813f27c606840ca8149047a071c134800c805f06840ca8039226e08a2006c00d005d00de7de8fb51f260db47d6402f9d52000417681a1005e08dc0208bef006d01061da80950e3652c4498946d286500de0c8811e805f3aa400082ed00720684017803717de03fc166809a801b000415281a1000e44943ba800c806f51b43c386d9042d001e0038037029208f201bc00101f900ae0008102800f000407e830f045201640a481c7076a09a475493e300020bb40158007054a0d1c12e8271027e0a840ca943f096a12fc00686d90f1651b438d8717013603ca006c00105da0784057842f01ed001e00182770902251a000c1b704c6001c09281a10a36022c000812f06360a4c14383ef06aa042401b86031b9613ac1e484470782105c38880cb257a1e8475488450646061403684b5001a09e402081cf017602cc06c9029205e406402b805f0ffe2c8c4c1404186aa04bc1f78447082e09e43d0884501961c4414386df00820804a6c8bdb00be0a0449e80d1017a0d3c29987911b9e086a02fc71101b2091c807404184f62be45c180991f0d0036086864e8003098c003812503420744000806f053612ec25a84bf00820fac1f482e9254a0a7413281ad0dae02c437d8fd90aee020c2ba8f9929220032020c1cb000212fc25a84bb000e07440458263024a06843d094c705ca032c020818d04f2221c38880b30aee3fe2020c1a1298e098c3d082e5000e0494065871104f2221c06c902f1fde05dc8144037876e524a000c52b04e20ccc000852b006e001c893924b0082017c44381f680bf00040d0868903961e2a020c08b24c2001c893800104c604940d082e52c06024c01e847528161a240a580e127a23cac4209010806f00040d0808f006e1d9c0664037811e001c000852b224e09c409280410666492c04981f7006e57cc04e86af110e105c05582ce80830014131803d286a139c054805f033a010202fc263007a4f44000808b0342492c07282e5013a1abc0e5805e81cb492c0039127024a221c05982c101b31c4413c903e81671c4413c9034808309c40a482c5083207fc2ec8041087e03c2047c0010a5609c4003808b03420ccc92581cb0692035c48f80b30b8e141c4a182190592016c0c6873106be023c9de40b387820ee4148409d83420332000c2630342001c89280b300025712049c1f701a2053a045c263000e04940d0819b060a06d41ae9545282e4fc43d7831304e20fac29580b10df601bc25d82e9254a0d4414e81ad0107173404d8fe11fb23f547d980931bfd010604582b100c1009e02092ea800f009c0e58007036d009e0418129067a36dc02180030902068409881cb036e0b8c3c5943d04ee24e42df8363031a009c37d8339254a02440d682aa8123))) (q (ReplayFast.packedGroup 6 0x240068025001d00a601c8151271a05640094007800e0014009800726d200e4983811d0301009e6ad81a91ec6167c63a832d1965009606e806f000609941764021800a2d6a007c039001d006601c825d0222035a007c445271a0712006c159000d00060008d4c801700040164005807200040e58327001a00bc1cc839f06b2002400781b70016067416282df08320d341aa947d000a092c758880706a601840568021051a009a005c039039609ac01c81cb064e00341cc8001005e0d64004800f003205c400580250235006601c831b0072003c00081cb001a00bc1ac800907320c9c0e88019004b04f409d81df1601006601c801900521d640e5800d073200bc00780250142059c3b981d100024154193839f025a05c41ac80090b2e01e47f28ffb01123fda014c039004a00640e5800d005e0d640d4800f03a2000482a832729ee0e640b88009212a019c443803d1efe02643ad40258072003400c8233001e0744017800120aa072c1ac832729ee0e7c096839902e2002423480670dae05947c440198072003c0e881b7001a00bc25a800120aa072c1ac832729ee0e640b8811501f2221ca6586d6801f00e400081cb064e00341cf800f025a00bc1ac80090032009418d94cb0162009e36b86fb02ae3e3a012c00f004300e4000800d073e072c193802f06b205940044019800200ac44380cb001a00041cc911f0072003401780290e2200040e58327073e003c0968359001200843ad81a9013253dc00c40219ff205f47f740199efe05f47be400f8072003401781cb004a003c9e383650ee612b4179400f807214d40e5802502c200341cf802f064e000424a85df03721dcc007400d8072072c135803903960c9c0008027004200340008019223e00ae9ef82c480330004010803105be506c4438018804300cc0e5878b006a1a2c01c81cb0fea0084019878b00560d64018800d064e24e401a8647273e07c404840358396105c0108033056a141a019c02b097e06da013c12b2891008601c831a801b00e40e5800100421da406687850046009c004803306b200340f780cf0e3a1d1a013c00100f600e401081cb0ed2033401a816b00461e140b4841504c20c9c1ac84950d96013c01b802501a602fc0b685c502020a3c0138a370e8e252c185926303520a2c087806502dd00de0e580210ed203342598214804f0fa431d8027072100d62c6811709660ae2010c0390396000401a82710042034a01ac0350072072c193800129ed00d60e59589007200d401b803103960c9c01f80410df61b5c023826c808300e40e5832700025364091403f807200d401b803103960c9c18d81d10df61b5c09c80c302763e240c48f94806b00e4018841503960c9c00082c5006a0d5404f844704960facb3086d7023100de0008036807b00f409d8950807b221c7fc4039829200e400092fb007206dc0e58041000205242de85c7007e0bac142844b042600bc01e9055097618940ec87730abd010604b8039006205242f3403d812e12d48934039812e00e40928149020500e60a49368806f57fc3254035839607fa019c001021500c600080128017032485e8033218600dc25d84b5216242dc33586970062426401a800b218e152c10680fb048e08ec2ba90ab213a08cc864400b819242f401b84bb216200c484c80350066430c25a90b70cd6002c821854d02ee42ac07d85750ee64322005c031213200dc06490bd096a42dc25d90b10066430c01c801f0012522c84e823b006a1a5c335930d0ffa2344181928500160b642a085970c8604b2018c03d218e11348558031069500f60188009007a061c821403d806600c439495ff007a089c192878a807b032485e803709761ca41654031819242f401b84bb216200cc8618179003e00c201bc0c90a5642f2019c0c9030a42f2018c26720850066137818903063f92008c02f0022006400f807a805f068403d401980320484015802f06f20a94163823f23aa00c417b8679006620e496487ef043900ce184812704be0bba018d1d50066441c6e5803b22ba47e417791a100ea07cc338828303ee016c0a7807f01c61364026402f86e600bc1bc8045058200c401b910080630b0401582a5058e23641848031106e23bc08380e701c6016c08284af026d00de01d818e805f05e403d402b800201ea010c29b00f5007614d8113003a000417682ef04a6097c0218125054a007c0d086bd04e21334010924b226e081418780a704621dec01782c700560dd45b681a51f8900be1638269000201746a6402b84d2007c0d0800104160b1c03440218536044c00082ef003e01cc0bd81d6803b000417784ed09d620ec0eb8072802b000405182ec801b0fa41cf82028017051c1b140038006146c00581d504e20a3a005c0030a3600aa001c01f001600bc00680070006068401084b500de01b40008179006e005415292cf00fa00f48bf90650a9a094400e88b2807b0004152809702f21a5c12188b126360b5c02b8051008205dc89d803d2035010604b800120a63fa401ec22f010a16fc0d88102806f462c830817722f5005600f800b005e0034001806f02f200548bf90650a9a0074459822a803b00cc942880f05b2199433c867121ca466c10b80d5060604147de40158aea007400f800b001a001c001806f0002005482f9185292244ec120814304ca) (q (ReplayFast.packedGroup 3 0x94013400b800a01249ac400983320002003c0010f9e09c4001c03901ad000600280010052003a000c001005a004a000c009000a007c012817b000e001401280dd0006007c00682a50016407400a80e10076004402986cf2736008c33e8565002e14ac00e801903c60b1c0004019858e2c6a00bc311002d00260d0801b007200bc0a880210011001e01c8007005e054400c8027000a4e140044027800a00a200cc039000e00bc0a881c10072001c0178151003200140f48021037a009c6ae4007800e00ac016c01b0043077c0f480208057001c0bc800f800a4da2003c007000a003c00980298016040a007c0050052) (ReplayFast.packedGroup 0 0x21f3c0018005000e002c00980090a56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37983 : (runProg 6 (evenMask 217) (s37983,get4 s37983 0) p37983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [12] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h56 h68 h72 h80 h84 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,Z7083,(R u1 Z3 1)⟩,⟨Z900,(R (R Z4499 u56 56) u120 120),Z7789,Z900⟩,⟨(R u29 Z1554 29),(R (R (R Z5336 u56 56) u84 84) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2365 109),Z6148,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3620,Z7259,(R u1 Z206 1)⟩,⟨Z1132,Z4920,Z1132,Z1132⟩,⟨Z1765,(R (R Z5477 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z6369,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z479,Z3875,Z7522,Z479⟩,⟨Z1304,Z5061,Z1304,Z1304⟩,⟨Z1975,(R (R Z5621 u56 56) u120 120),Z1975,Z1975⟩,⟨Z2787,Z6524,Z2787,Z2787⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4195,Z7647,(R u44 (R u16 Z572 16) 44)⟩,⟨Z1424,(R Z5197 u84 84),Z1424,Z1424⟩,⟨Z2231,Z5810,Z2231,Z2231⟩,⟨(R u124 Z3096 124),Z6887,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3456,Z7113,(R u65 Z28 65)⟩,⟨Z958,Z4551,Z958,Z958⟩,⟨(R u93 Z1592 93),(R Z5368 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2424 109),Z6188,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z282,Z3680,Z7335,Z282⟩,⟨Z1155,(R Z4947 u84 84),Z1155,Z1155⟩,⟨Z1824,Z5525,Z1824,Z1824⟩,⟨(R u49 Z2589 49),Z6406,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z502,(R Z4058 u84 84),Z7542,Z502⟩,⟨Z1343,(R (R (R Z5084 u56 56) u84 84) u120 120),Z1343,Z1343⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5662,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u113 Z2933 113),Z6568,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4240 u56 56) u120 120),Z7686,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1455 124),Z5228,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u44 Z2255 44),Z5938,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3180,Z6949,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3503,Z7165,(R u65 Z67 65)⟩,⟨Z998,(R (R Z4608 u56 56) u120 120),Z998,Z998⟩,⟨Z1650,(R Z5401 u84 84),Z1650,Z1650⟩,⟨(R u49 Z2494 49),Z6238,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z340,Z3739,Z7386,Z340⟩,⟨Z1193,(R (R Z4987 u56 56) u120 120),Z1193,Z1193⟩,⟨(R Z1865 u108 108),(R (R Z5555 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6445,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z529,(R (R Z4107 u56 56) u120 120),Z7572,Z529⟩,⟨Z1365,Z5122,Z1365,Z1365⟩,⟨Z2136,Z5720,Z2136,Z2136⟩,⟨(R u124 Z2986 124),Z6612,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z768,(R (R (R Z4298 u56 56) u84 84) u120 120),Z7709,Z768⟩,⟨(R u93 Z1490 93),Z5257,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z6068,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3242,Z6978,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3574,Z7229,(R u65 Z125 65)⟩,⟨Z1101,(R (R Z4694 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1723,Z5438,Z1723,Z1723⟩,⟨(R u113 Z2519 113),Z6280,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3823,Z7503,(R u8 Z369 8)⟩,⟨(R u8 Z1215 8),Z5024,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1948,(R (R Z5594 u56 56) u120 120),Z1948,Z1948⟩,⟨Z2742,Z6480,Z2742,Z2742⟩⟩,⟨⟨Z550,Z4151,Z7604,Z550⟩,⟨Z1403,(R (R Z5153 u56 56) u120 120),Z1403,Z1403⟩,⟨(R Z2184 u108 108),(R (R Z5757 u56 56) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3031 124),Z6676,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z789 16),Z4395,Z7745,(R u16 Z789 16)⟩,⟨(R u29 Z1507 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),Z6108,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3297 124),Z7022,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3339,Z7087,(R u1 Z11 1)⟩,⟨Z908,Z4519,Z7810,Z908⟩,⟨(R u29 Z1564 29),(R Z5343 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z6156,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3637,Z7281,(R u65 Z227 65)⟩,⟨Z1137,Z4925,Z1137,Z1137⟩,⟨Z1800,Z5493,Z1800,Z1800⟩,⟨(R u113 Z2556 113),Z6378,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z485,Z3879,Z7527,Z485⟩,⟨Z1321,Z5068,Z1321,Z1321⟩,⟨(R u39 Z1984 39),Z5636,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2831,Z6534,Z2831,Z2831⟩⟩,⟨⟨(R u44 Z581 44),Z4211,Z7652,(R u44 Z581 44)⟩,⟨(R Z1436 u60 60),(R Z5207 u84 84),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R Z2237 u108 108),Z5842,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z6901,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3463,Z7124,Z35⟩,⟨Z979,Z4567,Z979,Z979⟩,⟨Z1604,(R Z5373 u84 84),Z1604,Z1604⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6198,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨Z293,Z3707,Z7351,Z293⟩,⟨Z1171,Z4959,Z1171,Z1171⟩,⟨(R u44 Z1832 44),Z5530,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2603 113),Z6414,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z506,Z4075,Z7552,Z506⟩,⟨Z1349,Z5091,Z1349,Z1349⟩,⟨Z2067,Z5675,Z2067,Z2067⟩,⟨Z2946,Z6580,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z684 16),(R Z4256 u84 84),Z7692,(R u16 Z684 16)⟩,⟨(R u29 Z1471 29),Z5234,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u44 Z2264 44),Z6036,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3195,Z6956,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3528,Z7205,(R u65 Z71 65)⟩,⟨Z1007,Z4651,Z1007,Z1007⟩,⟨(R Z1656 u80 80),(R Z5411 u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2507 113),Z6246,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3765,Z7397,(R (R Z349 u72 72) u103 103)⟩,⟨Z1197,(R (R Z4998 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u109 Z1917 109),Z5571,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6452,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z535,Z4123,Z7580,Z535⟩,⟨Z1374,Z5129,Z1374,Z1374⟩,⟨(R u44 Z2149 44),Z5732,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2999,Z6620,Z2999,Z2999⟩⟩,⟨⟨(R Z774 u80 80),Z4316,Z7720,(R Z774 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z6080,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3260,Z6984,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3582,Z7234,(R u65 Z129 65)⟩,⟨Z1111,(R (R Z4715 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1736,Z5449,Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z6290,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3848,Z7508,(R u65 Z434 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5037,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1957,Z5601,Z1957,Z1957⟩,⟨Z2768,Z6488,Z2768,Z2768⟩⟩,⟨⟨Z557,Z4163,Z7620,Z557⟩,⟨Z1408,(R (R Z5161 u56 56) u120 120),Z1408,Z1408⟩,⟨(R Z2188 u108 108),(R (R Z5775 u56 56) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3035 124),Z6684,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4442,Z7757,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1527 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2337 45),Z6120,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3306,Z7041,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,Z7092,(R u65 Z20 65)⟩,⟨(R Z930 u84 84),Z4530,Z7846,(R Z930 u84 84)⟩,⟨(R u29 Z1568 29),(R Z5352 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6172,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z247,Z3644,Z7311,Z247⟩,⟨Z1142,Z4932,Z1142,Z1142⟩,⟨(R Z1814 u103 103),Z5502,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,Z6386,Z2575,Z2575⟩⟩,⟨⟨Z491,Z3883,Z7531,Z491⟩,⟨Z1329,(R Z5073 u84 84),Z1329,Z1329⟩,⟨(R u39 Z1998 39),(R (R Z5648 u56 56) u120 120),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6546,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u68 Z599 68),Z4219,Z7659,(R u68 Z599 68)⟩,⟨Z1440,Z5213,Z1440,Z1440⟩,⟨Z2241,Z5852,Z2241,Z2241⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6914,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,Z7137,(R u1 Z43 1)⟩,⟨(R Z985 u84 84),Z4583,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1624,(R Z5380 u84 84),Z1624,Z1624⟩,⟨Z2475,Z6210,Z2475,Z2475⟩⟩,⟨⟨(R Z297 u72 72),Z3725,Z7361,(R Z297 u72 72)⟩,⟨Z1177,Z4970,Z1177,Z1177⟩,⟨(R u68 Z1848 68),Z5537,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2613 113),Z6426,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z510,Z4087,Z7558,Z510⟩,⟨Z1354,Z5104,Z1354,Z1354⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5694 u56 56) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2970 u60 60),Z6588,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4274 u84 84),Z7699,(R Z719 u80 80)⟩,⟨(R u29 Z1480 29),Z5240,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6052,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3208,Z6962,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,Z7211,(R u1 Z101 1)⟩,⟨(R u29 Z1051 29),(R (R Z4660 u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5420,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z6258,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3794,Z7492,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1201,Z5006,Z1201,Z1201⟩,⟨Z1931,(R (R Z5582 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u49 Z2682 49),Z6460,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z541,Z4134,Z7585,Z541⟩,⟨Z1383,(R (R Z5134 u56 56) u120 120),Z1383,Z1383⟩,⟨Z2156,Z5738,Z2156,Z2156⟩,⟨(R Z3020 u60 60),Z6654,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 Z780 16),Z4336,Z7731,(R u16 Z780 16)⟩,⟨(R u93 Z1498 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),Z6086,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3267,Z6992,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u84 84),Z3591,Z7238,(R (R (R u68 Z188 68) u72 72) u84 84)⟩,⟨Z1119,(R (R Z4720 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1752,Z5458,Z1752,Z1752⟩,⟨(R u49 Z2528 49),Z6354,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3855,Z7512,(R u65 Z452 65)⟩,⟨Z1254,(R (R Z5047 u56 56) u120 120),Z1254,Z1254⟩,⟨Z1966,Z5606,Z1966,Z1966⟩,⟨Z2778,Z6496,Z2778,Z2778⟩⟩,⟨⟨Z561,Z4170,Z7633,Z561⟩,⟨Z1412,(R (R Z5179 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u44 Z2194 44),Z5797,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u124 Z3080 124),Z6696,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4456 u56 56) u120 120),Z7764,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),(R Z5317 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),Z6128,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3318,Z7054,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3430,Z7103,(R u65 Z24 65)⟩,⟨Z934,(R (R Z4539 u56 56) u120 120),Z934,Z934⟩,⟨(R u93 Z1582 93),(R Z5358 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2411 109),Z6184,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3671,Z7319,(R u8 Z262 8)⟩,⟨Z1146,(R Z4940 u84 84),Z1146,Z1146⟩,⟨Z1819,Z5510,Z1819,Z1819⟩,⟨(R u49 Z2579 49),Z6400,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z498,Z3935,Z7537,Z498⟩,⟨Z1335,(R Z5079 u84 84),Z1335,Z1335⟩,⟨(R u39 Z2002 39),Z5657,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u49 Z2895 49),Z6554,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4234,Z7665,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1446 124),Z5223,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2247 44),(R (R Z5864 u56 56) u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6927,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3495,Z7146,(R u68 (R u65 Z63 65) 68)⟩,⟨Z991,Z4599,Z991,Z991⟩,⟨Z1637,(R (R (R Z5386 u56 56) u84 84) u120 120),Z1637,Z1637⟩,⟨(R (R Z2486 u80 80) u108 108),Z6220,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u8 Z308 8),Z3732,Z7371,(R u8 Z308 8)⟩,⟨Z1184,Z4979,Z1184,Z1184⟩,⟨Z1856,Z5545,Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z6434,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z518,Z4099,Z7567,Z518⟩,⟨Z1358,Z5116,Z1358,Z1358⟩,⟨(R u109 Z2116 109),(R (R Z5704 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2976 124),Z6600,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z724,(R Z4288 u84 84),Z7704,Z724⟩,⟨(R u93 Z1486 93),Z5247,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z6060,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3232,Z6973,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3564,Z7218,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u93 Z1082 93),(R (R Z4679 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5432,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z6272,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3800,Z7497,(R u16 (R u8 Z362 8) 16)⟩,⟨(R u8 Z1207 8),Z5011,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1943,Z5588,Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z6472,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z545,Z4146,Z7596,Z545⟩,⟨Z1395,Z5142,Z1395,Z1395⟩,⟨Z2179,Z5746,Z2179,Z2179⟩,⟨(R u124 Z3026 124),Z6664,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4355 u56 56) u120 120),Z7738,(R u16 Z784 16)⟩,⟨(R u29 Z1502 29),Z5292,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),Z6100,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3291 124),Z7004,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u84 84),Z3613,Z7248,(R (R (R u68 Z192 68) u72 72) u84 84)⟩,⟨Z1125,Z4911,Z1125,Z1125⟩,⟨Z1760,Z5463,Z1760,Z1760⟩,⟨(R u49 Z2532 49),Z6362,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z471,Z3866,Z7517,Z471⟩,⟨(R u93 Z1287 93),(R Z5057 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1971,Z5612,Z1971,Z1971⟩,⟨(R Z2783 u120 120),Z6512,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z565,Z4182,Z7642,Z565⟩,⟨Z1416,(R Z5193 u84 84),Z1416,Z1416⟩,⟨(R u44 Z2199 44),Z5802,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3087 124),Z6708,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4475,Z7782,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),(R (R (R Z5323 u56 56) u84 84) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),Z6136,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3324,Z7064,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3333,Z7084,(R u1 Z5 1)⟩,⟨Z901,(R (R Z4500 u56 56) u120 120),Z7792,Z901⟩,⟨(R u29 Z1555 29),(R Z5340 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,Z6150,Z2382,Z2382⟩⟩,⟨⟨(R u1 Z207 1),Z3632,Z7266,(R u1 Z207 1)⟩,⟨Z1133,(R Z4921 u84 84),Z1133,Z1133⟩,⟨(R u39 Z1770 39),Z5480,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2553 113),Z6370,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z481,Z3876,Z7523,Z481⟩,⟨Z1307,Z5062,Z1307,Z1307⟩,⟨Z1976,Z5632,Z1976,Z1976⟩,⟨(R u39 Z2801 39),Z6528,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u44 Z575 44),Z4196,Z7648,(R u44 Z575 44)⟩,⟨Z1425,(R Z5199 u84 84),Z1425,Z1425⟩,⟨Z2233,(R (R Z5812 u56 56) u120 120),Z2233,Z2233⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6889,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,Z7114,(R u65 Z29 65)⟩,⟨Z959,Z4554,Z959,Z959⟩,⟨(R u93 Z1593 93),(R (R (R Z5369 u56 56) u84 84) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z6192,Z2435,Z2435⟩⟩,⟨⟨Z290,Z3682,Z7341,Z290⟩,⟨Z1158,(R (R (R Z4948 u56 56) u84 84) u120 120),Z1158,Z1158⟩,⟨(R u44 Z1826 44),Z5526,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2590 49),Z6408,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z503,(R Z4060 u84 84),Z7543,Z503⟩,⟨Z1345,(R Z5087 u84 84),Z1345,Z1345⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5666,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u113 Z2934 113),Z6570,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z671,Z4246,Z7688,Z671⟩,⟨(R u124 Z1458 124),Z5229,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u44 Z2257 44),Z6030,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3181,Z6951,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,Z7187,(R u65 Z68 65)⟩,⟨Z1000,Z4615,Z1000,Z1000⟩,⟨(R Z1653 u80 80),(R (R (R Z5404 u56 56) u84 84) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2496 49),Z6240,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z343,Z3741,Z7387,Z343⟩,⟨Z1194,Z4991,Z1194,Z1194⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5567,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2651 u56 56),Z6446,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z531,(R (R Z4108 u56 56) u120 120),Z7573,Z531⟩,⟨Z1368,(R (R Z5123 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u44 Z2138 44),(R (R Z5721 u56 56) u120 120),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z2987 124),Z6614,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4300 u56 56) u84 84) u120 120),Z7711,(R Z771 u80 80)⟩,⟨(R u93 Z1491 93),Z5259,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),Z6070,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3254,Z6981,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,Z7230,(R u65 Z126 65)⟩,⟨Z1102,(R (R Z4695 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1733,(R (R Z5439 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u113 Z2521 113),Z6284,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3830,Z7504,(R u16 (R u8 Z373 8) 16)⟩,⟨(R u8 Z1218 8),(R (R Z5025 u56 56) u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1949,Z5596,Z1949,Z1949⟩,⟨Z2754,Z6482,Z2754,Z2754⟩⟩,⟨⟨Z551,Z4155,Z7606,Z551⟩,⟨Z1405,Z5158,Z1405,Z1405⟩,⟨(R Z2185 u108 108),Z5768,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3032 124),Z6678,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z4407 u56 56) u120 120),Z7746,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1508 29),Z5305,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),Z6114,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3300,Z7029,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3393,Z7089,(R u1 Z15 1)⟩,⟨Z926,Z4520,Z7811,Z926⟩,⟨(R u29 Z1565 29),(R Z5345 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6162,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,Z7284,(R u65 Z232 65)⟩,⟨Z1138,Z4926,Z1138,Z1138⟩,⟨Z1811,(R (R Z5495 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u113 Z2557 113),Z6380,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z486,Z3880,Z7528,Z486⟩,⟨Z1322,(R (R Z5069 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u39 Z1987 39),(R (R Z5639 u56 56) u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6536,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4212,Z7654,(R u44 (R u16 Z584 16) 44)⟩,⟨(R Z1437 u60 60),Z5208,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2238 u108 108),(R (R Z5843 u56 56) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z6908,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,Z7128,(R u1 Z40 1)⟩,⟨Z980,(R (R Z4573 u56 56) u120 120),Z980,Z980⟩,⟨Z1606,(R Z5375 u84 84),Z1606,Z1606⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6200,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩⟩,⟨⟨(R Z294 u72 72),Z3710,Z7352,(R Z294 u72 72)⟩,⟨Z1172,Z4961,Z1172,Z1172⟩,⟨(R u44 Z1835 44),Z5532,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2604 113),Z6416,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z507,Z4079,Z7553,Z507⟩,⟨Z1350,Z5093,Z1350,Z1350⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z5676 u56 56) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2953,Z6582,Z2953,Z2953⟩⟩,⟨⟨Z696,(R Z4258 u84 84),Z7694,Z696⟩,⟨(R u29 Z1472 29),Z5236,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6046,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3205,Z6958,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z88,Z3530,Z7206,Z88⟩,⟨Z1042,Z4652,Z1042,Z1042⟩,⟨(R Z1657 u80 80),(R (R (R Z5413 u56 56) u84 84) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2508 113),Z6248,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3767,Z7489,(R (R Z350 u72 72) u103 103)⟩,⟨Z1198,Z5002,Z1198,Z1198⟩,⟨(R Z1920 u103 103),(R (R Z5573 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z2662 124),Z6454,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z536,Z4124,Z7582,Z536⟩,⟨Z1377,Z5131,Z1377,Z1377⟩,⟨(R u44 Z2150 44),Z5733,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3012,Z6624,Z3012,Z3012⟩⟩,⟨⟨Z776,Z4327,Z7724,Z776⟩,⟨(R u93 Z1495 93),Z5266,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z6082,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3261,Z6987,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3585,Z7235,(R u65 Z130 65)⟩,⟨Z1114,(R (R Z4716 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1737,(R (R Z5450 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2525 49),Z6292,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3850,Z7509,(R u65 Z440 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5038 u56 56) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1962,Z5602,Z1962,Z1962⟩,⟨Z2769,Z6489,Z2769,Z2769⟩⟩,⟨⟨Z558,Z4164,Z7624,Z558⟩,⟨Z1409,Z5172,Z1409,Z1409⟩,⟨Z2189,(R (R Z5779 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3041,Z6688,Z3041,Z3041⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4447,Z7760,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1528 93),Z5312,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2338 45),Z6122,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3309 124),Z7042,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,Z7093,(R u65 Z21 65)⟩,⟨(R Z931 u84 84),Z4531,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1569 29),(R Z5353 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6178,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z255,Z3647,Z7312,Z255⟩,⟨Z1143,(R (R Z4933 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1815,(R (R Z5504 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2576 49),Z6388,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z492,Z3884,Z7533,Z492⟩,⟨Z1330,(R Z5075 u84 84),Z1330,Z1330⟩,⟨(R u39 Z1999 39),(R (R Z5649 u56 56) u120 120),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6548,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u68 Z605 68),Z4220,Z7661,(R u68 Z605 68)⟩,⟨Z1442,Z5217,Z1442,Z1442⟩,⟨(R u44 Z2243 44),(R (R Z5853 u56 56) u120 120),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6920,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,Z7139,(R u1 Z44 1)⟩,⟨(R Z986 u84 84),Z4587,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u16 Z1625 16),(R Z5381 u84 84),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R Z2482 u108 108),Z6212,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z298,Z3726,Z7362,Z298⟩,⟨Z1180,Z4972,Z1180,Z1180⟩,⟨Z1850,(R (R Z5538 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2614 113),Z6428,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z511,Z4094,Z7559,Z511⟩,⟨Z1355,Z5109,Z1355,Z1355⟩,⟨(R u45 Z2084 45),Z5697,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2972 u60 60),Z6592,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4276 u84 84),Z7700,(R Z720 u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2298 45),Z6054,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3209,Z6966,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3540,Z7215,(R u1 Z102 1)⟩,⟨(R u93 Z1070 93),Z4668,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5422,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z6260,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3795,Z7493,(R u8 Z356 8)⟩,⟨Z1203,Z5007,Z1203,Z1203⟩,⟨Z1936,(R (R Z5583 u56 56) u120 120),Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z6462,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z542,Z4138,Z7588,Z542⟩,⟨Z1389,Z5138,Z1389,Z1389⟩,⟨Z2161,(R (R Z5739 u56 56) u120 120),Z2161,Z2161⟩,⟨(R Z3022 u60 60),Z6656,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u16 Z781 16),Z4343,Z7733,(R u16 Z781 16)⟩,⟨(R u93 Z1499 93),Z5280,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),Z6088,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3268,Z6995,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3594,Z7239,(R (R u68 Z189 68) u72 72)⟩,⟨Z1121,Z4731,Z1121,Z1121⟩,⟨Z1753,Z5459,Z1753,Z1753⟩,⟨(R u49 Z2529 49),Z6356,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z455,Z3856,Z7513,Z455⟩,⟨(R u29 Z1255 29),Z5050,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,Z5607,Z1967,Z1967⟩,⟨Z2780,Z6500,Z2780,Z2780⟩⟩,⟨⟨Z562,(R (R Z4174 u56 56) u120 120),Z7634,Z562⟩,⟨Z1413,(R (R Z5183 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u44 Z2196 44),(R (R Z5798 u56 56) u120 120),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u124 Z3082 124),Z6700,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4467,Z7770,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1532 93),(R Z5318 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2358 109),Z6130,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3319,Z7057,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3451,Z7108,(R u65 Z25 65)⟩,⟨Z936,(R (R Z4540 u56 56) u120 120),Z936,Z936⟩,⟨(R u93 Z1583 93),(R (R (R Z5359 u56 56) u84 84) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2412 109),Z6185,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3672,Z7323,(R u8 Z263 8)⟩,⟨Z1147,(R Z4941 u84 84),Z1147,Z1147⟩,⟨(R u44 Z1820 44),Z5516,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2586 49),Z6401,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z499,Z4050,Z7538,Z499⟩,⟨Z1336,(R Z5081 u84 84),Z1336,Z1336⟩,⟨Z2030,Z5658,Z2030,Z2030⟩,⟨(R u113 Z2921 113),Z6556,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4236,Z7673,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1449 124),Z5224,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u44 Z2249 44),(R (R Z5865 u56 56) u120 120),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3158,Z6930,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3496,Z7147,(R u68 (R u65 Z64 65) 68)⟩,⟨Z993,Z4604,Z993,Z993⟩,⟨Z1641,(R Z5397 u84 84),Z1641,Z1641⟩,⟨(R (R Z2487 u80 80) u108 108),Z6224,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3733,Z7375,(R u39 (R u8 Z309 8) 39)⟩,⟨Z1186,Z4980,Z1186,Z1186⟩,⟨(R u68 Z1857 68),(R (R Z5547 u56 56) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2626,Z6436,Z2626,Z2626⟩⟩,⟨⟨Z519,Z4102,Z7568,Z519⟩,⟨Z1359,Z5118,Z1359,Z1359⟩,⟨(R u109 Z2121 109),(R (R Z5713 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2983 124),Z6606,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4289 u84 84),Z7706,(R u16 Z729 16)⟩,⟨(R u93 Z1487 93),Z5252,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2312 45),Z6062,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3234,Z6974,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3566,Z7221,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u93 Z1083 93),(R (R Z4680 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5433,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z6274,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3811,Z7498,(R u8 Z363 8)⟩,⟨(R u8 Z1209 8),Z5014,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1945,Z5591,Z1945,Z1945⟩,⟨(R u113 Z2720 113),Z6474,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z546,Z4147,Z7597,Z546⟩,⟨Z1396,(R (R Z5144 u56 56) u120 120),Z1396,Z1396⟩,⟨Z2180,(R (R Z5748 u56 56) u120 120),Z2180,Z2180⟩,⟨(R u124 Z3028 124),Z6668,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R Z4356 u56 56) u120 120),Z7739,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1504 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,Z6102,Z2329,Z2329⟩,⟨Z3293,Z7007,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u84 84),Z3614,Z7249,(R (R (R u68 Z193 68) u72 72) u84 84)⟩,⟨Z1127,Z4912,Z1127,Z1127⟩,⟨Z1761,Z5464,Z1761,Z1761⟩,⟨(R u113 Z2549 113),Z6364,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z472,Z3868,Z7518,Z472⟩,⟨(R u93 Z1292 93),Z5058,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1972,(R (R Z5613 u56 56) u120 120),Z1972,Z1972⟩,⟨(R Z2784 u120 120),Z6514,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z568,Z4183,Z7643,Z568⟩,⟨Z1418,(R Z5194 u84 84),Z1418,Z1418⟩,⟨Z2205,(R (R Z5803 u56 56) u120 120),Z2205,Z2205⟩,⟨(R u124 Z3089 124),Z6712,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4479,Z7783,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1536 93),(R Z5328 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2362 109),Z6138,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3325,Z7065,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3335,Z7085,(R u1 Z6 1)⟩,⟨Z906,Z4515,Z7803,Z906⟩,⟨(R u29 Z1556 29),(R Z5341 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6152,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3633,Z7267,(R u65 Z221 65)⟩,⟨Z1134,Z4923,Z1134,Z1134⟩,⟨Z1789,Z5489,Z1789,Z1789⟩,⟨(R u113 Z2554 113),Z6371,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z482,Z3877,Z7525,Z482⟩,⟨Z1309,Z5064,Z1309,Z1309⟩,⟨(R u39 Z1978 39),Z5633,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u39 Z2807 39),Z6532,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u16 Z577 16),Z4203,Z7650,(R u16 Z577 16)⟩,⟨Z1427,(R Z5201 u84 84),Z1427,Z1427⟩,⟨Z2235,(R (R Z5813 u56 56) u120 120),Z2235,Z2235⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6893,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3460,Z7119,(R u65 Z31 65)⟩,⟨Z960,Z4555,Z960,Z960⟩,⟨(R u93 Z1594 93),(R Z5371 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6193,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨Z291,Z3684,Z7344,Z291⟩,⟨Z1167,Z4955,Z1167,Z1167⟩,⟨(R u44 Z1829 44),Z5527,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2591 49),Z6410,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z504,Z4063,Z7544,Z504⟩,⟨Z1347,Z5088,Z1347,Z1347⟩,⟨(R u8 Z2043 8),(R (R Z5668 u56 56) u120 120),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2939 113),Z6572,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z682 16),Z4251,Z7689,(R u16 Z682 16)⟩,⟨(R Z1460 u84 84),Z5230,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u44 Z2260 44),Z6032,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3182,Z6953,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,Z7203,(R u65 Z69 65)⟩,⟨Z1002,Z4619,Z1002,Z1002⟩,⟨Z1654,(R Z5407 u84 84),Z1654,Z1654⟩,⟨(R u49 Z2505 49),Z6242,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3756,Z7390,(R Z347 u72 72)⟩,⟨Z1195,Z4995,Z1195,Z1195⟩,⟨(R u109 Z1905 109),(R (R Z5568 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2652 u60 60),Z6448,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z533,Z4119,Z7578,Z533⟩,⟨Z1369,Z5125,Z1369,Z1369⟩,⟨(R u44 Z2140 44),Z5723,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u124 Z2988 124),Z6616,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4314,Z7718,(R Z772 u80 80)⟩,⟨(R u93 Z1492 93),Z5261,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),Z6072,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3258,Z6982,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3577,Z7232,(R u65 Z127 65)⟩,⟨Z1107,(R (R Z4696 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1734,Z5441,Z1734,Z1734⟩,⟨Z2522,Z6286,Z2522,Z2522⟩⟩,⟨⟨(R u8 (R Z376 u4 4) 8),Z3843,Z7506,(R u8 (R Z376 u4 4) 8)⟩,⟨Z1229,Z5027,Z1229,Z1229⟩,⟨Z1950,Z5598,Z1950,Z1950⟩,⟨(R Z2756 u56 56),Z6484,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z555,Z4156,Z7607,Z555⟩,⟨Z1406,Z5159,Z1406,Z1406⟩,⟨(R Z2186 u108 108),(R (R Z5770 u56 56) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3033 124),Z6680,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4426,Z7747,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1509 29),Z5306,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),Z6116,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3302 124),Z7037,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,Z7090,(R u1 Z18 1)⟩,⟨Z927,Z4526,Z7835,Z927⟩,⟨(R u29 Z1566 29),(R Z5347 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),Z6164,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,Z7285,(R u65 Z233 65)⟩,⟨Z1139,Z4928,Z1139,Z1139⟩,⟨(R Z1812 u103 103),(R (R Z5499 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),Z6382,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z488,Z3881,Z7529,Z488⟩,⟨Z1323,Z5071,Z1323,Z1323⟩,⟨(R u39 Z1989 39),(R (R Z5643 u56 56) u120 120),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2835 u120 120),Z6538,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u68 Z593 68),Z4214,Z7657,(R u68 Z593 68)⟩,⟨(R Z1438 u60 60),Z5209,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R Z2239 u108 108),(R (R Z5848 u56 56) u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3105,Z6909,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,Z7131,(R u1 Z41 1)⟩,⟨(R Z983 u84 84),(R (R Z4575 u56 56) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u16 Z1616 16),(R Z5376 u84 84),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u16 Z2455 16),Z6202,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z295 u72 72),Z3718,Z7353,(R Z295 u72 72)⟩,⟨Z1173,(R (R Z4962 u56 56) u120 120),Z1173,Z1173⟩,⟨Z1845,Z5533,Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z6418,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z508,Z4082,Z7554,Z508⟩,⟨Z1351,Z5096,Z1351,Z1351⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5678,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2965,Z6584,Z2965,Z2965⟩⟩,⟨⟨Z714,(R Z4266 u84 84),Z7696,Z714⟩,⟨(R u29 Z1474 29),Z5237,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6048,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3206,Z6959,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3531,Z7207,(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),(R (R Z4658 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1658 u80 80),(R (R (R Z5414 u56 56) u84 84) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2509 113),Z6252,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3773,Z7490,(R (R Z351 u72 72) u103 103)⟩,⟨Z1199,Z5003,Z1199,Z1199⟩,⟨Z1924,(R (R Z5577 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u124 Z2668 124),Z6456,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z537,(R Z4126 u84 84),Z7583,Z537⟩,⟨Z1380,Z5132,Z1380,Z1380⟩,⟨(R u44 Z2151 44),(R (R Z5734 u56 56) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3017,Z6625,Z3017,Z3017⟩⟩,⟨⟨(R u16 Z778 16),Z4330,Z7725,(R u16 Z778 16)⟩,⟨(R u93 Z1496 93),Z5267,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),Z6084,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,Z6989,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3587,Z7236,(R u68 Z176 68)⟩,⟨Z1116,(R (R Z4718 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1749,Z5452,Z1749,Z1749⟩,⟨(R u49 Z2526 49),Z6350,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3852,Z7510,(R u65 Z446 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z5042,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1963,Z5603,Z1963,Z1963⟩,⟨Z2770,Z6490,Z2770,Z2770⟩⟩,⟨⟨Z559,Z4167,Z7625,Z559⟩,⟨Z1410,(R (R Z5174 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u44 Z2191 44),(R (R Z5784 u56 56) u120 120),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3051,Z6692,Z3051,Z3051⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4454 u56 56) u120 120),Z7761,(R u16 Z796 16)⟩,⟨(R u93 Z1529 93),(R Z5313 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2339 45),Z6124,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3314 u120 120),Z7044,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3422,Z7096,(R u65 Z22 65)⟩,⟨(R Z932 u84 84),(R (R Z4537 u56 56) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1580 93),(R Z5354 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2398 45),Z6180,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z257,Z3649,Z7316,Z257⟩,⟨Z1144,Z4936,Z1144,Z1144⟩,⟨(R Z1817 u103 103),(R (R Z5505 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),Z6392,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z496,Z3885,Z7535,Z496⟩,⟨Z1332,(R Z5076 u84 84),Z1332,Z1332⟩,⟨(R u39 Z2000 39),Z5652,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R Z2839 u103 103),Z6550,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4227,Z7662,(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1443 124),(R (R Z5218 u56 56) u120 120),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2244 44),(R (R Z5858 u56 56) u120 120),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6921,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,Z7141,(R u1 Z45 1)⟩,⟨Z988,Z4595,Z988,Z988⟩,⟨(R u16 Z1626 16),(R Z5383 u84 84),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6214,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z299 u72 72),Z3729,Z7364,(R Z299 u72 72)⟩,⟨Z1181,Z4974,Z1181,Z1181⟩,⟨(R u68 Z1851 68),Z5540,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2615 113),Z6430,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z512,Z4095,Z7560,Z512⟩,⟨Z1356,Z5110,Z1356,Z1356⟩,⟨(R u109 Z2110 109),(R (R Z5698 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2973 124),Z6594,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4278 u84 84),Z7702,(R Z721 u80 80)⟩,⟨(R u93 Z1484 93),Z5245,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z6056,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3211,Z6971,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3543,Z7216,(R u1 Z103 1)⟩,⟨(R u93 Z1076 93),Z4671,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5426,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z6264,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3797,Z7495,(R u8 Z357 8)⟩,⟨(R u8 Z1204 8),(R (R Z5008 u56 56) u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1937,Z5586,Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z6464,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z543,Z4142,Z7591,Z543⟩,⟨Z1392,Z5139,Z1392,Z1392⟩,⟨Z2170,(R (R Z5743 u56 56) u120 120),Z2170,Z2170⟩,⟨(R Z3023 u60 60),Z6658,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4347,Z7735,(R u16 (R u8 Z782 8) 16)⟩,⟨Z1500,(R (R Z5281 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2325 109),Z6092,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3274,Z6996,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u84 84),Z3595,Z7240,(R (R (R u68 Z190 68) u72 72) u84 84)⟩,⟨Z1122,Z4904,Z1122,Z1122⟩,⟨Z1755,(R (R Z5460 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z6358,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z459,Z3857,Z7514,Z459⟩,⟨(R u93 Z1281 93),(R (R Z5052 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1968,Z5610,Z1968,Z1968⟩,⟨(R Z2781 u120 120),Z6502,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z563,(R (R Z4175 u56 56) u120 120),Z7635,Z563⟩,⟨Z1414,(R (R Z5188 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u44 Z2197 44),Z5800,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3083 124),Z6704,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4470,Z7773,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1533 93),(R Z5320 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2359 109),Z6132,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3320,Z7059,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3452,Z7110,(R u65 Z26 65)⟩,⟨Z941,Z4546,Z941,Z941⟩,⟨(R u93 Z1590 93),(R Z5364 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2420 109),Z6186,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z267,Z3675,Z7331,Z267⟩,⟨Z1148,(R Z4943 u84 84),Z1148,Z1148⟩,⟨Z1821,(R (R Z5517 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u49 Z2587 49),Z6402,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z500,Z4051,Z7540,Z500⟩,⟨Z1341,(R Z5082 u84 84),Z1341,Z1341⟩,⟨(R u39 Z2032 39),(R (R Z5659 u56 56) u120 120),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2927 113),Z6560,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4238 u56 56) u120 120),Z7675,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1451,Z5225,Z1451,Z1451⟩,⟨(R u44 Z2251 44),Z5868,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3169,Z6947,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3498,Z7158,(R u68 (R u65 Z65 65) 68)⟩,⟨Z994,(R (R Z4606 u56 56) u120 120),Z994,Z994⟩,⟨Z1643,(R Z5398 u84 84),Z1643,Z1643⟩,⟨(R u49 Z2490 49),Z6228,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3735,Z7376,(R u39 (R u8 Z310 8) 39)⟩,⟨Z1190,Z4984,Z1190,Z1190⟩,⟨(R u68 Z1860 68),Z5552,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2628,Z6440,Z2628,Z2628⟩⟩,⟨⟨Z522,Z4104,Z7569,Z522⟩,⟨Z1360,Z5120,Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z5715,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2984 124),Z6608,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z750,(R Z4292 u84 84),Z7707,Z750⟩,⟨(R u93 Z1488 93),Z5253,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),Z6064,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3235,Z6976,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3570,Z7227,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1091,Z4687,Z1091,Z1091⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5434,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z6276,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3813,Z7501,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1212,(R (R Z5017 u56 56) u120 120),Z1212,Z1212⟩,⟨Z1946,Z5592,Z1946,Z1946⟩,⟨Z2731,Z6476,Z2731,Z2731⟩⟩,⟨⟨Z547,Z4148,Z7599,Z547⟩,⟨Z1400,Z5147,Z1400,Z1400⟩,⟨Z2182,(R (R Z5749 u56 56) u120 120),Z2182,Z2182⟩,⟨(R u124 Z3029 124),Z6672,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4367,Z7740,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1505 29),Z5297,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),Z6104,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3294,Z7010,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z194,Z3615,Z7251,Z194⟩,⟨Z1128,Z4916,Z1128,Z1128⟩,⟨Z1762,(R (R Z5469 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2550 113),Z6366,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z475,Z3873,Z7519,Z475⟩,⟨(R u93 Z1293 93),Z5059,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1973,Z5618,Z1973,Z1973⟩,⟨Z2785,Z6516,Z2785,Z2785⟩⟩,⟨⟨(R u44 Z569 44),Z4187,Z7644,(R u44 Z569 44)⟩,⟨Z1419,(R Z5195 u84 84),Z1419,Z1419⟩,⟨Z2209,(R (R Z5807 u56 56) u120 120),Z2209,Z2209⟩,⟨(R u124 Z3091 124),Z6884,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z883,Z4487,Z7784,Z883⟩,⟨Z1552,(R Z5329 u84 84),Z1552,Z1552⟩,⟨(R u109 Z2363 109),Z6140,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3326,Z7066,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3337,Z7086,(R u1 Z9 1)⟩,⟨Z907,Z4518,Z7805,Z907⟩,⟨(R u29 Z1557 29),(R Z5342 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),Z6154,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3635,Z7271,(R u65 Z226 65)⟩,⟨Z1135,Z4924,Z1135,Z1135⟩,⟨Z1799,(R (R Z5490 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2555 113),Z6372,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z483,Z3878,Z7526,Z483⟩,⟨Z1318,Z5066,Z1318,Z1318⟩,⟨(R u39 Z1983 39),(R (R Z5634 u56 56) u120 120),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2828,Z6533,Z2828,Z2828⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4210,Z7651,(R u44 (R u16 Z578 16) 44)⟩,⟨Z1430,(R (R (R Z5204 u56 56) u84 84) u120 120),Z1430,Z1430⟩,⟨(R Z2236 u108 108),(R (R Z5839 u56 56) u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6897,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,Z7122,(R u65 Z34 65)⟩,⟨Z962,Z4563,Z962,Z962⟩,⟨(R u93 Z1595 93),(R Z5372 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u44 Z2452 44),Z6196,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨Z292,Z3688,Z7349,Z292⟩,⟨Z1170,Z4957,Z1170,Z1170⟩,⟨Z1830,(R (R Z5528 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2602 113),Z6412,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z505,Z4067,Z7545,Z505⟩,⟨Z1348,Z5089,Z1348,Z1348⟩,⟨(R u8 Z2045 8),Z5673,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2942,Z6578,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z683 16),(R Z4254 u84 84),Z7691,(R u16 Z683 16)⟩,⟨(R u29 Z1470 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6034,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3183,Z6955,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3527,Z7204,(R u65 Z70 65)⟩,⟨Z1004,Z4649,Z1004,Z1004⟩,⟨(R Z1655 u80 80),(R (R (R Z5408 u56 56) u84 84) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2506 113),Z6244,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3763,Z7396,(R (R Z348 u72 72) u103 103)⟩,⟨Z1196,Z4997,Z1196,Z1196⟩,⟨(R u109 Z1906 109),Z5570,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2653 u56 56) u60 60),Z6450,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z534,Z4122,Z7579,Z534⟩,⟨Z1370,Z5127,Z1370,Z1370⟩,⟨(R u44 Z2147 44),Z5724,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2997,Z6618,Z2997,Z2997⟩⟩,⟨⟨(R Z773 u80 80),Z4315,Z7719,(R Z773 u80 80)⟩,⟨(R u93 Z1493 93),Z5263,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z6078,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3259,Z6983,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3581,Z7233,(R u65 Z128 65)⟩,⟨Z1108,(R (R Z4714 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1735,Z5447,Z1735,Z1735⟩,⟨(R u49 Z2523 49),Z6288,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3847,Z7507,(R u1 Z408 1)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5036,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1951,Z5599,Z1951,Z1951⟩,⟨(R Z2757 u56 56),Z6486,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z556,Z4162,Z7618,Z556⟩,⟨Z1407,Z5160,Z1407,Z1407⟩,⟨Z2187,Z5774,Z2187,Z2187⟩,⟨(R u124 Z3034 124),Z6682,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4427,Z7754,(R u16 Z793 16)⟩,⟨(R u29 Z1510 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2336 45),Z6118,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3303 124),Z7039,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,Z7091,(R u65 Z19 65)⟩,⟨Z928,Z4527,Z7844,Z928⟩,⟨(R u29 Z1567 29),(R (R (R Z5348 u56 56) u84 84) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),Z6168,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z244,Z3642,Z7308,Z244⟩,⟨Z1140,Z4930,Z1140,Z1140⟩,⟨(R Z1813 u103 103),Z5501,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2574,Z6384,Z2574,Z2574⟩⟩,⟨⟨Z489,Z3882,Z7530,Z489⟩,⟨Z1327,Z5072,Z1327,Z1327⟩,⟨(R u39 Z1996 39),Z5646,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6540,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z594,Z4215,Z7658,Z594⟩,⟨(R Z1439 u60 60),Z5211,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R Z2240 u108 108),(R (R Z5849 u56 56) u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6912,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,Z7133,(R u1 Z42 1)⟩,⟨(R Z984 u84 84),(R (R Z4576 u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u16 Z1623 16),(R (R (R Z5378 u56 56) u84 84) u120 120),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2469,Z6204,Z2469,Z2469⟩⟩,⟨⟨(R Z296 u72 72),Z3719,Z7356,(R Z296 u72 72)⟩,⟨Z1175,Z4968,Z1175,Z1175⟩,⟨Z1847,Z5535,Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z6420,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z509,Z4083,Z7555,Z509⟩,⟨Z1353,(R (R Z5098 u56 56) u120 120),Z1353,Z1353⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5689 u56 56) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z2969 u60 60),Z6586,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4272 u84 84),Z7697,(R Z718 u80 80)⟩,⟨(R u29 Z1477 29),Z5238,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6050,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3207,Z6960,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3533,Z7209,(R u1 Z100 1)⟩,⟨(R u29 Z1050 29),(R (R Z4659 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5418,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z6256,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3793,Z7491,(R Z352 u103 103)⟩,⟨Z1200,Z5005,Z1200,Z1200⟩,⟨Z1930,Z5580,Z1930,Z1930⟩,⟨(R (R Z2677 u84 84) u120 120),Z6458,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z539,(R Z4128 u84 84),Z7584,Z539⟩,⟨Z1382,Z5133,Z1382,Z1382⟩,⟨(R u44 Z2152 44),Z5737,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3018,Z6628,Z3018,Z3018⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4334,Z7726,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1497 93),Z5271,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z6085,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3264,Z6991,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3589,Z7237,(R u68 Z182 68)⟩,⟨Z1118,(R (R Z4719 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1750,Z5457,Z1750,Z1750⟩,⟨(R u49 Z2527 49),Z6352,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3854,Z7511,(R u65 Z447 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z5043 u56 56) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1965,(R (R Z5604 u56 56) u120 120),Z1965,Z1965⟩,⟨Z2777,Z6492,Z2777,Z2777⟩⟩,⟨⟨Z560,Z4168,Z7626,Z560⟩,⟨Z1411,Z5176,Z1411,Z1411⟩,⟨(R u44 Z2193 44),(R (R Z5785 u56 56) u120 120),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u124 Z3079 124),Z6694,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z4455 u56 56) u120 120),Z7762,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1530 93),(R Z5316 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2356 109),Z6126,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3317,Z7049,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,Z7098,(R u65 Z23 65)⟩,⟨(R Z933 u84 84),(R (R Z4538 u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1581 93),(R Z5357 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z6182,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3651,Z7318,(R u8 Z261 8)⟩,⟨Z1145,(R Z4939 u84 84),Z1145,Z1145⟩,⟨Z1818,Z5508,Z1818,Z1818⟩,⟨(R u49 Z2578 49),Z6396,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z497,Z3886,Z7536,Z497⟩,⟨Z1333,(R Z5077 u84 84),Z1333,Z1333⟩,⟨(R u39 Z2001 39),Z5654,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2893,Z6552,Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4231,Z7663,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1445,Z5221,Z1445,Z1445⟩,⟨(R u44 Z2246 44),(R (R Z5859 u56 56) u120 120),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6923,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3493,Z7143,(R u68 (R u65 Z62 65) 68)⟩,⟨Z990,Z4596,Z990,Z990⟩,⟨Z1628,(R Z5385 u84 84),Z1628,Z1628⟩,⟨(R (R Z2484 u80 80) u108 108),Z6216,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z300,Z3730,Z7369,Z300⟩,⟨Z1183,(R (R Z4975 u56 56) u120 120),Z1183,Z1183⟩,⟨(R u68 Z1854 68),Z5541,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2616 113),Z6432,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z513,Z4096,Z7562,Z513⟩,⟨Z1357,(R (R Z5111 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u109 Z2115 109),(R (R Z5703 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2975 124),Z6596,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z722,(R Z4280 u84 84),Z7703,Z722⟩,⟨(R u93 Z1485 93),Z5246,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2301 45),Z6058,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3216,Z6972,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3563,Z7217,(R u1 Z104 1)⟩,⟨(R u93 Z1077 93),(R (R Z4678 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5427 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z6270,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3799,Z7496,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1206,Z5010,Z1206,Z1206⟩,⟨Z1940,Z5587,Z1940,Z1940⟩,⟨(R u113 Z2714 113),Z6470,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z544,Z4143,Z7594,Z544⟩,⟨Z1394,Z5141,Z1394,Z1394⟩,⟨Z2171,Z5745,Z2171,Z2171⟩,⟨(R Z3024 u60 60),Z6660,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4354 u56 56) u120 120),Z7736,(R u16 Z783 16)⟩,⟨(R u29 Z1501 29),Z5284,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),Z6096,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3280,Z7003,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z3596,Z7242,(R (R u68 Z191 68) u84 84)⟩,⟨Z1124,Z4910,Z1124,Z1124⟩,⟨Z1756,Z5462,Z1756,Z1756⟩,⟨(R u49 Z2531 49),Z6360,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z469,Z3861,Z7516,Z469⟩,⟨(R u93 Z1286 93),(R (R Z5053 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1969,Z5611,Z1969,Z1969⟩,⟨(R Z2782 u120 120),Z6504,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z564,(R (R Z4176 u56 56) u120 120),Z7637,Z564⟩,⟨Z1415,(R (R Z5189 u56 56) u120 120),Z1415,Z1415⟩,⟨(R u44 Z2198 44),Z5801,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3085 124),Z6705,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4474,Z7774,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),(R Z5321 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2360 109),Z6134,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3323,Z7063,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3454,Z7112,(R u65 Z27 65)⟩,⟨Z957,Z4550,Z957,Z957⟩,⟨(R u93 Z1591 93),(R Z5366 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),Z6187,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z281,Z3677,Z7334,Z281⟩,⟨Z1154,(R Z4945 u84 84),Z1154,Z1154⟩,⟨(R u44 Z1823 44),Z5521,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2588 49),Z6404,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z501,Z4055,Z7541,Z501⟩,⟨Z1342,(R Z5083 u84 84),Z1342,Z1342⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5661,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u113 Z2928 113),Z6564,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4239 u56 56) u120 120),Z7680,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1452 124),Z5226,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u44 Z2253 44),(R (R Z5871 u56 56) u120 120),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3179,Z6948,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,Z7159,(R u65 Z66 65)⟩,⟨Z996,(R (R Z4607 u56 56) u120 120),Z996,Z996⟩,⟨Z1647,(R (R (R Z5399 u56 56) u84 84) u120 120),Z1647,Z1647⟩,⟨(R u49 Z2492 49),Z6232,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3738,Z7383,(R u39 Z320 39)⟩,⟨Z1191,Z4986,Z1191,Z1191⟩,⟨(R u68 Z1863 68),Z5554,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6444,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z524,(R (R Z4106 u56 56) u120 120),Z7570,Z524⟩,⟨Z1362,Z5121,Z1362,Z1362⟩,⟨Z2133,Z5718,Z2133,Z2133⟩,⟨(R u124 Z2985 124),Z6610,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z767,(R (R (R Z4297 u56 56) u84 84) u120 120),Z7708,Z767⟩,⟨(R u93 Z1489 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z6066,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3237,Z6977,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3572,Z7228,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1095,Z4691,Z1095,Z1095⟩,⟨Z1712,Z5436,Z1712,Z1712⟩,⟨(R u113 Z2518 113),Z6278,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3816,Z7502,(R u16 (R u8 Z368 8) 16)⟩,⟨(R u8 Z1213 8),Z5022,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1947,Z5593,Z1947,Z1947⟩,⟨Z2734,Z6478,Z2734,Z2734⟩⟩,⟨⟨Z548,Z4150,Z7602,Z548⟩,⟨Z1402,Z5151,Z1402,Z1402⟩,⟨(R Z2183 u108 108),Z5752,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3030 124),Z6674,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4378,Z7742,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1506 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),Z6106,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3296 124),Z7011,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3619,Z7255,(R u1 Z195 1)⟩,⟨Z1131,(R (R Z4917 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1763,Z5474,Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z6368,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z478,Z3874,Z7521,Z478⟩,⟨(R u93 Z1299 93),Z5060,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1974,Z5620,Z1974,Z1974⟩,⟨(R Z2786 u120 120),Z6520,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4192 u84 84),Z7646,(R u16 Z571 16)⟩,⟨Z1421,(R Z5196 u84 84),Z1421,Z1421⟩,⟨Z2215,Z5809,Z2215,Z2215⟩,⟨(R u124 Z3093 124),Z6885,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z894,(R (R Z4498 u56 56) u120 120),Z7785,Z894⟩,⟨Z1553,(R Z5335 u84 84),Z1553,Z1553⟩,⟨(R u109 Z2364 109),Z6146,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3327,Z7082,Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37983 ok37983)
