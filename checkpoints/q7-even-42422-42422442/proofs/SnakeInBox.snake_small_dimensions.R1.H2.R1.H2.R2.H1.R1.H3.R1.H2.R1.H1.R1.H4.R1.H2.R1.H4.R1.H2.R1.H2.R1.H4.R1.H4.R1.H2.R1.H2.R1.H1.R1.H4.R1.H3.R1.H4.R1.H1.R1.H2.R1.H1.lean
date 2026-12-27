import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s28861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 57349) (lf 57349)) (node (lf 4093878285) (lf 864791193677381648) (lf 4093878285) (lf 4093878285)) (node (lf 117111478853765) (lf 109964049170486) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 7674584203072756809742) (lf 16040927463) (lf 16040927463))) (node (node (lf 13356032135) (lf 3162487) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 9297942723055982067736) (lf 1417261) (lf 1417261)) (node (lf 6376005703) (lf 1130533257969762312) (lf 6376005703) (lf 6376005703)) (node (lf 17248919761) (lf 9076870070726705397868) (lf 17248919761) (lf 17248919761))) (node (node (lf 11745222795) (lf 1135014318682636312) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573461) (lf 7527082315773431414812) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038389123694614) (lf 1130534359494672422) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 140753999134952)) (node (node (lf 117108525670533) (lf 139650862661699) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548459) (lf 117661971955796) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 1153059509691744372) (lf 1827031) (lf 1827031)) (lf 3285391))) (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (node (lf 1946361873) (lf 1135017066924834832) (lf 1946361873) (lf 1946361873)) (node (lf 1035945575395639430) (lf 112163609378892) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 24160051300) (lf 9076861016248450646038) (lf 24160051300) (lf 24160051300))) (node (node (lf 900799099506311300) (lf 3383707) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062952877763625100) (lf 954868684320047128) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436448785) (lf 1130533258238197772) (lf 5436448785) (lf 5436448785)) (lf 68727329415221)) (node (node (lf 44533509398541) (lf 1008892084880957468) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339772698647) (lf 1135017067730141212) (lf 31339772698647) (lf 31339772698647)) (node (lf 189122443132952) (lf 1130517868027969592) (lf 189122443132952) (lf 189122443132952)) (lf 114852675792889672658288700)) (node (node (lf 10268893331) (lf 1144030862041055299) (lf 10268893331) (lf 10268893331)) (node (lf 12953559221) (lf 900819992575393836) (lf 12953559221) (lf 12953559221)) (node (lf 942181) (lf 8559928838321111941132) (lf 942181) (lf 942181)) (lf 3162383))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 900805697581842456) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1044949476249731208) (lf 1135024766727454806) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792233005) (lf 7674737337554715590692) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217707533) (lf 105562780491792) (lf 42334217707533) (lf 42334217707533)) (node (lf 131404458745999) (lf 9298113859841822457880) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 1153059502846640142) (lf 14295916691) (lf 14295916691)) (lf 139104664330421)) (node (node (lf 1543675923) (lf 15033983072) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 123156845821996) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321749) (lf 1153059506470518852) (lf 6510321749) (lf 6510321749)) (lf 9445881521099733975230)) (node (node (lf 1253401) (lf 864776900026007568) (lf 1253401) (lf 1253401)) (node (lf 12953575599) (lf 9371909854331165917228) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 7305658327697637818380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195173))) (node (node (node (lf 4764803079) (lf 3309923) (lf 4764803079) (lf 4764803079)) (node (lf 100617059360903) (lf 138548666662936) (lf 100617059360903) (lf 100617059360903)) (node (lf 100344827939109294114947084) (lf 9371909871923351961676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735147) (lf 9076861025044543668262) (lf 8523735147) (lf 8523735147))) (node (node (lf 112710479093893) (lf 783709902542848024) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308936883) (lf 6715389547731715719196) (lf 16308936883) (lf 16308936883)) (node (lf 134705007206597) (lf 1130511268676403222) (lf 134705007206597) (lf 134705007206597)) (lf 16577781943)) (node (node (lf 46732801122309) (lf 1144013269854871604) (lf 46732801122309) (lf 46732801122309)) (node (lf 12416639157) (lf 123157516910646) (lf 12416639157) (lf 12416639157)) (node (lf 14832803997) (lf 1130534363923857512) (lf 14832803997) (lf 14832803997)) (lf 2105597)) (node (node (lf 3825410057) (lf 900814493138124816) (lf 3825410057) (lf 3825410057)) (node (lf 581699) (lf 9298122879135705120814) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 9445615748240659480588) (lf 16443613413) (lf 16443613413)) (lf 3522863)))) (node (node (node (node (lf 548869) (lf 3350935) (lf 548869) (lf 548869)) (node (lf 103364630315148) (lf 9371765723749927010320) (lf 103364630315148) (lf 103364630315148)) (node (lf 8412634141899923931268) (lf 1008911881861857334) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 9445471634152094990350) (lf 16577847527) (lf 16577847527))) (node (node (lf 1188959098322862084) (lf 3342711) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 59926672416781) (lf 900818891721572376) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449698375) (lf 1153059502443986952) (lf 7449698375) (lf 7449698375)) (lf 140753462198480)) (node (node (lf 9346855575561) (lf 878296495806578716) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 7527091322972686172188) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553951430) (lf 138001057775664) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140753864818872)) (node (node (lf 7822230220957885309074) (lf 117661166649411) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2056383) (lf 123159664394326) (lf 2056383) (lf 2056383)) (node (lf 6510338129) (lf 630578717843881992) (lf 6510338129) (lf 6510338129)) (lf 3514795))) (node (node (node (lf 1597587) (lf 3457357) (lf 1597587) (lf 1597587)) (node (lf 158336117047312) (lf 9371864802941729341456) (lf 158336117047312) (lf 158336117047312)) (node (lf 128107132035271) (lf 138551888445564) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908965) (lf 882795691481890852) (lf 1908965) (lf 1908965))) (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 34637904994343) (lf 1144019868669952024) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724066449) (lf 1152998479011733516) (lf 114912724066449) (lf 114912724066449)) (lf 13724904574675183108148)) (node (node (lf 5436219409) (lf 1144021518205829148) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407855638) (lf 9298077833243826683932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 1130537659237564472) (lf 1827037) (lf 1827037)) (lf 9445872513900345131228)) (node (node (lf 12282175639) (lf 83572547584016) (lf 12282175639) (lf 12282175639)) (node (lf 12685058221) (lf 918839888643194924) (lf 12685058221) (lf 12685058221)) (node (lf 843843) (lf 8559955859918876213260) (lf 843843) (lf 843843)) (lf 3162391))) (node (node (node (lf 13221568645) (lf 3293529) (lf 13221568645) (lf 13221568645)) (node (lf 810742502000967812) (lf 9297861658262689251352) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 614411) (lf 1144052856703139964) (lf 614411) (lf 614411)) (node (lf 15906726093) (lf 9002902910864219226148) (lf 15906726093) (lf 15906726093))) (node (node (lf 86321394720907) (lf 954842291477438480) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 95667980976156) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 1130504671472320532) (lf 1744981) (lf 1744981)) (lf 65428660084791)) (node (node (lf 12013707411) (lf 105564659540012) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 112161863598126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 1130534361642156102) (lf 6241820749) (lf 6241820749)) (lf 70927023841377)) (node (node (lf 1677910025) (lf 9297861653864642740240) (lf 1677910025) (lf 1677910025)) (node (lf 1564855) (lf 900819992709611566) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 828739301008605196) (lf 7047258181) (lf 7047258181)) (lf 3326245))) (node (node (node (lf 2617434119) (lf 3260777) (lf 2617434119) (lf 2617434119)) (node (lf 1035927981531652258) (lf 6715389545532692463640) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 130305886871693) (lf 137997836312584) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114718439) (lf 1108015258624950320) (lf 17114718439) (lf 17114718439))) (node (node (lf 7526974222789667537028) (lf 105563317362712) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1482805) (lf 7895981168451274506268) (lf 1482805) (lf 1482805)) (node (lf 990909030104334484) (lf 1130534358420930582) (lf 990909030104334484) (lf 990909030104334484)) (lf 140204310192311)) (node (node (lf 86321931657363) (lf 954863182198366262) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288703129) (lf 14362869846) (lf 106115288703129) (lf 106115288703129)) (node (lf 9298167940976408625308) (lf 1130534364192292972) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 17249050817)) (node (node (lf 84122774184073) (lf 6641611572038928285712) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630403) (lf 109964049154100) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 8707908114877520871436) (lf 16443547813) (lf 16443547813)) (lf 3375413)))) (node (node (node (node (lf 155659) (lf 3227973) (lf 155659) (lf 155659)) (node (lf 990895282651824268) (lf 963875883037933584) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 5839052807) (lf 954873084379824182) (lf 5839052807) (lf 5839052807)) (node (lf 16577781927) (lf 7674584206371291693076) (lf 16577781927) (lf 16577781927))) (node (node (lf 110510650499207) (lf 3375485) (lf 110510650499207) (lf 110510650499207)) (node (lf 95119232770189) (lf 9297969744653746339864) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449665551) (lf 137998104920076) (lf 7449665551) (lf 7449665551)) (lf 111830139851395719213236274)) (node (node (lf 44531361898505) (lf 107215269888028) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322458773) (lf 109964048957468) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553853078) (lf 138004279394352) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1007731)) (node (node (lf 1237015) (lf 138551888470140) (lf 1237015) (lf 1237015)) (node (lf 1126004373065187498) (lf 139654889193596) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8657838161) (lf 7674584199774221926408) (lf 8657838161) (lf 8657838161)) (lf 3227913))) (node (node (node (lf 1409359877) (lf 3408207) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 8265105194513416765456) (lf 1351843) (lf 1351843)) (node (lf 114912455598217) (lf 1008918479602712652) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 1107975676205858852) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 684626310546522128) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060943) (lf 1008916277895102488) (lf 61026184060943) (lf 61026184060943)) (node (lf 123709085524113) (lf 137998239137806) (lf 123709085524113) (lf 123709085524113)) (lf 139104664576213)) (node (node (lf 114908697043081) (lf 1638563) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107957927) (lf 9371900838335818137628) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827027) (lf 1130512371275055172) (lf 1827027) (lf 1827027)) (lf 9335178535360133824700)) (node (node (lf 118209782161559) (lf 6715299469142098378768) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091053) (lf 1135012670757371948) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 9445408582657800060940) (lf 1990885) (lf 1990885)) (lf 3375389))) (node (node (node (lf 11074183301) (lf 3440987) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 98966247473176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 1008923977697722454) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 8781587017975575740452) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479093899) (lf 1143993478645571600) (lf 112710479093899) (lf 112710479093899)) (node (lf 1369121227842879504) (lf 13423050780) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6241820741) (lf 1130531059751780372) (lf 6241820741) (lf 6241820741)) (lf 13798700558169410289718)) (node (node (lf 945853788350218387) (lf 1008913530458210348) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653868811560468630) (lf 12886376500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241755165) (lf 1153059506604736582) (lf 6241755165) (lf 6241755165)) (lf 17249067261)) (node (node (lf 1677910025) (lf 13422952464) (lf 1677910025) (lf 1677910025)) (node (lf 2089151) (lf 918839888777412654) (lf 2089151) (lf 2089151)) (node (lf 7315693605) (lf 1062926485121531916) (lf 7315693605) (lf 7315693605)) (lf 3260711))) (node (node (node (lf 10134560903) (lf 3195245) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 7895981166252251250712) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1130485978969063432) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960233) (lf 9076861041537218084932) (lf 16040960233) (lf 16040960233))) (node (node (lf 7527046286980976582788) (lf 918817891968114712) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 64325255864341) (lf 864786796436111388) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653250196) (lf 1153059504323035172) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16577896633)) (node (node (lf 117108525670547) (lf 112163273834572) (lf 117108525670547) (lf 117108525670547)) (node (lf 499763) (lf 13691846732) (lf 499763) (lf 499763)) (node (lf 8523620447) (lf 1130538762238869612) (lf 8523620447) (lf 8523620447)) (lf 17248821441)) (node (node (lf 828746454143238280) (lf 7822203192758487072784) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 55531042086981) (lf 1008911881727639604) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986815079) (lf 9445795892225754628108) (lf 7986815079) (lf 7986815079)) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 14899396750) (lf 918844284810657808) (lf 14899396750) (lf 14899396750)) (node (lf 1035945575462789314) (lf 7896125297933001785398) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 197919140266084) (lf 738672805482364950) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 110511187370117) (lf 3473789) (lf 110511187370117) (lf 110511187370117)) (node (lf 1062952877763674276) (lf 7527091320773662916632) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879407022094) (lf 936825696562053132) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 16577880275)) (node (node (lf 1140957193) (lf 918841536836894748) (lf 1140957193) (lf 1140957193)) (node (lf 9002839869819446395028) (lf 1008911880117026844) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510272537) (lf 138005219033136) (lf 6510272537) (lf 6510272537)) (lf 2056435)) (node (node (lf 10256777027746147745798) (lf 1135019269370642508) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8389107765) (lf 864790096044785708) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942032) (lf 6051171644292049518604) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490059))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 6346382606463792283672) (lf 1351717) (lf 1351717)) (node (lf 936859236700815496) (lf 1008922877649223764) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9224444023324234301610) (lf 8781478931584518651940) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 909820592747806859) (lf 878287698908119056) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 131403384971431) (lf 7896125281440327368728) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 1130531059349127182) (lf 5839167571) (lf 5839167571)) (lf 16443547861)) (node (node (lf 114358941237388) (lf 14362001443) (lf 114358941237388) (lf 114358941237388)) (node (lf 135802102669479) (lf 9372080982320913285148) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056403) (lf 1130534361507938372) (lf 2056403) (lf 2056403)) (lf 115457138711704186097745982)) (node (node (lf 12282159239) (lf 9297843639466133225488) (lf 12282159239) (lf 12282159239)) (node (lf 4228309039) (lf 9298077842039919706156) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 7674584201973245181964) (lf 1892515) (lf 1892515)) (lf 3522845))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 10847144912193109418018) (lf 112160387203096) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 59929625468997) (lf 7896161338824648720460) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127590605) (lf 8781695104366632828964) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95118293082253) (lf 10939990040) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691405331) (lf 123155772080156) (lf 3691405331) (lf 3691405331)) (node (lf 64327135043605) (lf 1130538756333289492) (lf 64327135043605) (lf 64327135043605)) (lf 17114783975)) (node (node (lf 29139004497941) (lf 105565196410932) (lf 29139004497941) (lf 29139004497941)) (node (lf 171527639580696) (lf 123157382692916) (lf 171527639580696) (lf 171527639580696)) (node (lf 16980386013) (lf 1130537660848177232) (lf 16980386013) (lf 16980386013)) (lf 17249067201)) (node (node (lf 204821) (lf 123154966773776) (lf 204821) (lf 204821)) (node (lf 140750441922748) (lf 1135012670891589678) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906709733) (lf 8560117989505461846028) (lf 15906709733) (lf 15906709733)) (lf 3506477))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 15772000427) (lf 864786796167675928) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132620) (lf 1130511267736879112) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040927441) (lf 9445777915210640457808) (lf 16040927441) (lf 16040927441))) (node (node (lf 9731956875) (lf 963853888912908312) (lf 9731956875) (lf 9731956875)) (node (lf 101716973740197) (lf 7895990175650529263644) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839052823) (lf 1130512369261789222) (lf 5839052823) (lf 5839052823)) (lf 17248985321)) (node (node (lf 99516071190661) (lf 117660831973462) (lf 99516071190661) (lf 99516071190661)) (node (lf 417819) (lf 16913072252) (lf 417819) (lf 417819)) (node (lf 15101321431) (lf 1153059509289091182) (lf 15101321431) (lf 15101321431)) (lf 3195139)) (node (node (lf 101165338624136) (lf 900818891184701456) (lf 101165338624136) (lf 101165338624136)) (node (lf 11953940561512599404548) (lf 9298077846437966217268) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927719) (lf 738668407435853838) (lf 7449927719) (lf 7449927719)) (lf 3277113))))) (node (node (node (node (node (lf 90117) (lf 3473723) (lf 90117) (lf 90117)) (node (lf 6241361933) (lf 900819990696345616) (lf 6241361933) (lf 6241361933)) (node (lf 125908377247941) (lf 918839889314283574) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 8560027918612425900046) (lf 16577798375) (lf 16577798375))) (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 33538393350181) (lf 9371729699350954491928) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449747527) (lf 1130534357481406472) (lf 7449747527) (lf 7449747527)) (node (lf 17248886993) (lf 9076897092324469669996) (lf 17248886993) (lf 17248886993))) (node (node (lf 11745222791) (lf 1143997876692082712) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447589) (lf 7896017197248293535772) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 1130537658029604902) (lf 118211661586583) (lf 118211661586583)) (lf 140753999134904)) (node (node (lf 117110136348821) (lf 139651064529022) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056381) (lf 123159530176596) (lf 2056381) (lf 2056381)) (node (lf 2089183) (lf 1153059509825962102) (lf 2089183) (lf 2089183)) (lf 3318163))) (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 6509797401) (lf 7822338300747308433424) (lf 6509797401) (lf 6509797401)) (node (lf 114912455614661) (lf 116561655890004) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908967) (lf 7305658340891777351716) (lf 1908967) (lf 1908967))) (node (node (lf 900803497552822404) (lf 3408255) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1433647) (lf 963875883574804504) (lf 1433647) (lf 1433647)) (node (lf 6510223377) (lf 1130534357749841932) (lf 6510223377) (lf 6510223377)) (lf 68727329169461)) (node (node (lf 3288473609) (lf 1134992876326379548) (lf 3288473609) (lf 3288473609)) (node (lf 65424767508519) (lf 1144024266984898588) (lf 65424767508519) (lf 65424767508519)) (node (lf 189122443116568) (lf 1130531062167699512) (lf 189122443116568) (lf 189122443116568)) (lf 114852675792889672121417788)) (node (node (lf 100615582834835) (lf 1135024762163740739) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953559213) (lf 7896026213243641315372) (lf 12953559213) (lf 12953559213)) (node (lf 827459) (lf 8707502790911056789516) (lf 827459) (lf 827459)) (lf 3244303))) (node (node (node (lf 9463472261) (lf 3178841) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 7526974227183351070744) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 1144031965982212182) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590604) (lf 8560181053094384680996) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 42334217805837) (lf 107215269789712) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780147877691534) (lf 8265105198911463276568) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 1130485979774369812) (lf 16309215443) (lf 16309215443)) (lf 9298262528114529304756)) (node (node (lf 3422740499) (lf 16913031292) (lf 3422740499) (lf 3422740499)) (node (lf 135802505322647) (lf 100067235512366) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321741) (lf 1130517868967493702) (lf 6510321741) (lf 6510321741)) (lf 9445881521099197104318)) (node (node (lf 13745439023113) (lf 7526974222785304559632) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581247) (lf 9372080991117006307372) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 8560036924712169029644) (lf 1876069) (lf 1876069)) (lf 3227941))) (node (node (node (lf 1543626759) (lf 3178857) (lf 1543626759) (lf 1543626759)) (node (lf 127005875364007) (lf 139648178307096) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 9298122900026426048596) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735087) (lf 1153030364848504880) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552835717) (lf 878300893584719896) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 864785696924467228) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 1130512368188047382) (lf 121510330671253) (lf 121510330671253)) (lf 16577650871)) (node (node (lf 83417800140907063963435012) (lf 105565331415094) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115288719513) (lf 1638592) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353229) (lf 1130537662458789992) (lf 16980353229) (lf 16980353229)) (lf 17249050849)) (node (node (lf 204809) (lf 7822194185559232315408) (lf 204809) (lf 204809)) (node (lf 614467) (lf 9371909855430677545006) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 8560181039900245147660) (lf 15906676933) (lf 15906676933)) (lf 3178801)))) (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 120956816359564) (lf 109964048859152) (lf 120956816359564) (lf 120956816359564)) (node (lf 8412670170696942895236) (lf 1135012671428460598) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 9076861011850404134926) (lf 16040911047) (lf 16040911047))) (node (node (lf 1188963496369373188) (lf 3449251) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 59926403915789) (lf 7527082313574408159256) (lf 59926403915789) (lf 59926403915789)) (node (lf 5033746447) (lf 1130484879725854732) (lf 5033746447) (lf 5033746447)) (lf 140753462165712)) (node (node (lf 26939175854093) (lf 783712101566103580) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025301) (lf 7896026204447548293148) (lf 134702591025301) (lf 134702591025301)) (node (lf 999917328870719638) (lf 138001863180336) (lf 999917328870719638) (lf 999917328870719638)) (lf 2056315)) (node (node (lf 7822230218758660702340) (lf 117661167542358) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466539) (lf 139652339056726) (lf 1466539) (lf 1466539)) (node (lf 8657838161) (lf 7305541231908302716936) (lf 8657838161) (lf 8657838161)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1297089471120080912) (lf 7896161305839299887120) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 114912455614601) (lf 139651400073342) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908937) (lf 891802890870849572) (lf 1908937) (lf 1908937))) (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 918844285347528728) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206733) (lf 1153059502712422412) (lf 15101206733) (lf 15101206733)) (lf 16980549875)) (node (node (lf 79724190736521) (lf 12080021539) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104703966975552176150) (lf 9371864809538799108124) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810643) (lf 1130538758749208632) (lf 1810643) (lf 1810643)) (lf 9445872513900345131196)) (node (node (lf 14429659287) (lf 6346364587667236257808) (lf 14429659287) (lf 14429659287)) (node (lf 12685058205) (lf 954868685662224428) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 8781316788803793485836) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277079))) (node (node (node (lf 10000375941) (lf 3342681) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682631049378) (lf 9371648634557661675544) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15772262603) (lf 1144026468960944204) (lf 15772262603) (lf 15772262603)) (node (lf 15906726061) (lf 9076689887159191650340) (lf 15906726061) (lf 15906726061))) (node (node (lf 95117487743115) (lf 963849490866397200) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664227982) (lf 98966515908636) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933445) (lf 1130511268542185492) (lf 5704933445) (lf 5704933445)) (lf 69826975162423)) (node (node (lf 14161191059) (lf 109964250415148) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 117659421818926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369941) (lf 1130537660177088582) (lf 8389369941) (lf 8389369941)) (lf 211114890608736)) (node (node (lf 3825410071) (lf 9371648630159615164432) (lf 3825410071) (lf 3825410071)) (node (lf 17114325175) (lf 9297978763947629002798) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 882782497342357516) (lf 7047258149) (lf 7047258149)) (lf 3162407))) (node (node (node (lf 4764917767) (lf 3309929) (lf 4764917767) (lf 4764917767)) (node (lf 1035923583015338118) (lf 864785696656031768) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323589) (lf 1130480481410842632) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911023) (lf 9076861034940148318264) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046280383705464964) (lf 107215269855256) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 29140480991253) (lf 9297933718055750565916) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364884) (lf 1130537656955863062) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9372058511608756486326)) (node (node (lf 99516071190675) (lf 13423345731) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526453) (lf 15033958496) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1130537662727225452) (lf 1826911) (lf 1826911)) (lf 141304224555201)) (node (node (lf 101715094462613) (lf 6715398548333900709904) (lf 101715094462613) (lf 101715094462613)) (node (lf 1663171) (lf 918839889180065844) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 9003056020057410568204) (lf 15369543845) (lf 15369543845)) (lf 3391797)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819030159) (lf 1008911879311720464) (lf 12819030159) (lf 12819030159)) (node (lf 12027736550504384708614) (lf 963880283634581558) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 9445615752638705991700) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187370119) (lf 3391869) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915460010125) (lf 9371756720948718764056) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920488879407054918) (lf 1130504670935449612) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 16577896691)) (node (node (lf 3288473615) (lf 109961632309276) (lf 3288473615) (lf 3288473615)) (node (lf 6936804533563976614036) (lf 918839887569453084) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798001593970114710) (lf 138004547862576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007723)) (node (node (lf 47832447000599) (lf 139651399532611) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548349) (lf 864786797509853228) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942032) (lf 1062924286098276360) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260681))) (node (node (node (lf 2483101701) (lf 3440975) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 9298122862643030704144) (lf 1368227) (lf 1368227)) (node (lf 128106595131529) (lf 1135019269169315916) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 1153011673150652452) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624254603) (lf 684626312694005776) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 1135017067461705752) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399313) (lf 1130511268139532302) (lf 14027399313) (lf 14027399313)) (lf 16980549861)) (node (node (lf 79724123619464) (lf 1638595) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957911) (lf 8265105201110486532124) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827019) (lf 1130517868833275972) (lf 1827019) (lf 1827019)) (lf 2089087)) (node (node (lf 12282159251) (lf 864774701002719248) (lf 12282159251) (lf 12282159251)) (node (lf 16980091037) (lf 1144019870012129324) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 6125057699778824273932) (lf 1876163) (lf 1876163)) (lf 3391773))) (node (node (node (lf 13221666949) (lf 3473755) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 100065759117336) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 1144031966519083094) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980484301) (lf 9002947946860493013028) (lf 16980484301) (lf 16980484301))) (node (node (lf 86321394720901) (lf 1144021517400522768) (lf 86321394720901) (lf 86321394720901)) (node (lf 167129056133136) (lf 112160655638556) (lf 167129056133136) (lf 167129056133136)) (node (lf 7852433477) (lf 1130533258775068692) (lf 7852433477) (lf 7852433477)) (lf 17114783987)) (node (node (lf 1220629) (lf 1144008871808360492) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 13423247412) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 1130531063778312272) (lf 8389369885) (lf 8389369885)) (lf 141304359002305)) (node (node (lf 3825410071) (lf 112159850332176) (lf 3825410071) (lf 3825410071)) (node (lf 106115624304824) (lf 954868685796442158) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564549) (lf 1107962482066325516) (lf 7852564549) (lf 7852564549)) (lf 3309863))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 3154485291) (lf 9297933715856727310360) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 1130494775062216712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248936173) (lf 9445831951809099235396) (lf 17248936173) (lf 17248936173))) (node (node (lf 1171471) (lf 918841536568459288) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 900815593455075356) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 137999849750566) (lf 1761367) (lf 1761367)) (lf 17249001705)) (node (node (lf 86321931657349) (lf 116561118134339) (lf 86321931657349) (lf 86321931657349)) (node (lf 499739) (lf 14228717652) (lf 499739) (lf 499739)) (node (lf 778327) (lf 1153059509154873452) (lf 778327) (lf 778327)) (lf 17248821441)) (node (node (lf 84122707067016) (lf 9297942718657935556624) (lf 84122707067016) (lf 84122707067016)) (node (lf 46734412128261) (lf 1135012671294242868) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274567) (lf 6051198666989325418510) (lf 7047274567) (lf 7047274567)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 14899724438) (lf 954873081829687312) (lf 14899724438) (lf 14899724438)) (node (lf 963880284776317062) (lf 9298077847537477845046) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 197919140266084) (lf 7305649325995941199894) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 110511187435657) (lf 3506557) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062944631225090188) (lf 9297978751853001097240) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322920488879004368910) (lf 1130517865075179532) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 16577880243)) (node (node (lf 26939175837705) (lf 954848888547205148) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002857884217955877012) (lf 1135012669683630108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510256153) (lf 140754333728816) (lf 6510256153) (lf 6510256153)) (lf 2056427)) (node (node (lf 84023517546404981246148614) (lf 1144026463994478659) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094009373) (lf 900818893063749676) (lf 4094009373) (lf 4094009373)) (node (lf 140752589668560) (lf 6124958620587021942796) (lf 140752589668560) (lf 140752589668560)) (lf 3195149))) (node (node (node (lf 4630618117) (lf 3293523) (lf 4630618117) (lf 4630618117)) (node (lf 10773132750418740527108) (lf 6420169582758764707864) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8560226109437932765320) (lf 1135023667215827028) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 7305793448880598712356) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 13087408144) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 9298077831044803428376) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438002440724053245970) (lf 1130533258372415502) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16443547829)) (node (node (lf 114358941237384) (lf 14362894422) (lf 114358941237384) (lf 114358941237384)) (node (lf 135802102669463) (lf 12886310956) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 1130537660042870852) (lf 2056395) (lf 2056395)) (lf 115457101795695841518534718)) (node (node (lf 14429642887) (lf 9371630615761105649680) (lf 14429642887) (lf 14429642887)) (node (lf 8523341879) (lf 7896161321232462676012) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 8560027917512914272268) (lf 1990891) (lf 1990891)) (lf 3211553))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 116558433779736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551661581) (lf 8265096220299510841420) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 9076861023945032040484) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479126669) (lf 13087473688) (lf 112710479126669) (lf 112710479126669)) (node (lf 7717969971) (lf 138548935098396) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726246480931749908) (lf 1153002877058244628) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17114783959)) (node (node (lf 46731190542357) (lf 107215270084660) (lf 46731190542357) (lf 46731190542357)) (node (lf 171527639564312) (lf 13423263798) (lf 171527639564312) (lf 171527639564312)) (node (lf 15101304989) (lf 1130538760359821392) (lf 15101304989) (lf 15101304989)) (lf 17249067233)) (node (node (lf 31337759285257) (lf 138548129792016) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441922744) (lf 1144019870146347054) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443580645) (lf 7305793435686459179020) (lf 16443580645) (lf 16443580645)) (lf 3522861))) (node (node (node (lf 13355835527) (lf 3473779) (lf 13355835527) (lf 13355835527)) (node (lf 11745452171) (lf 7527055291976643887128) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 1130512367248523272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248936145) (lf 9076861048134287851600) (lf 17248936145) (lf 17248936145))) (node (node (lf 96216999387275) (lf 1008895936929988632) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973740181) (lf 9297942725255005323292) (lf 101716973740181) (lf 101716973740181)) (node (lf 7986667543) (lf 1130517866820010022) (lf 7986667543) (lf 7986667543)) (lf 17248985273)) (node (node (lf 117108257235077) (lf 123158390112352) (lf 117108257235077) (lf 117108257235077)) (node (lf 94905178124558540946620442) (lf 17047289982) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114603743) (lf 1130538762775740532) (lf 17114603743) (lf 17114603743)) (lf 3219847)) (node (node (lf 237595) (lf 7527082309176361648144) (lf 237595) (lf 237595)) (node (lf 11953940565910645915652) (lf 7896161325630509187124) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798663) (lf 6789140487533087719438) (lf 7986798663) (lf 7986798663)) (lf 3309881))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 155653) (lf 155653)) (node (lf 85837127663780156267462668) (lf 7527091316375616405520) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 117111747289221) (lf 954868686333313078) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257863) (lf 8781388847497343172622) (lf 15638257863) (lf 15638257863))) (node (node (lf 9739988966106397196292) (lf 3277175) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 6715425574329711493144) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436399631) (lf 1130537656016338952) (lf 5436399631) (lf 5436399631)) (node (lf 140753462198504) (lf 9445831973799331790956) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 783705509597364358) (lf 1144021517937393688) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447573) (lf 864791194482688028) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976533143) (lf 1130538757541249062) (lf 122609976533143) (lf 122609976533143)) (lf 135256306679992)) (node (node (lf 6641530511650192507012) (lf 112163609403468) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564851) (lf 138552693194836) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 5239505895649074839560) (lf 1843297) (lf 1843297)) (lf 3350935))) (node (node (node (lf 1204363) (lf 3375437) (lf 1204363) (lf 1204363)) (node (lf 6509797393) (lf 7896125277042280857616) (lf 6509797393) (lf 6509797393)) (node (lf 128106595147973) (lf 117661167517782) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 7674593222366639472676) (lf 15638257865) (lf 15638257865))) (node (node (lf 900803498022609030) (lf 3441023) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941189349415) (lf 1008911879848591384) (lf 26941189349415) (lf 26941189349415)) (node (lf 1513262256791060496) (lf 1130537656284774412) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 13724936101522781798484)) (node (node (lf 5435957257) (lf 1135014318951071772) (lf 5435957257) (lf 5435957257)) (node (lf 65424767508503) (lf 7822338307344378200092) (lf 65424767508503) (lf 65424767508503)) (node (lf 680011) (lf 1130533261190987832) (lf 680011) (lf 680011)) (lf 114852565098911132447113276)) (node (node (lf 118207768879251) (lf 1144031961552699459) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559197) (lf 9297978762848117375020) (lf 12953559197) (lf 12953559197)) (node (lf 827427) (lf 666609713886167052) (lf 827427) (lf 827427)) (lf 3195157))) (node (node (node (lf 10000343173) (lf 3211609) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 7822122132363240767512) (lf 125906229502117) (lf 125906229502117)) (node (lf 630859) (lf 1135030264285593696) (lf 630859) (lf 630859)) (node (lf 13429720636300764741676) (lf 8707755005684329529380) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 80999653353768227677749252) (lf 109960827002896) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071961176664260774) (lf 9298122867041077215256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 1130494775867523092) (lf 14430134419) (lf 14430134419)) (lf 2023543)) (node (node (lf 5570224147) (lf 17047249022) (lf 5570224147) (lf 5570224147)) (node (lf 135801968320663) (lf 12886327342) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 1130531063107223622) (lf 8389402717) (lf 8389402717)) (lf 9408965512754617893054)) (node (node (lf 31337759301653) (lf 7822122127965194256400) (lf 31337759301653) (lf 31337759301653)) (node (lf 17114341567) (lf 864790096179003438) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 8707610877302113878028) (lf 7315726437) (lf 7315726437)) (lf 3260709))) (node (node (node (lf 2617368583) (lf 3211625) (lf 2617368583) (lf 2617368583)) (node (lf 127005338427527) (lf 6420241640352802766872) (lf 127005338427527) (lf 127005338427527)) (node (lf 130305886871749) (lf 9371909876321398472788) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718443) (lf 1153035862406725680) (lf 17114718443) (lf 17114718443))) (node (node (lf 112711552966797) (lf 819738699561877528) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308953267) (lf 900814493943431196) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 1130517865746268182) (lf 134704470204565) (lf 134704470204565)) (lf 140204310421687)) (node (node (lf 83418980732527781374738436) (lf 105565330628662) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526455) (lf 13691781196) (lf 12953526455) (lf 12953526455)) (node (lf 14832738461) (lf 1130538761970434152) (lf 14832738461) (lf 14832738461)) (lf 17249050817)) (node (node (lf 466969) (lf 7895981161854204739600) (lf 466969) (lf 466969)) (node (lf 680003) (lf 9372080992216517935150) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 8707754992490189996044) (lf 15906676901) (lf 15906676901)) (lf 3244337)))) (node (node (node (node (lf 155655) (lf 3178821) (lf 155655) (lf 155655)) (node (lf 120958896808084) (lf 918839886764146704) (lf 120958896808084) (lf 120958896808084)) (node (lf 8412670172895966150788) (lf 1144019870683217974) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 738671705970737172) (lf 16040911015) (lf 16040911015))) (node (node (lf 1188963496839159814) (lf 3187075) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 90673421238059478307651596) (lf 7822230218754297856024) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449862215) (lf 1130485979237498892) (lf 7449862215) (lf 7449862215)) (lf 140753327947984)) (node (node (lf 1140973577) (lf 105563585536028) (lf 1140973577) (lf 1140973577)) (node (lf 103915996881045) (lf 9297978754052024352796) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553951382) (lf 138001997414448) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1024123)) (node (node (lf 7822230220957683957892) (lf 123158725681248) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056371) (lf 138553498501216) (lf 2056371) (lf 2056371)) (node (lf 794705) (lf 8559919828922833928200) (lf 794705) (lf 794705)) (lf 3178761))) (node (node (node (lf 1089541) (lf 3539277) (lf 1089541) (lf 1089541)) (node (lf 303139) (lf 9298113855443775946768) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 954875284074168396) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 936838887815643172) (lf 7449976939) (lf 7449976939))) (node (node (lf 80396297311661228071944203) (lf 3244417) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 61026184060967) (lf 954873082366558232) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027432081) (lf 1130493675953225742) (lf 14027432081) (lf 14027432081)) (lf 16443662549)) (node (node (lf 114908697059469) (lf 12215148598) (lf 114908697059469) (lf 114908697059469)) (node (lf 93696104730989123407757334) (lf 7896161312436369653788) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810635) (lf 1153059505665212472) (lf 1810635) (lf 1810635)) (lf 9445872513900345000124)) (node (node (lf 100615582834823) (lf 6420151563962208682000) (lf 100615582834823) (lf 100615582834823)) (node (lf 16980091061) (lf 963875884916981804) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 9445399575458545303564) (lf 1892581) (lf 1892581)) (lf 3293463))) (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284114751620) (lf 94568200896536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980235) (lf 1135023667752697940) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 8560226089090658467876) (lf 16980484325) (lf 16980484325))) (node (node (lf 112709673787531) (lf 1134986279256612880) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941189365777) (lf 100066027552796) (lf 26941189365777) (lf 26941189365777)) (node (lf 5704933397) (lf 1130512368053829652) (lf 5704933397) (lf 5704933397)) (lf 69826975031351)) (node (node (lf 12013723795) (lf 954857684640227372) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 123156980039726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820701) (lf 1130538759688732742) (lf 6241820701) (lf 6241820701)) (lf 211114890592352)) (node (node (lf 204823) (lf 98965710602256) (lf 204823) (lf 204823)) (node (lf 1564847) (lf 9371765740242601426990) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 891789696731316236) (lf 7852630117) (lf 7852630117)) (lf 3211559))) (node (node (node (lf 4765048839) (lf 3342697) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981061849222) (lf 900814493674995736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724033677) (lf 1130481580922486792) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 9445624786226239815748) (lf 17114718383) (lf 17114718383))) (node (node (lf 7527046286980976582794) (lf 109961363873816) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 31339638464533) (lf 6641611578635998052380) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 1153059503383511062) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17249001717)) (node (node (lf 117108257235091) (lf 13423370432) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416622745) (lf 16913006716) (lf 12416622745) (lf 12416622745)) (node (lf 6510338135) (lf 1108015258624950299) (lf 6510338135) (lf 6510338135)) (lf 2105569)) (node (node (lf 101715094462601) (lf 864786795630805008) (lf 101715094462601) (lf 101715094462601)) (node (lf 1728707) (lf 954868686199095348) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 9445777877827245113356) (lf 1892455) (lf 1892455)) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 14966513807) (lf 1135012668878323728) (lf 14966513807) (lf 14966513807)) (node (lf 127008023060679) (lf 1008916279908368438) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 9076861015148939018260) (lf 1908841) (lf 1908841))) (node (node (lf 84122371432581) (lf 3416479) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739076749) (lf 864791194214252568) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322848423588385046542) (lf 1130511268005314572) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16443662547)) (node (node (lf 5435957263) (lf 109964250284060) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759972) (lf 954868684588482588) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510272597) (lf 138004682096688) (lf 6510272597) (lf 6510272597)) (lf 2072827)) (node (node (lf 47832446984211) (lf 1008918479804039244) (lf 47832446984211) (lf 47832446984211)) (node (lf 4094074925) (lf 7822203208151649861676) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095056) (lf 1152996279987863560) (lf 123709958095056) (lf 123709958095056)) (lf 3293449))) (node (node (node (lf 4630585349) (lf 3457359) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 9372080975723843518480) (lf 1400995) (lf 1400995)) (node (lf 128107132035209) (lf 1144026468424073292) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 7305739405685070168100) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 878285499884830736) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 1144024266716463128) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206673) (lf 1130512367651176462) (lf 15101206673) (lf 15101206673)) (lf 16980549845)) (node (node (lf 936828446616682632) (lf 13691805772) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015777091751) (lf 9298122869240100470812) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056415) (lf 1130531062973005892) (lf 2056415) (lf 2056415)) (lf 70927023792239)) (node (node (lf 14429642899) (lf 7526956208386795044880) (lf 14429642899) (lf 14429642899)) (node (lf 9298023808193998979228) (lf 918844286689706028) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925351) (lf 738667307924226060) (lf 1925351) (lf 1925351)) (lf 3473693))) (node (node (node (lf 13221798021) (lf 3490139) (lf 13221798021) (lf 13221798021)) (node (lf 56628540203047) (lf 12886147096) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928820162629) (lf 1135030264822464608) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484269) (lf 9076734923155465437220) (lf 16980484269) (lf 16980484269))) (node (node (lf 95117487743109) (lf 702645109250031640) (lf 95117487743109) (lf 95117487743109)) (node (lf 167129056116752) (lf 116558702215196) (lf 167129056116752) (lf 167129056116752)) (node (lf 5704818709) (lf 1130534358286712852) (lf 5704818709) (lf 5704818709)) (lf 16577880279)) (node (node (lf 46731190509587) (lf 105564793757742) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772813337) (lf 112162266251316) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305045) (lf 1130533262801600592) (lf 15101305045) (lf 15101305045)) (lf 2105599)) (node (node (lf 1677893641) (lf 116557896908816) (lf 1677893641) (lf 1677893641)) (node (lf 1153027620231151800) (lf 963875885051199534) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 1152998479011119116) (lf 7852564517) (lf 7852564517)) (lf 3326247))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (node (lf 11745468587) (lf 9371720692151699734552) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 137997836484616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960209) (lf 9445669823322025230406) (lf 16040960209) (lf 16040960209))) (node (node (lf 3154255887) (lf 954846689523949592) (lf 3154255887) (lf 3154255887)) (node (lf 93089501971846011145191444) (lf 7527055294175667142684) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839151175) (lf 1130504672680280102) (lf 5839151175) (lf 5839151175)) (lf 17249001657)) (node (node (lf 99516339658901) (lf 116561320345684) (lf 99516339658901) (lf 99516339658901)) (node (lf 1007677) (lf 14362935382) (lf 1007677) (lf 1007677)) (node (lf 8523604055) (lf 1130537662861443182) (lf 8523604055) (lf 8523604055)) (lf 3162371)) (node (node (lf 101165338640532) (lf 9371729694952907980816) (lf 101165338640532) (lf 101165338640532)) (node (lf 11953940565911115702338) (lf 1144019870549000244) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047274535) (lf 6051207674188580175886) (lf 7047274535) (lf 7047274535)) (lf 3178809)))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 1138823) (lf 1138823)) (node (lf 14899724430) (lf 963880281084444688) (lf 14899724430) (lf 14899724430)) (node (lf 1035937878814244998) (lf 9371954895824997842998) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 197919140266084) (lf 7674584207470803320854) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 684626317392527492) (lf 3539325) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1062952877763674252) (lf 109964048924696) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1712209) (lf 1130531059214909452) (lf 1712209) (lf 1712209)) (lf 9224480056519836713138)) (node (node (lf 44531361882121) (lf 954870333855924252) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857885867424645268) (lf 1144019868938387484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 189122443133012) (lf 1130511270958104632) (lf 189122443133012) (lf 189122443133012)) (lf 2072701)) (node (node (lf 10256777044238889312262) (lf 963886874261880899) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8389107757) (lf 9297969755648862617644) (lf 8389107757) (lf 8389107757)) (node (lf 140752589652176) (lf 639588116121894924) (lf 140752589652176) (lf 140752589652176)) (lf 3244301))) (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927599370608674) (lf 6641530511643681980440) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1044945627757707400) (lf 1144030866470584404) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792478797) (lf 7674728330355460833316) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 24740957921293) (lf 819734301515366416) (lf 24740957921293) (lf 24740957921293)) (node (lf 131404458746023) (lf 9371864807339775852568) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430150867) (lf 1130534357884059662) (lf 14430150867) (lf 14430150867)) (lf 16443416757)) (node (node (lf 114358941221000) (lf 15033720928) (lf 114358941221000) (lf 114358941221000)) (node (lf 100617327796375) (lf 13423181868) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967398977738) (lf 1130538759554515012) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 141304358953199)) (node (node (lf 14429905047) (lf 85771570872336) (lf 14429905047) (lf 14429905047)) (node (lf 8523341871) (lf 9371900847131911159852) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 8707601870102859120652) (lf 1925315) (lf 1925315)) (lf 3244321))) (node (node (node (lf 1543577607) (lf 3162467) (lf 1543577607) (lf 1543577607)) (node (lf 10847144912192639614982) (lf 117657945423896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344827939109294114947140) (lf 9298113888429124780108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298226494919463764140) (lf 9076870031144286797860) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552868493) (lf 774702703288090648) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282405043) (lf 139648446742556) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319301) (lf 1153059503249293332) (lf 134704470319301) (lf 134704470319301)) (lf 17114783927)) (node (node (lf 46732801155093) (lf 109963243708468) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719541) (lf 112162400469046) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832804045) (lf 1153035862406725659) (lf 14832804045) (lf 14832804045)) (lf 17249067201)) (node (node (lf 1677893641) (lf 139647641436176) (lf 1677893641) (lf 1677893641)) (node (lf 140750441906360) (lf 1008916279371497518) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638241477) (lf 8560172032700990390284) (lf 15638241477) (lf 15638241477)) (lf 3408175))) (node (node (node (lf 11208417415) (lf 3195253) (lf 11208417415) (lf 11208417415)) (node (lf 15772016811) (lf 7895990173451506008088) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898083468) (lf 1130517864806744072) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248919785) (lf 9445795929609149972560) (lf 17248919785) (lf 17248919785))) (node (node (lf 9731956871) (lf 1008913529116033048) (lf 9731956871) (lf 9731956871)) (node (lf 99517816152213) (lf 9371729701549977747484) (lf 99517816152213) (lf 99517816152213)) (node (lf 65427317907527) (lf 1130531060959739942) (lf 65427317907527) (lf 65427317907527)) (lf 16443580601)) (node (node (lf 117110136316053) (lf 138551351017539) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564861) (lf 116561923440716) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 1153055653616320539) (lf 1843423) (lf 1843423)) (lf 3227907)) (node (node (lf 1286173) (lf 7896017190651223769104) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 8265096207105371308084) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798631) (lf 7231862345302922264590) (lf 7986798631) (lf 7986798631)) (lf 3359035))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 286725) (lf 286725)) (node (lf 103914386137229) (lf 7822239221555506102288) (lf 103914386137229) (lf 103914386137229)) (node (lf 7822338331541218279556) (lf 963875885588070454) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 9076536752677232869390) (lf 15638257831) (lf 15638257831))) (node (node (lf 9739988966106397196292) (lf 3309943) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59926672416805) (lf 864790094702608408) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747471) (lf 1130538755527983112) (lf 7449747471) (lf 7449747471)) (node (lf 130857723298000) (lf 9445840980998586548332) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1187857) (lf 10940022812) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 900819991501651996) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 1153059504457252902) (lf 135804116066455) (lf 135804116066455)) (lf 140753999036600)) (node (node (lf 7822122132367603810436) (lf 116561655005251) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564843) (lf 139652204838996) (lf 1564843) (lf 1564843)) (node (lf 794719) (lf 6124949611188743929864) (lf 794719) (lf 794719)) (lf 3482023))) (node (node (node (lf 1597579) (lf 3391821) (lf 1597579) (lf 1597579)) (node (lf 6509764625) (lf 9298077826646756917264) (lf 6509764625) (lf 6509764625)) (node (lf 110514274869385) (lf 123158725656672) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 8781397866791225835556) (lf 15638257865) (lf 15638257865))) (node (node (lf 900803498022609028) (lf 3473791) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 26941189349391) (lf 1135012669415194648) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027432137) (lf 1130538755796418572) (lf 14027432137) (lf 14027432137)) (lf 13724936101522781798452)) (node (node (lf 44533509398537) (lf 1144000075715338268) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424633159703) (lf 7896125283639350624284) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 1130534360702631992) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139104664395965)) (node (node (lf 10268893319) (lf 5756068777307456864272) (lf 10268893319) (lf 10268893319)) (node (lf 16980123837) (lf 109964049088556) (lf 16980123837) (lf 16980123837)) (node (lf 942183) (lf 7305577262904345001996) (lf 942183) (lf 942183)) (lf 3277077))) (node (node (node (lf 11074084997) (lf 3277145) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 7895909108658213191704) (lf 125905692565637) (lf 125905692565637)) (node (lf 876619) (lf 1144037463540351072) (lf 876619) (lf 876619)) (node (lf 16980484331) (lf 8781541981979301953572) (lf 16980484331) (lf 16980484331))) (node (node (lf 81000834017446539126980612) (lf 109964250185744) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071952929991475342) (lf 9372080980121890029592) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8929188018558074372242) (lf 137998641790996) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 69826975260727)) (node (node (lf 10134659219) (lf 810742495423397932) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 13423198254) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 1130533262130511942) (lf 6510321693) (lf 6510321693)) (lf 2105473)) (node (node (lf 1677910037) (lf 7895909104260166680592) (lf 1677910037) (lf 1677910037)) (node (lf 12819292335) (lf 864791195690647598) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 9445480640251838119948) (lf 7852597349) (lf 7852597349)) (lf 3309861))) (node (node (node (lf 4764852231) (lf 3228009) (lf 4764852231) (lf 4764852231)) (node (lf 819750800901554310) (lf 6641602569237720039448) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 9372081013107238862932) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 1153049056546455600) (lf 16040943791) (lf 16040943791))) (node (node (lf 6346382602072256233604) (lf 878301993096364056) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8929043885775664726162) (lf 7822194192156302082076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364932) (lf 1130531059885998102) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140204310323383)) (node (node (lf 83418980840614172431630340) (lf 109963377926198) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416639129) (lf 14228652116) (lf 12416639129) (lf 12416639129)) (node (lf 16980353181) (lf 1153059508886437992) (lf 16980353181) (lf 16980353181)) (lf 17249050849)) (node (node (lf 3825410057) (lf 9371720687753653223440) (lf 3825410057) (lf 3825410057)) (node (lf 1614019) (lf 900819993112264756) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 9445624755439914237964) (lf 16443547845) (lf 16443547845)) (lf 3309873)))) (node (node (node (node (lf 548871) (lf 3195205) (lf 548871) (lf 548871)) (node (lf 120958896808076) (lf 954868683783176208) (lf 120958896808076) (lf 120958896808076)) (node (lf 1630279) (lf 918844287360794678) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 7305649324896429572116) (lf 16577781959) (lf 16577781959))) (node (node (lf 1188963496839159812) (lf 3219847) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 90673421238057828838834188) (lf 7896017195049270280216) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6375923727) (lf 1130494775330652172) (lf 6375923727) (lf 6375923727)) (lf 7986913395)) (node (node (lf 26939175854089) (lf 105563585798172) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702859460773) (lf 9371765730346996776988) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108003719927611542) (lf 138002668585008) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1040507)) (node (node (lf 7822230220957885309060) (lf 138551887888451) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056363) (lf 139653010145376) (lf 2056363) (lf 2056363)) (node (lf 1056865) (lf 8707493781512778776584) (lf 1056865) (lf 1056865)) (lf 3211529))) (node (node (node (lf 872488965) (lf 3359055) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 9371900831738748370960) (lf 319523) (lf 319523)) (node (lf 128107132035269) (lf 963882483328925772) (lf 128107132035269) (lf 128107132035269)) (node (lf 109412288176133265261412394) (lf 1098968476816900132) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9597722763) (lf 3342721) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 963880281621315608) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206729) (lf 1130494775464869902) (lf 15101206729) (lf 15101206729)) (lf 16443662517)) (node (node (lf 114908697059465) (lf 1573027) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730988573316399126) (lf 9298113862040845713436) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056413) (lf 891820483057057819) (lf 2056413) (lf 2056413)) (lf 9445872513899808129212)) (node (node (lf 118207768879239) (lf 6641512492847125954576) (lf 118207768879239) (lf 118207768879239)) (node (lf 12684992669) (lf 1008911881190768684) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 675616913140924428) (lf 1925349) (lf 1925349)) (lf 3326231))) (node (node (node (lf 13221601413) (lf 3391835) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682161262724) (lf 95667712540696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1053954476615417994) (lf 1144030867007455316) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676941) (lf 8707800041680603316260) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293049483) (lf 1135014318145765392) (lf 95118293049483) (lf 95118293049483)) (node (lf 167129056133164) (lf 12886179868) (lf 167129056133164) (lf 167129056133164)) (node (lf 64327135158293) (lf 1130517865612050452) (lf 64327135158293) (lf 64327135158293)) (lf 13798732086116386390102)) (node (node (lf 14161207443) (lf 963864884029186092) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 139649654702126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369933) (lf 1153030364848939078) (lf 8389369933) (lf 8389369933)) (lf 17249067261)) (node (node (lf 31337759301641) (lf 12886081552) (lf 31337759301641) (lf 31337759301641)) (node (lf 17114325167) (lf 109964049104942) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 1044912086343614476) (lf 7315693637) (lf 7315693637)) (lf 3227943))) (node (node (node (lf 9597689991) (lf 3457387) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 7527046284777389129752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306960629957) (lf 1130484879457419272) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144045712696983726) (lf 9445669822222513602628) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7527046286980775231620) (lf 109964250251288) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864357) (lf 6715398554930970476572) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 1130517866685792292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577896681)) (node (node (lf 99516339626131) (lf 112163071557699) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526425) (lf 17047224446) (lf 12953526425) (lf 12953526425)) (node (lf 794719) (lf 1108015258960576620) (lf 794719) (lf 794719)) (lf 2105537)) (node (node (lf 101715094446217) (lf 7527055287578597376016) (lf 101715094446217) (lf 101715094446217)) (node (lf 1613893) (lf 963875885453852724) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 9076861010750892507148) (lf 7449944167) (lf 7449944167)) (lf 3359031)))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 12751913102) (lf 1144019868133081104) (lf 12751913102) (lf 12751913102)) (node (lf 118210990497927) (lf 1135017069474971702) (lf 118210990497927) (lf 118210990497927)) (node (lf 197919140266084) (lf 9445795896623801139220) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 110510650499205) (lf 3441021) (lf 110510650499205) (lf 110510650499205)) (node (lf 846771849111306380) (lf 900819991233216536) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12322920488879407054862) (lf 1130512367516958732) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16443662515)) (node (node (lf 44533509398543) (lf 918820090991370268) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857885867424759956) (lf 963875883843239964) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167513) (lf 138005084799024) (lf 5839167513) (lf 5839167513)) (lf 2089211)) (node (node (lf 10256632912558071889926) (lf 1135019264605519939) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4094074909) (lf 9297942734051098345516) (lf 4094074909) (lf 4094074909)) (node (lf 140752589668572) (lf 9076861008551869251592) (lf 140752589668572) (lf 140752589668572)) (lf 3326217))) (node (node (node (lf 1409392645) (lf 3539279) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 85772107743256) (lf 1466531) (lf 1466531)) (node (lf 1044949476249747652) (lf 963886881375436884) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943787) (lf 7674674287159932289060) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 702640711203520528) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 7822338305145354944536) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 1130517865209397262) (lf 1728595) (lf 1728595)) (lf 16980549813)) (node (node (lf 936828446616682632) (lf 14228676692) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107859607) (lf 9371909845535072895004) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728715) (lf 1130533261996294212) (lf 1728715) (lf 1728715)) (lf 115457138711704186634616894)) (node (node (lf 118209782145171) (lf 7895891089861657165840) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 1008916279237279788) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 7305649320498383061004) (lf 1892547) (lf 1892547)) (lf 3490077))) (node (node (node (lf 7231862348606289805445) (lf 3539291) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 13423018008) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388872717) (lf 1144037464077221984) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 9445669804630327558180) (lf 15906480301) (lf 15906480301))) (node (node (lf 112709673787525) (lf 878287699444989976) (lf 112709673787525) (lf 112709673787525)) (node (lf 3691421747) (lf 117658213859356) (lf 3691421747) (lf 3691421747)) (node (lf 7852433429) (lf 1130537656821645332) (lf 7852433429) (lf 7852433429)) (lf 16577880247)) (node (node (lf 46732801122323) (lf 954858784151855150) (lf 46732801122323) (lf 46732801122323)) (node (lf 1405154423445291032) (lf 116560312827956) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101305037) (lf 1130534362313244752) (lf 15101305037) (lf 15101305037)) (lf 17249067233)) (node (node (lf 3825410069) (lf 117657408552976) (lf 3825410069) (lf 3825410069)) (node (lf 1153027620231151800) (lf 1008911881324986414) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 7305739392490930634764) (lf 6778560549) (lf 6778560549)) (lf 3457325))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 11611234443) (lf 6641611576436974796824) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 1130504670667014152) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248936169) (lf 9076861042636729712710) (lf 17248936169) (lf 17248936169))) (node (node (lf 9961448974183116652550) (lf 954870333587488792) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337364) (lf 7822203199355556839452) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7986667591) (lf 1130511269750145062) (lf 7986667591) (lf 7986667591)) (lf 16577798329)) (node (node (lf 117108525703317) (lf 117660629778499) (lf 117108525703317) (lf 117108525703317)) (node (lf 516147) (lf 15034024032) (lf 516147) (lf 516147)) (node (lf 1040479) (lf 1130538762373087342) (lf 1040479) (lf 1040479)) (lf 3187075)) (node (node (lf 101165338640520) (lf 864790094165737488) (lf 101165338640520) (lf 101165338640520)) (node (lf 11953868503918561476612) (lf 1008916279774150708) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7449927751) (lf 6125057700878335901710) (lf 7449927751) (lf 7449927751)) (lf 3211577)))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 1204359) (lf 1204359)) (node (lf 122058542596238) (lf 1008916277358231568) (lf 122058542596238) (lf 122058542596238)) (node (lf 8486466154191170060422) (lf 9372080996614564446262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 24160051302) (lf 8560027923010472411158) (lf 24160051302) (lf 24160051302))) (node (node (lf 7379382255801213173892) (lf 3359103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709974640019669132) (lf 918839887301017624) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223437) (lf 1062926485121359884) (lf 6510223437) (lf 6510223437)) (lf 2007157)) (node (node (lf 3288473613) (lf 963856087936163868) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 963880281889751068) (lf 1499191) (lf 1499191)) (node (lf 189121772027928) (lf 1130512370469748792) (lf 189121772027928) (lf 189121772027928)) (lf 70926889558125)) (node (node (lf 10256777044238822162438) (lf 1135023662652096579) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107741) (lf 864791195556429868) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 7305550241306580729868) (lf 843877) (lf 843877)) (lf 3293453))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 864776900562878488) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1044949476249747592) (lf 1008923977160851542) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68726792429645) (lf 8781532974780047196196) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 42333143965709) (lf 878301992559493136) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384938639) (lf 7896161310237346398232) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 1130538755930636302) (lf 16309199059) (lf 16309199059)) (lf 139104664461525)) (node (node (lf 1204243) (lf 15033172035) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 116559775957036) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 1153029265336860699) (lf 1810525) (lf 1810525)) (lf 9445881521099734106302)) (node (node (lf 7896026202252887867526) (lf 6420169578360718196752) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953575607) (lf 9298122878036193493036) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 747674507178983436) (lf 1990851) (lf 1990851)) (lf 3178789))) (node (node (node (lf 2617319431) (lf 3195235) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 123155503644696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344237589254090412032012) (lf 9371900864724097204300) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 9445669805729839185958) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 878296495538143256) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170899) (lf 6641602571436743295004) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 137998776008726) (lf 117112149942421) (lf 117112149942421)) (lf 16577781975)) (node (node (lf 46732801187861) (lf 963869282075697204) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107974297) (lf 117659958689846) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980353237) (lf 1130533264412213352) (lf 16980353237) (lf 16980353237)) (lf 141304358772929)) (node (node (lf 3825410069) (lf 864785696119160848) (lf 3825410069) (lf 3825410069)) (node (lf 565315) (lf 7896161322331974303790) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 8707745985290935238668) (lf 15638241445) (lf 15638241445)) (lf 3457327))) (node (node (node (lf 13355901063) (lf 3309941) (lf 13355901063) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 8264925054926368129048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436432455) (lf 1130531058946473992) (lf 5436432455) (lf 5436432455)) (node (lf 15906709713) (lf 9076861061328427384936) (lf 15906709713) (lf 15906709713))) (node (node (lf 11745239183) (lf 1134990677303123992) (lf 11745239183) (lf 11745239183)) (node (lf 134702322573477) (lf 864790094971043868) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 1130533259983028262) (lf 65426780905495) (lf 65426780905495)) (lf 17248886969)) (node (node (lf 99516339626117) (lf 138551552901244) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548467) (lf 139651667968076) (lf 1548467) (lf 1548467)) (node (lf 17114587351) (lf 1153055653616377972) (lf 17114587351) (lf 17114587351)) (lf 3260675)) (node (node (lf 1946329101) (lf 8264952072126085890064) (lf 1946329101) (lf 1946329101)) (node (lf 112713432342661) (lf 9298122882434240004148) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 7305649321597894688782) (lf 6912794663) (lf 6912794663)) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p28861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78c086808d0f2e20244118413092213dc806ce511caa16ee30486eb0b7619ba805c61d20133d4c431500786763952802c1e30119400e156825aa0030f7c2e98fff89a60fea7aec4d31ca514461f484271eb9143e28785310a213ff60408e949ff712f42864ff98d26179c2e04ff789aa0fea7f5cfe51fd6066a74bc3e71d2d220644087a90be213ec36885a10c3a21ac42c879503a23fd602e819b000a022a7f9c3271fb53fc6404886d0c313fbe019802f1b713fb61f0841303323fae7e6881e9fd307447f3c4f9155d3f962fd84ff08253f8e7de806110d6022c7f0c8590f290d3e3078075083d0d361a68385069d3f7e021812b1f393f7603181989fb708bc7e84fd9845e0c8c12e8f650c3d3f5e33787550e813f5644187a29fa708bc12d8f7101153f462fa806904b910661f48418838b08bc0a081c5064209740cd8fcf8fa23f3643b87aa863b01ec20e4319863a0dfc18c4ecb81023b2a7e5c1ab0b0214327e4c1770ac213aa7e3c231009a09227e2c14703093f0e2578fb29f8300940688e9e9f7f1c342a780c11e86190414687d7913221e43eb47db90161f6a7dec5f30c393eee3768e569f731bb42754fb78bd609427dac57d043909be1e483cd04dd3ece3b6859a9f631f2c07a825a9f5f209c44a88309d270ad43878e929f5b3c741ad4fab901221b27d4c14703153e9e3b783da9f4b16b42d7866f0d0d3e8e28a8aa09f43145c61c4f9f815e04127cec0af01d53e6e0a38f99815e00aa7abc37b1eae2242754cea90a793e3e0b88f8e9f2f18441374f958ee2166a455c10504ee02bc14f459d875e0a622cdc59d0a52166a403c8ab06f6202c4034f9386523e4645287f391161fca7c7c56104193e361f385eb1e3205c42064f3d9e7a089c1128a3e9f1715f42ca4f89815e03a225fc4bf0d393e1e40d8f85911e21f27c1c23504ee00aa7c0c32304b93dfe15589ec9efb0f041e94f7b8042170211fc033047d02a605481049ef30f8403684129eef0b741c84f75846618342e04f7384ba3dc63f0878c9edf1834039826a847f08b402f823f01121f063e08f6d911e1e3a7b5c8670fcb220c3f24f698c363d9e12d8f658fc2218a7b1c88d0fc53d8640c8f5f911a1e3244bc275058520f644b888b10793d76024840a9eb7170438c86990a793d66029840a9eaf22843fe4f5587be0fe27a9c88d10312d6e1918b5a9ea308b411f46958e321a527a7c3df0b920fe27a6c1ff14891a5634a853c9e97172430e47f586ae1f2c44687f48d831b043964f49828e061a7a3c4450a86117a078c58307a21d0a076c0ed002e03c274cc3c91d313d162ae83fd08e91ba638b857f0dd21d0235fc3c50e2e1b4c3ac87408d631afc35885c09e870e7432087228ebf15ec3af4f418e2a157c35a87308ebf1c5c3af8f3f878a1d0a79ecaa504422c62397c5630e5d063e38a872d0e5e1a4c2f085c08313062400c818e87bb08c402385e90612093a1edc3dd06fa0f6a053c0a7002a029279dc07101491dee009877b0ef13ce631a844e9e6f01fc79b4f018e2e1b4c3a085310d39003e00780011e013cde1f485071e6b183c2104f3384660cdc1364f318a3e3bfc3c94f2f8b9608fa270ca4f0cc6298a1e5c3cb0e7d137626e84e10a793cb6303826c8f0317bc30f47778fea1fe43bb8781110221a4795c6d10b421872794c2e507213c9e35e87049e4b014c0c54f2380a613940c547f79e121fda790c88d10c53c4e3c088470a3d003600680011e260d5a78fc147037d1d1638b87449e3b21a478dc8770ff13c661f3823100aa00aa78bc4bd0a793c5617f830f07213c4e0b387a50fed3c46264851e9e1f1094781446f8bc611bc2064ebf9e1e187243fc00d00023afa3d2c88f0f491e0e3c1887e9e1f3c244324f0d8bd601542044f0b90b2205275fc1671d7e147a784c88f0f813c1e279851e9e0b10a4781c6051ded1f260a483908f0b1e143e44f018a3e3b041fd4eff90ee211a77ec3e908353bde1f4841c9d2b0fa477b48359d2a20d277dc82f11213be638b826f0c1a18443a24ef78c26107277ac61104d93bce119826e9de3156c7454eef875e3a22776c44d01713bae0c0817100553ba60b6817b00553b9e13a82c89d1315847444ee58aba13a2771cec7146d3b861f484209dbf0fa476ec61308413b6e119861304dd3b661d283d89daf20443cec8830f393b561d383d89da715840bb84f09da30dbc531482f914220ba3d3c8770f4d21ce44188729d7f3afc3d248ad910622b2767c7150e5d3b36447880e9d97184c13647878f0e20d2764c7f3111620ca763c565074a083a762c81510b21f1a761c3a31d593b064078ebf911e2112072c56501c93ae62b38eb88e7f1c5c39f4ebd8c3a3aee407888f10c93ae61d9820e9d6f1fb444588969d6b227c4484eb387460f4a758c3691d193abe11a823707213ab613a829c9d3b1c3474e47b3912a1eca755c10304393aa60a7821a8fd722543f54ea787d60fb429e4ea585ba3a8e13a83a907213a861d5817504193a7e107820b0756062a74ec5530e413a6e0be81f89d3306a410d4e978bce102a3f0c88d0f951e2e3c587e090bb1ddc42e85aa9d273a4c39c4e9590f2229a749c8a70fbf21e43ef4e91828e00aa747c4bd09d5224e44a8892913f228444f4e8d87420f4a072c0e51d170ebc10747898f121eda744c1770419) (ReplayFast.packedGroup 6 0x166c72983190136163c17889fe943b17fc03684f7064641ac80f41b19c2238dc37986ef1cae166c72983190b1e0bc45fb40fb83820f84119860704da09ac18f8345034606c472a85fb09ee41ac20980671c0218ac50e898b012a03ec015506b9042206442c888d110e210c36888af0d1e394c37c8e569fcf18ac7f35069828213540cd851f0f5e419e404884a9fcf387471b81d31c3a39047f38e251c6e3e0619085ff00d60f8427c8f8108253f9e70e8e410466181c136906720ca3f9a833c607046609b470e8e4109f2419450e8e1d09f2262c303823304da09ac1e3809503ea085c07d802b029230941a586f307b54196371850ea0c709ec06680fb1dd920760ec8e108f471e8c40e500789e613dc80381bea0c3019c1f084f908263fb440e80110f47220c3d180f6a0bf0a24727505d87ce102a7accf590825416e2b0820aa0b314dc2998508a0af0e94104505584b60b4c7b1cf630f95414e01f84d502820fec0cd9051901a169644687a887f316941fc504f86420972826c4710819168e2d185a10b3e13fc7f28325205f208481786d085f70c1417d8390a097407c7ac808ea0931bdc72a86ff1cae407c27b8819111a210c457408f845e023a81bc323064240dc72a50458c5a191281dc0af020e0412809c04b1d210cce1998390a00b0a8c0824fef87c20c9c7f28f81a0523d6680988208b4b048c71643f99c9a16941fc4f3383c622be2c785208b4b16942d0859f1f02393c4578e551e66389402f903b1c6e1bfc37e90051cae394c1f486051fde174c3cb8e3d10121094444841f09e63d64367503b80be0c8c12e87cb111a1e340f3808c9e6722bc81d8f331c6d40ee303823301060d4c81d8e4107d2079c315841f14ae09b40d881f6a07722bc72a81e71ffe3d8404648af8dee38dc0f3808d1f02393c81d8e2500be22bc716503b8dee38dc0f3808d0f2a21643fd8603046640ea819c6d30b813e062d285a10b3e17342e78e531c7a1bbc37e83e71caa38dc0f3808d0f2e1e544048859104622243e987e71ffe390421290331c4a017c7c050338c0e107c27986d1063e411476d4fff80c2407a457c5a50b3e1e5442c87d304b60ab44574f338dfa394c72a82330c0e09b4799831f1c3a1ba472083e92066074402e8ffe8dd307442fd86e8a08f13cc210485f911e217c2d5502f90b2221a816c23304d91e0e3c18814a03b1b8c2104fff806a40047b680868dd301841f084f90826206440f888d10ee1e343d586e89e0f02c401546e9810e00140cd43f99c9a0fe42ec901d1ffe38dc37e8e530dd2389402f8fef0f1e1e5c4478809101e212c0f18f068dd31bdc72a86ff1cae18141198f331c3a09b40e884fb066a0d9c52e86e91eb2298a7ffc5d903ce02343c787970f2a223c4048859101e212c3e9902d1c4a08bc02f8f071ca61bbc0478e549e0f181478384251c7a0f7c01a8ffe9e0f0fa420f902f1e0d40b63028233205a09b2817c4c9205d40b60f3808d0f2a21643fd902ca08b0a8c1698e2ca08708bc02f808f8bfa3e02046c08d0002023a820c33904d940e61ef803507f540761fc8e4d1c82018480e8e25045e17fc80286f71c6e079c046879510b21f4c12d86712072394281fc4f309f2387481ec1eb1e3d4076720901d1c9940ee136902d863e0d627acc735115f19c472843f99c9a393c45783e907f2389402f902d1c6e3fbc3c7888f10fa1bfc37b86fd1cae3954729868f0e3e1a9426484d309ae38f47ac8e10a0730ab47164fef8c0a0fa4677808d011207440ee802d006a3fbc70e8e111c7a10942ee840b0812107c25e84e308ce141429e502d80be18141f481e7011a1e3c3ca888f10b2203c43e87d30ff640e419083231c3a3954283902ca07308bc1f4825d06ae169c2fe8e550de61bbc72b8e530e3e0bc43528e110992134c71e8f59884a17747ac50378a0e38721fcc60504660fe471b8f331c3a09b40e8836706ca29521fcc2331c9e0fe476550358f2a21643f382d2a05f134c26b8e3d1eb2384213ec27d07210fe6119860507d20c7c8178e1d067a0d041fc90339c7a109420e43f983ce00d41fc808f1edb3db440743f983ce33bc1ef803507f60fe426a808f0992116c70887951b72051c42c804b0ff600ac1ab80b105d20e44818c207031940be18f81e700ba02343c7878d111e223440787a9205e395427d819ca05f18141f486e3205b1bbc20f8e53084a38f4815c035200122be4578e4ca05308bc2ff825ca04f181c7994f73845e073c1908f73011940960a38e10a0470aac12d48af915e1bdc802ce4100c2395480f8819111a1e3480248af9c82408c71285ff045e01841f08e3703ce02343cb87951012216441188af0fa6407c209825d04b63954279831f054638b41568e510b761cf43998e570b1e1d2a811ce41203b08cc303901d1e6609b470e833909f20744287902186ce297280ece4100c238dc0f3808d0f2e2024411884b203e3954810901d1c394086720901f1caa13e4290858f0de6395a80fc3e10bf613dc209501d8c0e08cc1a2826ca0370f4480cc58304353ec61178fb0a02f3fc43ea50158616062a809c8590fa540462e2861ca01b08bc2ff83e11c0208740f1810d0b0602343cb87951012216441187d30826096c24884f705464032807c07d1c4a01fc72085ff00e236441f080771c0206ec02c83cd07a2)) (q (ReplayFast.packedGroup 6 0x394a824c0870c3a40442e38e4f1ca63fe431887811ca140fe26c902187be0fea7f4c22f04b93e5e11785f5209d36460278d90821304240444f7380fa08cc1a28f9687f30fe47164d9187ce021c2f98fbd2022170c8268e4e90a317d4117825d0a0f1f54404886d11123caa1fccd9107f213cc4288e411ee6387428381e3010e39542f88fe910121e5c3744fe9a0de021a7b9c1d10dd2021c3cb880910da3d7c2cf86209ebf187c0434f238eee0d62428c08707c217cc030841303c641521fcc0871b220fe4428907d1ebe38747cc8e250bea3dcc3ea87cb10122234436878d1dba38440f581471e96187471e85c71ca60c2c7914f99846641ea7afd07d03a23d7c7128f7320921f2a7b9c0870bea0fa4840908308413d7e1198ecb0672395427d90209dbb00c483048818df6395a428c3f907d2364471b88511c3a01fc76e807f010e3cdc72a85f11dbe3f64712485183ce021c7b98e2504663b2c428831f1caa1ba47af88809ee7017404385f502463dca428c60f07d221421fcc0871b221854720843f0be601847cc8b7509ee39541fc8e11006207740458797101241a21fccb7509ee395427c8e1d06763fa47128061207e01dc1fc4fe980c2021c2f98fe91c2200c40ee808b20aa1e5c80f88091caa41a643690689fd341c47f48e1d00fa0cdc78f507180c2021c2f983e1038207ac82a904b1c393e666c88e4100c2021c2f98615087e38dc0f38b7509f238747cc8e11006241c27cccd91126224cc0a3812313a204ec09e807700963e62841c6130c1638947289003845e400a76ec05f1dba3892840c087010201ec71290791c0141f602f907d0466389283fc23306723b2a428c0810841210629388411116214283ec05f00ba389470e907b866e3b2a83cc5f50de541de059853ca0eb1724839c5ef0c3541c60458797101241be436861ea0db046c044479590d621643ca86e8a0d7171c7de50418c224102834c6f120cf186c2e38e52a0cb0c7c136506183aa022a82fcebb1f793fc67f887969f573eac3cb505590324126446878d0dd140be7b6808aa04705040e3819a943b07bc50e500f8f2a0b4442c87e6a01b0fa403f8507083d401e2ae84ea9fd721643fd4f63a0be36e2438c88f10e13d762e984d90d511fd619187f5011d1e8644687a09eb30a242e7845b20893cce7b182d09c9b08bc82a4a1d808a028a3fec75b0af61662052c8a10ffa0dea043ce4d014a0164043808100fe01d47128e1d1b22287437b86fd1caa394c0e883270bfa13ec34786d1111220243d7819c943b01fc03a80811c4a364471b805900f6380470e81cf064238b412bc22f021e0aac0468f7104ad021e05280591c9a39040438a1d00e201cc70e8e250bfe1bdc37e8e551ca613e480f868f064e40ba5fec1cd20c12abe1e2875d07b1287672680a5010e39046c886ff0dee395c72a8fff09ee206444688431e6521260ee84d70a3d1bce11790228dd3048c04641b1879a085a043ce4107c2016471b808700e201cc8368e1c810f38dc72080591b22079c0438e250362387403b8e01021a01dc72085ff1b220f8402c808d0f2e1e54404885910461f4c209902909e60c7c1fcd00f201906c627c81b0810f38dc6c8805900fa01e470e8e01021a390427c8d9103ce0fe472a86f31cae021c0028fdd0b1e1ebc8338520810f13e40f380870f2e202442588ae83630f840d845fb89fe0c947f544f18786085a1fcc3250dd106c62ff8f5901f70c8481440a59c9a0fe46c88f2d01f6041c1fc8d911c9a39041f080a50362027400c84f1204e401c712806d0bfe104c40d888f101e2abc37e8e5289e30fe46c88e4d01f6029408381b1013a01147088e411c3a01ac0e39048836339041fc8d911c9a03ec05281ed1c3a01ac0e09048814b39040838e370bf6212470e80a5013a10cc0228e3d1c22077c0d884f11c492126083806b014a02744248433008a38f470881d309f241a22fdce371c82070483784331c7a3d740f48e1109aa06c47128a1d1caa1bcc3778e570b36394c18c84ed0b1e0bc45fe41b187c208cc303826d063e0d1472a85fb09ee06c27aece4120de10cc71e81c11c6e387403584f91092189c7ae85fb1caa1bcc83285ff1c49419672b858f0b36390470e84f9046609b483283db187d3d761f08413103241ac4468e5510861bbc7ae851e90930c7c1908848a0df041c05080431b72047c716506d9c4a08bc2ff832104ba1f544048823209713e42094fe78282065a07dc3f91b22393407d8f2d87d21814216841c951b08cc765487d83d2028a07dc3f91b22393472080fb0dfe1bdc37e8e571caa394c2fd84f70d1e2a3470e81ed204e3894036901f1036208440c888f10b22234407887d110e210c3678aaf014610cc71e85d309a61a943a4851c955f00b402490011c792a362fd83e100d63f944108859110e1b4418f8327109338941198f2c81f718ac07d44f19c7a38dc70884d5109239543778e5306320bc454684ed89da14ac27848498bfe0f8427b83230363135401f851f108a21244478859101e221c1fd85a10da103ee7208fe701f638dc0d88e251c6e03ec4ff8e550de607941ed8a9c93ff01b482541b19c8208cc303826d01460d1402480451caa38f470884f709aa077c5568aaf097a13a4294850881f738dc0e081e91c2203ec7128a1d1caa1bcc37781b11cae) (ReplayFast.packedGroup 6 0x38f212ec5f5045e405c12e434f863e0d3c5468e24869f0fe42138e3d010e058479b8e5505420c8c71b85f5063e1724038834f1c2201140a3903d09e618744348877108e147c26484d31e550d3e40a83f88543021c2fa816107f207a40e5cd911c21058670e81611c6e072c1fc834f00e63874150806b1c82184c77b808702c238dc1fc8e1d054201ac72084271c7a172472b8e1d054201ac720834f0f530c7c54642a182c2212a0cec19d06b23fac3d6429b85360e0415046cf8dc61c120b0ce1d039a021c70e8161069e0fe4039806b1c82184c40c8e5509f617c477b84271c7a1724007861709a621a47298877108e1b3a0b0ce1d039a38741fc834f1032395427d823301523b2c18f80870be206743d587af10ee2024434888902c10d3e70e81cd1c3a389475287a91c02021c03480a907f20d3c2138e3d0b9217d41178e2d05563da23d4c3f9010e01a4054834f084e38f42e4807507d217d471685fb1ca21ea430584211caa13cc42847a980d202a404383f9069e109c71e85c90bea01d47908f251c2201141f4860f0842186c279886510c6223c446880f0f523cd40cc88d90ff13cd61fc8045010e17241ef8025015e36e401d83fb87f640042648f2ba02a394a792c06901520fe41a78815884e38f40438a1d102a216443585c91e4717d430d4f21810e01a405483f9069e109c71e807507d207bc7088141143a203444687a91e423c8c1938f351ca93c8e03481969e4313cc0cc48438a4e0dec42188549e3b01a411790231f9e3f421a7c3f900d202a403a834f064e39543078ef6869f01a4054834f07f201d404385f51fb61f54404886d11123bdc043860f1e563952752ce1d1c4a01a4425434f87d20d3c1fc484b9c3a02a41f483f9010e38dc0e98ea51c4a08bc2fa83211fa21f54404884b10da3d2c30e8e3d0b86109c28884c90a3e0d3e27984fb069e3952752c0871c6e02a430982331c3a074c765831f1d4a39542f884fb1e453a961fc807507d2407272bc3591e3a1882727d0470a3d287601f8ff6903b01d42d0c60b1ded11be03a8e94830f17c480b8ff2815302a440e83f9143a387404380a9038201140a385a10b86171c2e285c91ca6393c71e84e507ce061c206846f08e23a7a2d0ca1d1c3a051c1fc8071010e39042d080a90382221e2f988871e423ef250ec1cd015122061e38ea48f6f1edc1bd884390b620122d0ce250152210c70885a11e4905861fc88191caa021c0b08e570df6419a2d0c3f900e628740438615086e0f9c0e08045013a07344408e1c82c30fe40398233010e058430b8e510b42183483286d084db01cc1198f6f0c1a0ae415e826c9e4b02a4771c1e51c6d22be174818a90870764054481980e641020e2c8090fa902a61fc80a9038a39040f48e1d09f2021c2f983e10826206444688430a42163c72b882110b221ac0f78e37010e41ac8268e530dda39520e2c0871c8217cc1f08ee31c82021c0e283f9015217cc0388147110e2234431861e910f08bc1f087cb10320974209831f0b4713cc0df41c587f2389403980871c8217cc2d190411caa13dc80f882110b221ac443861707f201cc8208e55010e16842e386d11ca60c7c0e2488184660cdc0a3903d04ce00ac2c080f90ff70f3410e45a39c8202a471b87fb1c3a021c2f983e109f2104c410885910d608cc44087811e963ef40148e511c7a168c30690491ca91fee72081470ff6208442c886b1103021c2f98f4b1f7a41ac80887811c7a170c7298e4f1ca20f9c27286311e4a1abc7ba47fb87f201cc04385f307c2104c80f84f31caa0d140df47f9827e00aa136c26d06620e423bcc22f0f020ab47b340a99c8202a470887791caa1bd43788e571ca6135c04385f30c3e21a443b88470b1e148a3bcc4f7203e206444688430a3e135c72986cf8df622bc72b45fb845e0ab47b4440b837e009408241c587f201cc8208e550466021c136860d1ca222040b0c7350c2e168436741578b8e185a054ce11010e39042f98e370bf638940e280871c6e27fc72a85f307c202a4209882110322164446886b108641ac2908f5f1ca502a63fd80871c6e384483780870be6187c04385f31c22364471e85e707f201241f389ff1caa21a443b8847015241a420540a990d221dc42383f900e238444ff8e5501363eec04385f307c2218c446822f0f96096c151886910ee1fe4432888f0ef227fc72a85150dda166c4ec835b1f62055c0b08e010152004a837ce5320d60bc47d645fb9c82021c71b8e110be60f841fc823300e641bc70e814109f217ec2098e55103e184443b87ab20ca408a837ce4107f201cc04385f31dea395480f882110b221ac30f41c59c3a13e40e247fb9c6e1fec71289ff1caa41bc3768e570b36163c52f506f9c6e3844729831905e22942834c4c91f77148c7afc58f1f751fee04385f307c21fec771ce1d09f2104c410885910d63d7a3fdce111c6e1fec72a83f900e63bd26c8c03f1e963aec7fb47fb87f213dc80f882110322164446886b0ff6210c28f84c909ae13547298e3d0bce0f9c024840d099236441ad8a5502be3b8a82ad017011d413e00b81049deb08cc1a28ef48bf70f842fd504d8be60c9427f8f2284df08cc13782169f8315947e05041846641027fbc3df0b923fda428c32710a1412e1f0904a9fb317d47ec400d99de132400682f109ba))) (q (q (ReplayFast.packedGroup 6 0x38da72cc4871dc2182c72c488580762212755c48500193a962e990209d3b01242ee83fa9c5b38b452f4e97842e0f241e682669d2b0e941064e5785be054272ac0730141394e17181509ca315941054e4f89d214dc23a4e478b922112720ceff1c7b16342904e3790c61886310859f0c3d38b62be82189c4b218c30b4e1d890e12147234e1189ca3a5a700c0751df936e62c1821e99df115c7aa48a19d763d2a44acf651e95223e7a585c9007e21947669020911b019483c488b8bea096a444c20d01dd221622b8f4e9107171c310487b801a3ecc43cc58d16ed21de064802a90df051c0df83c91f6921b63b883da90c30c7c375485b890a120c70248598c1a09aa42bc5c91f7921563d3801290a7184c20e4851822a04a46fc484f8c0a10720cec063033921360e39052909701ac7f6484780be3f4a2fdc5f50bf51de62fa8778908b17d482a47f580be1fd241dc39d1f7d20e602a8f8c905708cc77c48298e3614f2043c3e7010d209e02d90789043017c379481587ce3fe2407c06d1fdd202e1f08fe481f701b407d4809845a3cba402c70d1e851b0638a86c09007127c7a347258e1a1c9211ec22d047908ee116823a848308b4120420583f608121fac3df07e90fde1ef83f684bf08bc12f441387c2104a12dc22f04b50966117825890030f34755473b8e1e1cea39bc70f0e6d1c8638687208e471c3439147398e1e1ce23dcc80b0f711df642d877c815b216c05647ff90b620aa3cbc8090f2d12ee42c84ba8ff32164410479f90b21e7a317c8790c5d1fbe43c88288fdb222c3f64777912a1dda3a0c8950e811f5644a88268eff22843bf47cb91421fba3dec87711091ebe44188388f57220c3de479b911e1e6a397c88d0e5d1a4643d86908c5f21bc31745ab90c216aa293c8570a4d1e6642985268eff2134293477d90aa149a3bbc84f0a4d12ee41d84ba86f720141bd477590020dea3a1c80306f51d063ff837a815b1e6405640138efe004a398c77d00251cbe3ba80128e5b156c7c5472b80da40a218ec3e906391ca61188fb6897f1c6425f469d87d63ce231cc7150e5d16e61e08eb28a0f1c5c79f45058e321a7213fc23504fd140e38b8740898f1c5c3a1426b846609aa134c23304d1113e1f5844e84a308c4128424f8462093a125c23104950936118824c84cf08cc133440787ce101a206c3e70819119e38d863888cb1c5439644218e2a1caa20fc7150e5110761f4841e85cf08dc173441b87da131a124c2310491104638a873088130e7c74e43fb87ce10221fcc07d1de90a86307900c83af01f481340f18e2e03c20b0c0811db502a61f38f0c812f019c0368df6810f11b4204400d801a3904054806d1c4a08cc0338e0107f2058403883fb010e38dc19b841a810f0fec0068e41015201b4712823300ce38041fc816100e2021c18f841a810f05841fc800d1c8202a40368e25012e13cc0388ef51caa021c2f98777039707941ac4097801a390405480671c020fe41fd82a1012e072c0368e25046605840388411083a0cdc71b81d71c22051c07c80ff005616dc135441d8466106e07f82668823104452e43fb854200341fc816100e2072c0438615013a012421b42a18396003472080a900ce38041fc816100e23cec051812b008a36e470881ff15a2295c82d820916e60eac0ae8b528397003472080a900da38940b083f903da021c03886151dea395427b81ab0e0e1dbc5b4400f834200aa006c00d02c2003c7cc8ee2801f021c1fc800f084e38f471285f5045e00340e0816100e236447a58e1110ca218c447888d101e1f2c0e58e3707f6000401d825b1b720a8c71682ab1c0204ac79a810483970794006400f9c4a00341f483f902c201c420d841d0a0614142dc85ad0c1639440f28e37010e17d400681c107d20fe40b08071039638040078e3d1e9636444328e11111e01140a3880f1e6a00aa007c00d07d20fe40b0807119de012420485110aba14f422681d9204a00aa006c00f07f205840388e95001e0fa41fc816100e2021c71285f50836107428185050b7216b43058e51001a38dc0f681cb1c020a8471e8d911c2201140a3809f069f03e401542a187f2003c1f480870c2a33bc02485110812157429e84650d0d072e1fc816103da021c2fa822f07d201c467780650566096c3ea87cb1012223443687e31e9638f402485110812027c2ae81070a7a38b423384651ec60b42006c161001e0fe403880871c4a17d40e5834f1c4a003c1f483f902c201c420d9037054205841fc81e91c22003c1f480710836069420e85ad0b7214140248511081200ac226800c869f389400783e907f20584038841b206e021c2798f371caa17d4283808e8397028c024804503950a861508e3c801f0fe40b0800f1c4a3e6471b87ab03d2051c0228613069e021c2138e3d0b920fa40388f370842395427985f10c3a1ddc434835710ee0ba44238f1103151eae1fc800f1c4a184c04384271c7a0fa40b080711c22135450e880f111e211472746938d261baa007c0870bea0d3c1fc84271c7a17240b082a11e6e39543d58045028e1ebc0328e010ff213cc00784c909a6062c72982e9061638dc3bb83568ff305840a383f9008a0fa403884210b7200ac07c809c8f5f021c3d6c5c904b90fee0b0814707f2011404385c907be0fea3d5c0870bea0fe421381cb8396) (ReplayFast.packedGroup 6 0x18844328ecd143a38540f4809c82c301c405040fb8fee0d6a009c0131bde010c0e38e7700ea03ec53f8e7e81f7071c73b8075033a17b477b80fb038e39dc03a8e0b1cd2109c2158e711cf6045c31088651d9a28740b04293852609220cec1c71cee01d407d819d09e61f142798df91c0106760e38e7700ea388407d8e0b00c6004c6f780431cd211bc73082ab04b61f447e68df9013e07042ce81c103de39ac190819c88df071c73b80751c4203ec70580631cd211bc213842b1ce239ec1ef85c9022e2a3418f884d02c3058470a446f838e11bc73b41c79c4203ec70580131bde010c0e387a31caa39823d1c0631cd217fc8258823038a1bca2cecf111c29071e71084f91c16018c0e38e7f0be6104c3fc886b1be639ec21887f0838f382c21a8cac81f7004c6f780431c4201bc050809d0382071c7308069056e39dc27c85ff0826208c0e280fb1cd607bc70a814110950ade0378427085a10ac7388e7f10de39ea0e3c06f002637bc02180a104da071c73b842d08561a1a0e3c06f04da3a040098def008602840578e211ae201ac27c85f70826206c3fc8ecd10d6071c73f84331c12181c7388e5b04d6175c0208f55056e1144075859d1f11071e03786151e961a1c7018e70832f13e442540138026382c0cb81c68e63175c7a88ec52041071e03780bb1cd202840238e5b05360a1408f89e0832f02ec0cb81c71cee109c2158e711cf611dc22b89d2838f38840cb840f09f2143c4eb4197823e39a2009ce211cd202ac0858e050026065c0b0c04502c202720cbc0631cd201d40398e771cc213e42ff82ab0f46104a0b0c0f31cd2024c74b82171cc20f341e18f7e802739a408580ab1c4238540a081c7006e383403188b11166004c3988fcd1faa065c0cc80f7063e13e415182ab1cee05847304e0d9c2a39a408580f30176024c74b821703fe39841be83cd055608244df4e098c0e177c816826b049e22041264e078bd6093a702ce69021603cc10b83c31415380e0248431014137fe2f5824c9bfb061c27c881f9e26207a6fdc07103da02726fcc42710b137de6568e769beb16847404df3890a382a656c4851cf52d7e03a8a7f885a028247ec0751e5923ee2428e768f8b3b7c73047a78f4e1f12457c049086602821a6c353069a0c845af489582ea0eac2b2820c90f7364470a486f8bea21bc42d812b013a3d2c43288631d9a1f8450e8e1503de07a47358e371c4121be021885b833637ba42cce711c16202c73448518082408412084c9115d202e2fa88948fe33d2c73847cf8fe20ca223ec05f1db911de23b852d08f91d2e01f8efc8dff17fc03687e1200a096a30fc6570d0d0d3e15f860d1de50c160a3834e84db0afc42c41b190ca3b342508f4e8007000c428800c8337172471c418780d6412a001c187000600340d88dff0c3e1bfc6fa806b09f21d2c40c8e071016207c7e6885b195a01cc306826d205a0c7c8118df3008a0c1404e8139039a081c0cd813f03091d2e0c381b11bfe1bfc6fa84f90c3e37ec0e98a5c8e7b1a3c80086d10f7a204a37fc61f030e06c46ff8003001a0fe470384f700e6216c306902d066e37ec0f28a5c8c3f061c30f8df510f6026c0d88dff09f2275a30fc18710f6026c0d88dff000600341fc8e070b1a13dc518859b0ee2284228ec6170da21ef443443f785ca12fa0c3ceab030d09be272840c830f061c43d8003001a06c42c6807307ee3874306902d066e09ba1fbce471c69061e43d800d030e045c2c6825f813638fa0c3c00300e6061a0d8c00300e63b7a0c3cedf1c55025e1e183d88007003443d80031bee061c6ff809710b606c43158e02836316342ff861f10c6219c3f08f53115a3fa412d901f063e0a8c70385bb0e661cf43a58e08830f37e42168075084e380c6fe85f51e9621944318ecd0fc228746f98ee10c1e182c7038e051fe60ab46fa825903d23b2a001ceab000504562e780ab00760a240638ed71ea9000e00680031c4601d4713400390f6390c0c3842d0a3a38ac155800d0b1a000c70d81cd022a1bfc2cd4115836229fa001c87b1c86061c216851d1c560aac2198e3b001a019408a80711c3a0fdc0ec8e0f207a0c7c19d8e4b0bfa097c3e687cf1d9a3f5407b8003200239221fbc07110f610b42198e3b001a16341fb8e0f008a21bc0a3903d013a23f453f88fb079204e478382c287ef135401f83f708aa19c4722451d801a163471a81e51e3d061e28e8e4310f6003470c8075084e396470f81871c193966038887b084e06440068e0d1cb1147643d800d1c3201d4213851c9e3f297c7ca8a549c8721ec0068115013616344e78f9513b138667158e191c853c460a08fdc9e1b11547a74ec189aa071c28f43f78a463b041fb4efd89aa0fda724c6fd1c9139761c0820e9c8f07947e18a5e9c7f3f0c4ec4e399d7a221271bc0691f2d38c643286169c5b0f041eb4e1f9c5a387a717c60b1dc138b60e68e298b1a38b228ec065090e3964770860f0c16397471f8e471c71061e03185f51c3238a42e48f4b030e09744348e311dfe1bc471784d30dea38cc2c585230326147244ac8951119383670c8e0d1c51386671b888c9c1b17d403285c91e96364412e8863063e1f844468e19207a383277ccecd1deb21943104ee387a23b6e2c1821c9d970c7c78f4e27890e3b843058e269d6721ac3104e378fc2)) (q (ReplayFast.packedGroup 6 0x203440b86ff0f2e041c0444429885239da3d3c7a702cd1ebe00981e11b2d1e8e7b8825a8f43120c740473189061cc473b479f8dfa3a0a3c2c42906391d2e00981dd1b2d1cc67828e7b08ae1d2a2cec0131b2e075c252c1e71cd510b681f8e82856f10941fd42af8c2609aa153c4871cf50a4e00981c91b2d097e2488e0a84770c0c149423980e6028a115d04f013d080e75e8f5482cb01bc09580af0dfd00e601c82851ea103ee01f82ed0481024603483211fd1018e2f4824e802735c40318e5b008e024403a80fb02ca398454680130c2609ac440824d0bd21c14048801302ca39841b08a8c802705947308e6901f639fc048807500c6396c0238013020e092412782810b5a09ac15181c785a206967b5862082cb02440b2842701f639fc15b885882cb024403a80631cb6011c0b2824f0b5a3bda0b2ce69012201d407d80631cb6011c0098ef70c26182c7308e810d0e0ab40988b47028a16b4126414587523ab207dc8fd012103de0d281508123024473b8013025604c46568e0a812303ec0318e5b008e37bc048824f075203da048ce77028a39fc2f9809100c6396c02385eb0bd239c47418705007640044068f53030e059471040f781f63ab414e8def1cee051473f85f30122018c72d80470026041c7348245040639840e389331c1601bc0978f831cf6216c07b8e7084070e1c1c5807304ce028c135835f069616dc0d18f82838f0aac5a3414580c6396c07d80470bbe093c1d4809100260514705806f0256028c14e83871d622d8a0a2cd7100c6396c0a28e6101f6011c2ef824f075202440098e69055623ec73d81311d5a2d1a0b2c07103da028a0a2c04700e638220a1c5df049903ee0488e7700c6396c0238249049a177c2f480fb01460db438240fb80c6396c2ef8e7f0be6004c0838e6900e601c40378e611c42382c1558bfc812339dc0318e5b008e004c04d80911ce2050c73d812f026210d47058def1cfe00ec05585c901f609342f48e8320be400207dc5f31ce237bc01d80631cb6011c0098107050203ec12785e91d06400440688111ea61e740c380c51c4207f40ff8fc51c2903ee6f78e7100c6396c1d4829d070e05141ee83071d063854276820909b203ea0a2ce6b07a6079452a41439cee024473880130136018c72d8047093a10dc2ef824f049a0ea40a18e6b090a382c0958def08ee079422b8a588287024473880130136018c72d83dd060e3a0c70a84ed09b21214705812b041237bc07dc1d91e9902462188e7b012203ec7054091886639fc2f984311cf6018c72d8047002617ac126824f07520f9c0488107025637bc14e8f8301ef188409f858d10ca218c43387a51ea61ebc0c384a51c4211440a3840d1c2a13240ec81ff006e0592031c0131cd2018c07b812f025637bc01c8285028639dc0e38433028a39fa0e3c01301ee04ac11c829b1cd237bc0cec2851679050e03784270b423c0c34340f780c6004c0838e6901ee388403881431cf604c46f78039050a067473b81c71cfe2024100c7c3039b1f9416a41c788623c0a0cece0b0026050c73d81311bde02ac73482850072018c21880f71c4201c40248107028a39fc74e8451018e1e7c3e3823b0f46028a0a2c5cb10123c244328fbc828703dc7108e0b00c601c407d8485090e37d473b40f780c6382c07b8e7b01f6121473b8075090e37d207dc42711f503de0c88239002639a40988def05360a142788b3a80c739c40318e1509aa004c07b809b008239a439882851bde04c473d80fb10f1018e07b81ef00c503ee7388e1509aa2dcc2aa84e90a62165207bc0fb1c4203dc73d81cd033903de07d8e210472004c73481311bde0a6c14281cd1499018e07d8e211ce201042eb83df045a004c0838e691ada35bc73581d3038e39ec09781311c1637bc03180ab050a3d443df87c30f421cbc3ce87ab01ee05140a180c5018e08a422282af054e080c10085871085071e07d8e211cd6074c009819d013616345b1886d16ed067607d8013033a04ac714419d893a39c411c8e691bde0a6c23b828508ae29ba07dce710026041c2ce80fb1bde04ac0988e0b1cf616340ce8e6b03ca071c3dd8228838f01042eb8ecd1e12213481082411c2a132417487a31f5106760f68e711cf601c40ce8e611f32075c21b80a2833b39a440584851cfe39dc21680a282c3079411540fb9cd2167402085d70026041c1428f510f861f1c3ce8f0b109a40847aa8e150992115c0f48f491cf607f409780c50156382a009ce69038e396c0ce801302c239dc0e3825f1cfe396c07d85d7103503ee12f8e7f1cb601c407d87c50fee39c40a380411c2a1e1442640fb9cb60ba442581c103d207b470a8e6b007a03ec120484d89aa4082425c07101391fde03887c51ce201043fb8785902e1e14120809d0f4707a40f687a290371f1473847f78082408426484d51c2a07a40c547c580e222ba3d1ce6b05da385212fce5b0be6097c2cece69033b00b402480450086067473841c782c239dc00981c71cfe17cc023825e88df13cc209425f80e239a4050809d03d238546c88e71086239ec2c6812904bd071e023801300e239a445785df01420274738824f086a07a473d8e15025213544ea86bd09d905867348161005a01240238045008639c472d819d9c2a37bc26a82850e610586009807102c2109c2168e711cfe) (ReplayFast.packedGroup 6 0x31473883df0b9240840af815512561dea19ac5c30bd617a42168e70866301442f48311049d0af601787a88573172c01c427f8bd60154206426981661a7211dce0b1cd203ec11d8e7f0cf239ec07d82691cd6183413f826b054623f40098d97021e016c81a808884d3004c6cb810f00b609a413fc08111f509a60098d9701f618346b8826b05460b4c3f38fe110f200b40198a7e8477004c6cb810f0476004c6cb81e10026365c0cc808c8477004c6cb810f01f6183402d8d711cd608ec1348a8d205a0af415c8e77003e005403e82a71c42396c246839105f20b9c2d8824e847739ac0098d97021e03ec02d8d71066a0cc413f82a305720e4411d802d00261ea46cb423b9cd6004c6cb810f00b608ec72d80330f530664044423b8026365c087823b060637bc12481090502403a246c0131b2e016c1538e5b04761ea46f742a78be60a9a13fc3371c420cc419a80fb0c1a004c6cb805b04d6007400a80811cee17cc13f8e5b054f00cc2e582a684ff35c413f87a91bde08ec24647a98be6004c6cb81090f4f1e342d7cf53030d09fe124824d060616bc13f83908f2b18dc13f4489806a022a0cccfe11d650426017805b021103ee07d81991bde004c6cb81190853078c04640fb9d0203ec3d48e7e86b3015482e42a79fe2022212fc7a70481066674080fb1cfe17bc0098d970332396c2e5825f1cd21e5430d425f8026078c6cb41998912004c6cb81991c16016c12f810d0111097e0cc8e0b04be39dc74080fb1cfe17bc7f0886b1e96186c73885c308da0a9a0ccc4291c2a0134118848904be39dc1f480fb1cfe004c6cb80af00f600ac09f87f10e9621bc045878d0fc216941ac84f3036a0664710486f8026365c02e805f1c4239840da8ede8fe310a470a8e8101f639fc0098d97020e075404687a99fc221ac3c04429809a08c4244825f1cee0fa474080fb1cfe17bc0098d970fe2382c057807b0056051c710805d107202247f0886b0f523d2c30d8e710b8e10a474147a98026365c026825f1cee0fa411887f11c1601ec057802b028e388402e8489107202243c685a50fc204fc07d8e7f020a0d6415184f31116067c3d48e6086b301ec0828ee10546184c1ac48398026365c0918e688fe301342448e690026365c02d8e8101f639fc2f782b1021e02243c88fe10fca21ac1688f4b0c360a0473885c70e520c4474147c58566222a3d0c013024a365a244c25f1cee004c6cb80351ce200cc72d85eb08da39ec0188e151d02121c70580af00f63c640a38e210f42049424447a19d0203ec3c08e7e891b0a441c844898026365c4358fe103a20232236c423010d10a62f584e50622103406e825084bf3a0412f84910906382c0968e7a84bf3a0407d8e7f0bde097c027804b10f639c21acc88b1cc1097e740825f1d0203ec73f85ef0026365c05787a11cf60d642148033006a00c472d8e711c2a11b47c4883900ee061c71044299d02004c6cb806101f639fc2f78359091a122420987a11cf602ec6b68d6f085238540ea808b0f1e3b3478487c51ce211b47c48f9d05020ebc404820d1cb615842f5840c88530d6405784288f8b17243e244298026365c0308e8101f639fc2f781e3030e022c710878d1fc201dc0a3886b0dfe3984119802b07ce1fc21acc7a11cf6004c6cb806110461fe43cb886b103603ec73f80131b2e00cc01a80311cb639c470a85eb08da1034272906b1d0503ee0098d971cd2048c07d419d8bba10bc04340fb9d0203ec73b85f70026365c0308e6906b239c42ee819d1cc20ab4241825b1cf61f4c2178fe1010e02240178dee833b0d647388e8101f639dc2148d7100f221bc0ce84831cf521be02a8e08833b177421780871bde39a472d829b03391fde0298e10810f013c04343599d0203ec73b85f70026365c03084291cd235b46b780350112122424684830f1e1e343c98ecd1e121f847a985a51e36275c2098e6106b2396c2eb80390f8b40847aa87858a9212e4398c4610b3b1fbc3cc435980f2181c0098d9700c235c47048051205a385418f83591c42070c7f343598c0e01e4816831f1ae238240288e150026365c0eb8e6b03b60d6207dc4291d02004c6cb8d7100f61e1473d886f0002017402f8e211cc21674046878f17fa3b347848e7101f6396c704804d00a237bc3988e1481f71e1473d823300f60fa43fb80fb1bde3854057901281f7004c6cb80310bae090407d82f30f892ff603d8f0e90df10a403d80131b2e21bc01a8f0f1ce121be0098d9701121e343c887e10fca21ba53fce091cb521be7408e6913ae3984214807b0c0a21bc13549d78bf2400a437ce6905460b4a214ce691d02004c6cb8e0b08521f844378e61090e124473d8e7701023c12214c4291cd623f40098d971cd2043c02d878d0111274e3a58e1491fb004c6cb802d006600c472d8e151163177c457c307049d10a60098d971cd2043c7408429006a39c40f388af0f1a0232457c0131b2e1f8443784911cc239dc0408f0e885310a4740486f8bf22082425c2ef109510a6243849110de10a473d48798026365c0f3808490df004c6cb8e69021e016c740849110de39dc7108f03039e02040428e610f1a17e43f0882090df124473b885b80fe3c0a42cc5d71ea91e16302878490971754120481b83c6022a3fbc5d719dd1f1674186fd1cd51efe16e834a8f77)))) (q (q (q (ReplayFast.packedGroup 6 0x39a46f78f090071004603d85a0800b050470a83311d06004c6cb80fb02120434730805f002239dc00285a102aa39fc2e385f500a218744328ecd205639c42f5824f060e1c120aac0510026365c21288b11ce239ac01a81e7205e40020a0c005002239dc07d860b02123b8427980131b2e0434730805f00620504738874b011613547984141800a004473b80fb0c16042477084f30b42004c6cb810d1cc2017c2118e7b03ba3b7472087928023001407d8109021a39840098d971ae2004473f85df02aa3854018814103aa0584710821505f20c241818e830426093411d81971ce20f9c7c181628477004c6cb803100be205c3cb90608427004c6cb803100be042400b8055042639c210ac1410026365c0aa8e150062004473f85df000a03ec084810d1cc2017c127801700aa39c437e8e8304271eec0cb41618026365c0aa8e15006203ec084810d1cc217fc02f816083ab05040098d9702aa385401880111cfe177c07d86010212043473085ff0462017c6b88019049e0be4184830303aa38840b0c1c302c10756014814f0a0a170431b816384260e420a0c0131b2e055470a8031002239fc2ef80fb02120434730805f1ae239ac0a081db01161e3c3d281d5003204fc0a6824f049a084c17483a902c5075607d8109021a39842ff80131b2e017c0aa8e15006239ac0ed808b0f1a3d4c20984f30fc21cac18f8141000a07e40df419789b23a920aac0111cfe177c07d8601000a004c6cb8109021a398402f80511162093c735814105fa0c340a381550f1a1ebc12b808a82ab03ec084810d1cc217fc0098d9700be35c43f0825b0546084c10a83910c6e3f5a008c0131b2e075413680111c2a014419883071d06093c2e3823a802309b40ea80fb0212043473085ff07c2004c6cb805f0062022c3c7878d0fc23d4c12d8413054600441848e830b8e3f8a008c5730026365c0188ecd066a001407d8109021a398402f80f30cbe35b46b7824f002e015402681051ce237bc08385c9204222140aa84b90022065a136c1d501f604240868e610bfe00140098d9700be35c40a0826d1c2a00c4045878f1fc23b343d2886b066a055c74182b70b9239c402a824f049a0ba417f830f0522084c14942918026365c01881091ae23c64109813f02c70e440b1829103fe37ba15bc0131b2e07540a0826d1c2a00c47f14293802e02d478a824e84db001408480131b2e0cc40a38e830b8e3f8c12bc035005e39c46f780af1e3107560098d97094a004c6cb8257060e075470a425783820a4c71089d3000a004c6cb80fb02120434730805f00a2051c12785c3110d00160098d97021201dc71081c9000908ee2f58e71006a3f8a0cbcecd00be08bc01a85c90ef640847aa84490a92063624b87870f31001607d8109021a398403d8e770bfe01dc710818d000a065a0c6c0131b2e17fc02f81618f4e022a0a0c0fb021204347308e211f0239aa086c07904d904260098d971c16016c0848e71006a1f040448fe110d605840868f4b1cfd04360098d971c16016c0848e71006a1f04044810d0f1e3b340a04161821a004c6cb8e0b00b6042473880350f8202243c78ecd047639842fa8e7f0283004c6cb80350dfa40047414111809610b40c68eaf10ed043673580131b2e382c02d823b1cc207840868e210642095c734410d9cd6004c6cb8e0b00b6042473880350f8202243c887ab0f1e3b34088814720023a0c0a0810d0d2e0c440b0811103fa0adc0c6431181f616342c78e7b0cf63a1a086c1410026365c705805b021239c401a87c101121e3c784811105d2043215bc0131b2e042473880351c16016c3e080890f1e3b347aa8f09022201440258e5b1bde030c7a8419d874a0f4a0a0c0131b2e382c02d81091ce200d43e080890f1a1f8411d8e610b3e0502086c2410622396a084c0131b2e382c0868109002610a46cb4109847639840098d971c161e343f081091cfe209c73441098f263bfc0848def0222014c70580fb0026365c30085dd033a39ec2428e77084a41742648f03083201fc2798e2103a2147a084c23b1cc2004c6cb8e0b056e39fc2fa81090f1a1f844108e68856f382c34e81110bba03ec05d805320ba0fec271886f0bba044402983fb056e39dc705846319590ade2ee811101f61804029842520ba137c15b85331e06106403f850c856f04442ee8053084a417427182b701f602ec437c67908f12146018884c8f3f013412641418de639a2088c1111cf6385407d86790f3d044670a80131b2e050473581db0062382c02d8111010a1e443f28e690476398470582ab05a5050670a81410f3f39fc3cf8e688f83214470543598bd60d623cfc23b1cc2004c6cb80311c16016c087888d0fa63f840ee80848283004c6cb81dd0026365c0a08e5b0062382c02d8e69021e1f043cf4141828239a2428c013021a365a0a0c0131b2e07740a045a99fc202220a0ce0b047639840098d97021e177c018805b010a1e3c3c68ecd0fc21bcc2cf85a90bfe39dc42881411c4201fc7818425109a39c2428c7a50026365c018823b1cc208bc705805b0ef602ac6f7804d049e0ba4184816709ae3a0a3e0c5d505e602143e082408fe3175c42847e78b02087234ec425085e37da34bc0131b2e00d42649020891b1a5c173442d809640c20aacecd0026365c01783350f36092c127828100aa) (ReplayFast.packedGroup 6 0x31a08ac45b022921d643a8f0b1ea939a602f89d685630ac408582d09cc33dc404446c18abe0eb4360481f89ee207c80f424b8612092a324c6490c9e170272dc5e30bc2139a72cc561016e02bc29e8383041d392e75c804b1c090ffe25383ff088139260da81bb0055391e2b8870f03f6151c3bb4e45897a13a2721c27b059139061f383eb08e538fe2a188429c7b193432385c09c5709cc07a8e2a837b0f242c081bd043538ee2b68571188538e61e481a9042d38de2c081ab043138d62c081ab043538ae16683bd0cc63a4a714c3c90372085a713c65308f5388e3128415086d388607082109c3f0ecc23247258a9e095c392487b8ace21ea702c5671c0938762b383b30ec21192706c56707661d84767457f8ace38321e7c3cf05971b6c2bf8502858f0b2c1c382c69c3705dc82d4e198d46308a6b7c3ab1add383e32984728eb71d6c3368e0e9c2b05dc2744e11835e07da707c3cf098d38360ba8e049c17036c75c4e0587660832149c2710525380606d820a9bf31db42cb4cef8ab233ba41dc273059a20ea6fbc36f1beb1d941eb48fd86de23f26f9c3a71d9d37be295850c9b2f0e841b4c36907ad099e03c82669ae315ec2cb4d6f82ea08226b6c5e504990a4615a8291092d22761cd82ff0d461ee444e872499df1dac76746998d32106a656cf910e752ff62f2824a94ff0d4c7d342eb85d608123fec4ab0aae1ff24e9c555060524ae0a9820891fb0e941eb48fb81b63b1a458c6530c711d4e1d383c50ea60f62454c55f074e1da41bd47258c82153c392487b87663b3a402c54f100921e61d98e8890df1bd428748518d46137a421c44508c120e62ad87570af612d42cc48378ca2192c2e048278ede118a410c3990d461c82065c0d5019600aa40bc53308f1201e136845c8fbb0ca47c887368f931db43c847c1888a11723ddc75b0f21137e1cc84df0e411e9e1d787a68f5f13040a847678ece1e423d3c55b047d1e961b783d28f4312f428547978ede1d2a3c9c36f10d91e4625a859a8f1b111424b478b82fa0c5a3bdc07900551d2e1b783da8e871954767472f8ede0f6237cc6570d3b037414e4697877e0d941e946378afa3a621aec70f0d9a0b5c1ae45c386ca0f5a2cfc3a7069d0b061e682c08b171dc41ec451f8aee111426845058c761182271c6630e71137e75b82f689a31ce441a8496894b1dc4231448183060832231c36b07b511263ff88a8885b1adc23244258efa22a21bdc6b508c90d76403873a869f0f041ec43358d9a1cda188c20505e60a3a187c771056d0c3616b80a4860715e42cb42ff872a152406182fd82be0812160c0ff1f690ade2aa859685070a0c102429384a60b12148c78b106d0a0e3f787b484db1ffc44d425791321fbc230423f81b2083a11dc3bf06ba3a3210ac36507b5084e028824883bb177c12541d58ab6083a0cac05f0bfe022c7b0841282c713542918eff007e204c42641618bbe0556023824c828301dc74841098bfe096a07dc14905cd02b603c834e811b160410d403982320232002c0051cd1004e15a87df0e8500160098d9701f604240868e6100be001472d8033107202243c78f09015a00440a08def00720ae42eb8e7f084a39c20a0c1410026365c07d8109021a398402f80051cb600cc41c80890f263bfc056807b0c163b8427980af020a04b473d81e31c7905060098d9701f604240868e6100be001472d8033107202243c687e10f1e3c2476680ad002201ec1f48d7105460b0415d888b04b639a473f859f007210947a882411bde39c414082e9015e21447aa90211c2a1144264804b01de03ac10387c9022102b673b815501f604240868e610bfe004c6cb80051cb600cc02f80f30cbe35b46b780ad020e02243c7878d1fc23c243f08f5310d63d44120872b04b6061c1ca82d7077209cc3ba87410fe61f7419482b510960a1430e8e831bde39fc37c812d028102b673b815501f604240868e610026365c0028e5b0066017c0b080ad1cfe20e40448fe110d63ef2056c0fb0212055405680131b2e001472d810d1cc235b46b7842f1ce220e42ff803300be02243c7878d1d9a3c243f08f531eaa40847a882410e56096c2098445097213441ca82d7077209cc2b9884282c339dc0aa80fb0212043473085ff0026365c0028e5b0066017c6b68d6f1cf61e84044823f090211fc3c7878d1e121f847a982410e56096c209839505ae0ee413984f50b1a0dec4ec877d0a7e3e2a0aac0ad0026365c0028e5b0bae172c7388e7f085e39ec09280ad000a396c2e58e7f0bae39c421785d51d061be40a0c0131b2e03ec084810d1cc2017c0028e5b006602243c887ab1cf63a1c2c580131b2e078c11440ad800a396c07d81411cfe19dc05685d51d061bf41ed8b62815b03ec0a08e7f1cd204240868e610bfe004c6cb805f000a396c01981551cf6049c044878d0fc2096c15282a91ea6104c395878f1e1211fc33b83e1045e03cc6b68d6f047e090401c828305ae1dd41bd8b630fe602b41ed872f06a6065419441558cf203ea0a0c0fb0212043473085ff000a396c2e581551cf605040028e5b0b96004c6cb803301f604240868e6100be186c734886510c63c243f08f51059a222a0aac109000a396c07d810d1cc2004c6cb805f024a0a9a0a0c0131b2e001472d803301f604240868e6100be2744044812d0f1e)) (q (ReplayFast.packedGroup 6 0x1b340c98f92995b0eec656832e8d271a4c384415d8d46152c0ae84de8e7715d439d46a18d42217a2e1c7650b850dee2af837a8f4b0f0c3d24497888a128424b509583263f9a849c3c30f8b0e8c1ec46b387ce0fac82e87c48cb3158c32c86b3083d424630285c08fdb1ad420f47758fda1dd2847c75d07b502d615d80b49fcf0eec3668f9306693cae3ae8fe684d738e40d4826b1e5542361718390a117177c12750898d5a12fa843c7d70a6e3d12842c6b90e11420e25e8fcaa103180c3754e0780aa381a83ec01f030941ee0378104a0f3006400f809ca0e31ae42e0506f853a0a64834c04d00c510b61d6842ca0cf01447a450658a660872830c7511fcd417e1e08ed49beb0eb41b58df486273d24189505d804e006c0735055809211da3cfc1750f3e35ba829c3a11ef93bb613d80d11dd93b9625e87d787fa3b9211ac23504660b12189c313206e0932147c7d7051d1cee366873a84fb1c6c13e504f897a15741fe84e6a09b127434341b9837206cc015504ba08e412603e82c29ee31c647b8504785920b0c306902c9e2f157478b503f87a23f023cac015020902d605a87949c4315941d58e20a0671af42b090328f3f40dc3cf8312a06f0c4c2f48316a06b0ef407a86630aee12842228290a067060c7474843862a179442146dd8eb21b72818c62b0e113ac61e1821c983b0ee41de8c1c86970f0c758426b84d60d2a817c6690e7d40a629c852f09d1409e32a841089a315dc268502587860f5a811c533019e02e280ec21b00ee087280bc3a902fe037c10450159122227c19a50138a62086a7cfcf9f042d403e021809c84d7184403c826aa01b106c29e50058f961ec2751c071037d38fe13182c49c4b0f3475146cb8ca238fa363c6c70d962174712482b8b060f4441550038d6e38727fcc3ad1fef1d844584ff1835607d218cc6bd02fa0c627f7c7610caa3c92753c657053536e607886651b71063e753818e9fdb0e1c14f44e38aee138a7f5c04f09d11ffe037807703e508de11b87fe9fcf19b407848178a52205a13cc71b04f20e427f2c3a9048a1aec18a400f834e003a7eec06f01413f6e0d087ae9fab0b7c7514f9182063e427b1c80504da3d8a710c17f1c413f4e7e08d6e9fa3129c30f4fcf84863e227e6c69f0e413f0610e80af1ed53efe2c18e989f7702d47b54fb782de05fc0154fb18eaa1b7636e85029f2f37fc2764f638a9e19047b14edb89b2223a415c82b00f23b6a205c5030dba102a7c8c10100553e360b5802a9ebf086c75481be8f071e0c0cb4843862a0c5c028824c8fff0b7c01547d98aba0ff47af84e6851b0b34139839d0a9e1904060828d0fb21ffc42146e782fa1b82372c6e70dc93dfe106820f009603aa7bdc20f041a012c7ce4f7185c20e427b7c3e707d210da17cc3a905f13dae10d821d1ed301dc08246db809e1032205c58307a2140c10d821d0db601dc2054f67804a06fa7b2c3fd08e50be614c82f907211d162c183d10e891b9637285c09e73158479c4f638182210e2508842851b19041464f618cbe03c2240c3ab09013d7e29b84729ebb05f427646e187fa13b236bc6d70dc21702146c0c105193d361d5820c9c7f0ea412282750531199e333866b0b8138ae2fa90108117017c0454e27802e3f022eac5c71cf509062ea82409bef0e9c6fb484d893e38fa0e1c5771c55045601881c28217042c08a47c58ac6389a389c05f0f891c4601f884c8de7019437946918e221a4225dc3e5097518be389862e866b0eec19a4f25875a3c92755c0751d5521660208858821301b4084424b8bd2092a410c54b1041065e01f8196847f0ebc11f44818ac212027a3c3c31f690c061d28e88852b179414a414986020522137c5e704dd37fe02a8dfe99df0e9c6774e1f8ace387a74ec4331d39214e04088528e5301543944f43878638d279fc57d0b2d3cee1078e4b01d53ce6106820f015e3baa79ac18104210cd62ba83348b27155c25585929e671d742834f3181b6386a797c66d02cf1d5407840ab87a2087201bc0ab006e059a76ac7691da93cb62be87730b31140e2c183d10a05152622285490a4d3cae0d483c9068d3c9635b84209e430e9c1e18df68ef70b1416480af0ef53c7e1c3837d0cae0a7278acb11017e3082789c565041d18e632d86389e231b648194db987a2160c07885030cd240ca1bbc3d11b710a56026829504a10cb601a85c91fc617cc2e48fbd006a21944318ecd1ea6408428b8e8086570cb41bb832a9e1f1c44389885c86eb0dd41b987989e0f00cc2e58fe282930524246488b80be222a782c5c91d7a40aa755c42b1d551fc67668f090fe109be029826e85e701c40a381e9037d090617982409e07405c12d4efd86420972779c5c90bf53b162eb80411d893b7e02085d71ea13b5e0118f7a9d8b3d547628f509d97017c2fd4eb788a23d3a235c46b01513ace0268eb28f071e0c7ae4eb38bca0a54126425f8baa0bcc12f4eab8262010c0504ea58aa60e7c39142af81020aba74bd0410a1921561568f3313ad059e42a81669d270a241684e778bc601242188e769d231b8c1a542a780c20a9a746c06d0bf53a1e1e981ff159d3a0e0298fc49d0301842094e7f8c623dd273dc5f10c3939de23583fa9ce30184045c1e70115312e39a8c4a9cd716d432e419589ee06520e1c05d03860212063c0ab0216) (ReplayFast.packedGroup 6 0x218c0828ecd1ea6005c04f8711030e36b40f48db085231714076806f1c0612742c28229056a433c6d9422980de03b42fa861b10ca218c43388691d9a1eac4568f1b1dfe08a41488ddb0e22369c02281ef013d0a4603786ff002e3f72114c7e100de03b41ed82910dfe042400b809f03820a9c11442919bae07941ad874d174e3084588889d0a450a0e05684af103a12d425580ed03a2058c33a867b096a12ac07684af093a0a442e582b50bea08b430d8da310ca0a1c7848282856b172c6e28dc1050e17cc75f8282852312ac25782911b8a368c6de822d015217246ef42918b8a0a446e08d9f045b019411642918b8a12d425584af0522366c0368f0316423d1c153c2cd174d0a4625a84ab095e0a9a116c2ab1e0502b6257881d096a12ac07681d102c619d433d80ad04560a441168d991b7a0a9e0898b20845b17cc1f080ed093a08b42e5861b10ca218c4348ecd1e123d4c7878eff05060a1c64f8da300ce104c245848f054e0104810878510b10a9e03985851bbe0124203809f099207042914283976a2b9411e8f511dbe11142a88397007a0a0c22f4291845637946cf8db7050e18844f0886701ea1f94167422b80e64342100c11304023d420b1cd89095e20746e684b5095619ec33c86751ba217140b18dbf015a367403382910c1a17cc30b88631ea6104c80f84f31ba63dcc40c83450cda1a4a056c073015a0afc31b822a852317cc1484163903a37342fa82a700da161430b88631ea63d640c3901f09e636bc6e9857d056a165c2aa8343013e101c0e081e91b96058c6d24343802e1bfa15ac0ab043a0d0c1e685ba854f01c4148cdaf2016061a0e8c4b5095603b433c86750cf612bc677912f1b9e36fc6e8865f0b0a38ac4348eff0522373430585a1083201fc2798daf03a21482148c5f500be38ac43187e11fd221ac7f08f5310ca1714781822f1baa12741f08f5905220a9c0448db5006a02a46e542918ae60ee443885c501ea2cf413982b505221f7c2928445088e190c42f871f05b61b243484cef896a12ac07684af1ffa37246e689d1021e04346cf4b2193c22864505864119de2c826e4c4af095612d433a867901da44b42f9912f1ba2171430d886310d63d4c7f08dc91d0213cc030901f030e3b746e98daf1b4a0ce403e903c9b9337241968e711b9602a46da512f895e12d409189d0a25b37a46e781231b17278450c8a0b0c8233bc5104d879ece3daa6c2c107095603b42578d89022636140088d8b0cea363c33c8d8d0b8a04346c3806d167a0b347814e2d8ede0dac7164f038bea3c0a590c3c307b20e94436836f14422c841108ab2a25715f41e1821aa25300d42e79020a0d30c24834487d80e2011443e512781b611da836c02f20d93de602f8088908321042804f598bfe3de243ac45b007621d47ac50bb874a42ea892c55d09cd1b8e42986e3151944061d0910107ad448e1b7876f2061448600b80150132430284ac2d72129447e1d3876b07b11e2e16e835f0f1544761e685831dc6086c0d08f90a237194c88b5119874e1da445851178ec21fb288ac627086d38562b08e149ce300cc7385113874a40927edc16d1fb5138e1de84e2910f155479f4241807a09023bdc06d110d08d611a877a86bb0eec1ae434d83220d32182c07706094446611851b1539443e1dd8bc6a21b28dc28c8ad6a2170e743904f9782fa1af47cb8318a2132014571431986da0c62883c01d002a03ba07bc16b01ed441640289dea207184c2e046db98761454620447188e21b6a20ec5ad083944061c2837d062943fe0608724a1fb017c7ec50fb804a006407550f98d7a13ba87bd0c311853f3e1d482991f9e0a7287ac567082143ce11188b8a1e33edc10650ef8bca1972876c9b321d7146c50740f7898a03da874c5671d7202bc79d50e78bb6177c18a50e5844e089451b50e3a1c62a8428c8c36a1c7146c28a8aa2a1c3151c2a1854116490b7e2b2847281af035c01541558bca055207bc2df01ed39ae2d68e6aa1bf31044028baca1bb282c1128b10a1b7273c1128acea1b30a8410d4f8d80963e3236dc5e30db5435e0228f8d0145435622d8bb4a1a701d4868c0470141433e0238fdca19b161479e89c1044626ca865c1ab0a1543262a285431865431e5a290c716753c4e06d8f12a18f0b344e74c5d8a8a150c2a08c5ca18b14ac0a84f67803a3d9a392c641073a1c92861c22711d541c62b0823e8d5b1ab483847ed8abe1fb2860cee903f10bde34f82f6a17f0b5c85050bd9f8e084c10450bb8ac2083a85cc5e90d85094639482510bca11ca173c2e7072142de2b084e8867f037c0b9820885cf0cfc1734795802e1e5234dc04701390b9e0a6869b05cd125e2bb80f5092d0bf61cb82fca14f38140b490a71c710bf62a682fca16b178436150a98aca05cc85450b38d7a1e2a0d7c1af00de07da7c9c6631f2542c602181f0a15f1a7c20f4f358ac20ebc06f8f348e770eec39d50ad8b023fea2e1c3a7077e170a855c051052d42a6070820aa14f392c7c850a5835207d2721ceb91c963cec7ce8e42a1471b5436f88369eb7183c7ad503584e60b3481a50a184e60e543a04097874a025a24bc663092d0bde0a982f6a13f0d5417b509d9c0a392c0c54639876218e284dc3b107214266012801f0209015e2028056a12f0d54194430d87720c327c9c3bb0e76))) (q (q (ReplayFast.packedGroup 6 0x187443188691ea63c6c0c38ce10b5e135c6658711087a31e42e68fff1d020ba41838d3d09e6145c68e86a506ae16b443045af9a7614e429784e707060e345b9843d0e22332c2d78b9d1a3916be0f681d914b504c629c852f09ce13e42f98785081e0cb42d785d316e610f402381ef102641ac43288631b223b347a99001030e00ec6618c8b026237ea409c5f31025174e26984d5190a07bc66b45af89f20cb429c852f09ce17cc2e984d309aa321466b87111e9633ac2d788628ba714e429784e70f0a174a409cd9119ad174e384876f16cd13e63c2840f0a6a14bc29c8d351026139c6b184d316e610f42e98bb50e22142c67384f917012ed66918d6307060e346688b9d862e0bc45ab48138f0a1c6438a85e9066240a436182e90612204a5a9c30920521b0a409d0291a6a334469184d510fe3594376881290ff077c27b887f103d204e1c18535071214bc6b383d70b2e163c61c471180e2011c1c1852f03d21a6c7a48131041d174e2e981ef19a21c444098eff16a6339c27c8ec083df22b418381ef0bca1eac1094b53808e01c40f68dfb168712cc05141d383a637f2590c3d5115d2b963b78b628d4b1f8438d87190e2e24cc5bd85c10c22182467b8d390cc604222e6cb7916e61a8c5a941ef808e0c1c0f7907903150ad62e4868f0c2e21947668f85056a40841fa86a50b9a3202457c8af16dd284e5bd84af171d22be5b5874916d921160368844915b01444574883806a07847f147858c561e12438cd750662335242cccd3066235aa40ecd3d000a116c65347858bbe1c6c38c823112661e1221ac5df0e361c64023843502c21eac05086231dad1eae1c783830f551fd631385c083c7078c3fa47e38a7614bc23a8eb308e51f7e29785390d7a13aa3e1cf3d219a284a3d5c13105391e1631185c08e9b120c65e471380e2087a37fd0d30de60e3c1c18d351bfe1be4054448b8de608c42f5864319fa122c6ff46e9990631cc1c78389058a1ba463a406587d20e3c29d838304623aac05180b9053a00ac07b8248806f08bc17480a303820f7c1c7853b025e04c465c8c9d0172019401590d7027e334426a80368de708c42ef84468dd30ab45a1469392da12cc46141cd839a219a244c05d039e1222348cd171df24002336c6130102110477b4645806a3c32321c71b0e320fa488145d19886198c5ea45cd8c7a001c42f45a183ce1ba21a2c7190e2e18441a286ea89cb0fa438d853b0a6a14bc11884e51a0a3d6c2f48d031df240aa272c5c9006a1c6438a85f11cf636444328cc51d9a0c1c15a9001099242e46814429824e0a443058d010f0221ac7f0842888fb3d4c80f446d855a2f3a15ac5c920710a5638d8717056907262fa805f1a1600d42e4826f1a2e18742e4886510d63b347f09039032e12242648cc703820144183818b028e072466f426f8b921c6438a83090bd21b0c26490211d763c8a004c0091a1a41ac68b81990bd61c6438a83090d86139423e8cc680130a444318f530012345430586091a1a3ffc68c400991160a8c3898cb1024a0024687412590d63f8443185f50852041c0928119192104967a985eb08da02bc68681870dfe01dc66f400990d63f8443288710bd60f9c02f85f5045e1c6c29d85350a5e08c40928729050216840448009005e00c46488cc7052a344c2e2862d0906191442f8d0d08a23d6c1378d190d1e345a2d0c107023a324405784831a1a01ec0824125860e331c01881250111149630d8fab1ef1148e7a985eb197a328c236812d015e352437f818700ee33a2247ccfd00be34446b089d70fa63f848368c9d009a1fe42fc823107ce17ac2368d450922061c65c8ce7091e01dc0178031193a3e6c66845218e360e3c1c48717058632e433784850c163512008c71b071e0e2438b860b00220b0c337448f99fa017c688838f07120b146b089d709221f4c65c8fe100ee41b4044903b1939122e14082910bd6017c688860b1ac2122c64e846d1aa6049c42a448b8522182c6b0828100be344408d8854888f1c6c38c83e92121106601780311915101e22d8f5487f73b348154087810e0a721adc2d10fc61f943f08867021218642e38d02868704bc10e42cd8a6a0e2410d41cb863e072a15fccfb00da350a15ac60b0cdd0a9e304866e85231c6c38c823107ce17ac2e042838b9a134c22a83f4847b0a8c337422987d21c6c38c8231045217042f6860b1e961e0469c422b9ad241d469b42298bca17a411485f51106340a114d01102ae35aa100c5f30bea33e20e8c7e1111a34042488cf8815b17242e38d3a80cf12bc25584b50cf619d433c80ed03a202b46c6881d1bc608a46d0806701da37a46e78dbb050e17446f6822b1bb2080411e8ddd07f6101c2f385551bd6107c38f82ef176244045ce423d9dbe1f0c3f2811305a908ae6e7822b040300b4100422b845639546e1422b9b9e17fc37987cd1e1208f47a88edf05d200f46ee8da91c0607bc83e40679b9e12d4257822b1b86368415585ff00ce044c72642298cf202b425a84ab01da12bc0e88d8d1b9e19d46f48b3d050e433c6dd416380da3c0a056c1d1096a12ac0768675015a363c2578d851b1502b625a84ab01da07440b186750cf612bc2c2881d015a0a0c0378e03052237c46e28ddf0b9208a2148c0ed00de380c2e282911bce371c6f085f300da3c0c30d82a310ca) (ReplayFast.packedGroup 6 0x8ac08981b11a26084475d802c836306c46b48eb302aa0b546518c83094e12b408d89d0836317bc83a88651d9a00b40d88035007632047558ca0836300b40d8824d0bd240046b541b1808e06c2016cd6d05aa00b475b422b871e0e241188d371a72342c2f2864319ee0b141568779168e017c2158c78822708c4089822b0bca190c11442118b9241cc68a41138de60fa438d853b0a6a14bc11881131a263acc2f28c910c863d6c01d8cf30d021c0413787068227219476681131ad23acc651803b143a400443841b1990228747828858822717bc1f4871b071e14ec38c83830a6a14bc11881130c1e3d6c41b85e9053a35ac7558f051901044e43387e510c61f8414081b10226341415682ce83630fa41c78719070614d41c4853904620abc3098a8d0102190c41b82471dc20a7411a81b70a19044e1c7838307120b140898681053a33fc75582ad11163202089c6f30e2e044c683873516f610ac38384e518e5044e38b82ad11162d3c5a3873508563222003c03f0e360e3c29d87190a6a0e2429787170462350c69983e90de6354c0d880071aaa179441b86431eb6343c2f6860b19f60b146ad8d57055a41d45a78b4710c610543f08b4b0d9a0962003c03f1a861bcc31d8687036208c438c871b007e350c1f4860b0b8209143798d5304220a0431088651a1e001c2fa8cfb055e04341518cb70226071a003cd591a663b346a985c907be14bc38a853909ce4004269800707ea2e145ab863d0d41084601f8d430de6354c1f48d330e361c6411885e90662170466785ed1b2106c6699803f1a861bcc6a985c90fc608c41088c9b05aa35541f98ecd10ca06c46ac85e90c8638ac67d41b18d3e06c216ac71b0e2a43ba108c04d049a17a47598d550fc606c66ac8d330a5e1c5429c84e709a62df459f8641170904c62e481970f063b342d38e30825318ac4c240ad80de011c297812b1f123a8434d403f82621f8c38d8717007e34cc0d88ccb06621e1469a85f3015a084464a8eb31a6e186c43387e51a1604a414488ad060e16b4109828105a20a8c241866f1a710a26685838307121c542034211807e342c3c2803f0362332c1988051026234cc090821105020a246b68d36842334ec69a85f3039a055a0d8c131007e34cc3f1871b0e2a08c40d88d371d66179432e8c950502342c1968d35024206960d282d48363054c098803f0fc61c6c38c87150e2e08c431d87851a6a17cc2e2861b10c606c44998b7916e2190459e868704221a947ba8d3d02ca33da108c52f0e2a14e42f4824509de173469d41b18f0a19820b2cf530fc20f84117872b1eb21b24366885d172218f45bf403f82621f8c38d87190462084401f85df02ca11543c78b7082cb00fc2ef81b102a604c4118816520521c6438a86c30dde1bf41748d5b1a42135443f416582a61c6c38c852f0a7213bc6ac871109b224dc3fa403f842206c401f815302621f8c297853902ca17a427784f90be6148476d8d588a433c3475d885689f3354c6b1845509b22df20b2c1b109f208442e7863b036200fc09887e3081e1c6c1c787190706354c22a8b71126a3d5421d880d1022011c439824d050241146b08f75053a14840b28cfc842306c40988231042235542f2832d1aa613e62f98d90865b1c6c38c832c842306c40a98131081e1c6c38c8231205208442f484d516e624dc27c432d8c4618ac49985c0842306c40a990290262103c1088615086e13545b942118362054c81481310fc6103c108881309b22dcc49b84370b5e1c6c38c82311d6617943fa8c9c8423054c1c1852f0176115c1088b7d15a613640af815b1ac62d5452c836d0ba506c62978539065a0cc427381b0902735ac7598ca48f1f24d43fa471189a62dca0d8c1b1065a04c41988d59081e134c5b984398c5610da203c3d316da2d9432082d487e700ec20341b1865a0cc421c845508ae06c42d78eb307e516be2ef871b0e3208c46b585af0b821804363c4831ad116be26989368b5302241fd878e87e719c41f8c483194506c622b84550b5e19845b983f107e61b1c3888c9d18d6018442b886b036216a2388ceb31a4a357c4418c808d8f14d41c4887d04351986098840f086d16be1988131081e1c5445683070bca16bc6b545d39a5224d438d871907120e3411885df0b82181c30183491a0635ec1918b5c887304c43f1893516e2103c38d8719046210dc2ef87f4865b04c43f1840f199e174c5b89029065a2df421c84d307ba335a2e9c45508ae16ee6698eb319150cb6098840f07061c541c6823120520cb42f485df206e335c2d7c4370b990cb6207871b0e3214d429c832d0a12336427b893b16ea13e688a85c0865b333c38d87190906335430485c11266096e3158f6e82631c6438a871709f217cc09885e9066240a436182e9061216bc2e4832d1e9636444318869199231bc3f08f531e36011c0c38cc30ba633641fc8cc500da097412d8f59063e0a8c27985bb19aa198c5098515170d174e2f98187198601c420783e10e361c6429a87170a721b1427b88450a1224ec5ba8b8b127233142598f75013a33540e086610d8e0d5a2d7c1310bd21c6438a833120521b0c1848383199634740ef82e909f217cc297820d0b5e34dc7d690108b5f0e0c1c48eb31d0e3252098c4f90be61e1420787190a5e1c5438b85390462139c05681311a76)) (q (ReplayFast.packedGroup 6 0x1f8c38d87190a5e14e4118801100ca046c69a8d6108aa182c2e085e91ac6139c269849d0a6a14bc2ca858d18b5046e08d8d390462001c2e28047093a1f8c0cf8cf70bea185c43387e51a16171403a83e9070614bc1168cb3052a00dc1518c9502423a4a0cfc2310e321c6c1f4860b0b8217a469d80070b8a01d4546810d063e342c6598117033e3e648208ce11a7a17c434784fb0a39067e003849d0fc6188443387e50511046e08d8075025d056e1e98b64825f08c432185e9151a184c77086cf0a6a14e47cc8e968237001c22a863b07d212743f1871b0e3214bc29c82310d0e182c2e085e90236340c27384d316f904b60968282823717d430585c50e361c5c30d88651d9a3c34000823d1e050196003849d0fc631e422a806481170a8c14a406588822dc201bc12b015e3e2404e802b02d20832008c63b0017197c8268007807e001c005863b002200dc0458d4500ca31fa045c6f3086a31ea01bc011007e00dc3c28d44807317b430086030c0e35246a68cf90c5a1a3c117885c806f1bcc00880371ac234d401a80070016173c1f4838f071208c46888875193a013401c808b055e184c54680810c8608d4770831f0bd204fc27981b71ac6339c02e819f20a240aa045cd231a22358467e85f9055a079c423403980221bcc68880371ac234d40cb811b1ac633f402f89d707f61f3201bc0110de634d4003800b07d21c6c38c852f0e2a14e4118860b0b8217a433d8d6309ce359c269871f17090046003800b007e1c6c1c183890e2a1c5c2e28039006e34c469c80650c1619ec63c80110cde350425782a3115e044c1ea811b19ed00de01c8007011600fc2978539006e04bc6a4862110ca3b3450e8ccd0662352c27384d316e60e0c1c487150e2e19ec2578b211aa104be38d871904620fa40328c830c16170400885e9025d00de0cb803700ca320c008812f895e19ec6448c850a5e1c5438b8539045500de00585c5007e31ec01b8ecd10ca185c2f8820110323532045c0390c2a001c005803f0106022c6a4812f032e352c29787150a7210f427384d3189a1c7c33d8d50825f00fc6a480830c2a0e0c1c4843d0cf60f545b1408b8072001c00585c50116065c0978d7502b634042fa8f0482b72a3419c8d770be23c12097c71b0e2e182c33782a302361394089c05f1e05022e1f48039000e1c6c38c8231011617b42e085e9025e3bd476681130c4104be01a86908117002c045812d9d9a06c2045c00b0b8a022c30d811390d63f8481585a103dd022e1f4871b0e3208c468a860b205617042f48d168073001c00585c50bde00e4089812f02b6342c63a8d09006a072430d8ecd10d63f847828a1d0116345c11885e9066204b20f7cd1d1a5228741988cc8839317bc0d8c5c51c61056e097811302b5065e38c87150bd20cc45a9415b98ea046c0e48cf2825f00fc6864113807e019468640c5808e14d41c48fdd0e260282032c535071206c201cc007001618ec0628039008e01d421590d3025e1eac032841d049900e600380c507d217bc005865f0b8a0e3c1c48231022631e430d886310d221ac3f085a51dfe3f840ad8cf7055e184c54680810c86046c18f8ee10bd234742798d3b1092079c66580391fea014464a8ce1028e08d20adc2ad1115046e29a85390c262a340408f99067214347704113800e03142f7800b0b8a18ec43a811b022631ac8348c851d7a0f7c2f784d320020ad40008c870bf641fc63941138b8a21d432f863b0e2a1c5c01a907510ca219c4358ecd0fca3f847a78113071e0e0c14e824b194a065c64583070425046e003800b0b8a21d4062907510ca218c4358ecd0fc23f840ad811b18d6324c01a84891e9e32340f782a3055a0abc64741ef80fe00d42f7800b0c7608c44458c8f0c262a3432183f91dc20c7c2f4881d09e61cf4652415ba0ea219c3f288651d9a001c06285ef0016171429787150a720fd4894888f02aa31bc19884e7170a1904167411ba0ea2194766811b143a134c63783311909055615182ad055e31ca08dc7170e2a001c005907510ce1f944328ecd006a3d3c32f80c510d63f84089c1130246046a096c6431989046e4ed89dd0c82198c1684113871e0e24083812d1ef20224164805b055e32ba062c5ef0016171401f8d3110ea325c83a886510d63b347f080c518f600d408d8113020e04b4044805b1969046e8348f051a95044e1c1838907a6048c4e740c5807e34c401b80c5143a0cc466640c59a620e0c1c4852f0a72352c27383d309a62d9a01bc03f1a6214bc29c83dd1a96065c66684e703dd002e01f80371a62351c7598c970cfe351468686751a92002c63d815505021794023824f07060e2438a871720ea219c3f282b1196a01bc0978681219e02746a884af06d222ba005ceb3192e19fc6a28d0d0236002c83a86751a9100b67b68f78801717247598c97007621944358ecd0f363f8401690210072022414084c90382002c02e80c519c607f40ad9067199900de38d871904620fa437981131a6a357c75985e5193a190c2e08d11007633f42f6860b1ac20ab41228c7f008e01d421590d3006e093a122c11b00be1e8c7bc411387d21c6c38c852f0e2a1c5c29c82310226182c2e085e50bd219ec69b8d6b1ae60044257822b89ce134c5c28b870e922e0a008cffd002108464509000836310ac1a190d28227) (ReplayFast.packedGroup 6 0x14ec29a852f04623d6c305802d00aa01946848d27007233d2032c065034a33ca032c05f1fb2346442a8d76807f00046ff82810522351c6898cff0c16017c42a8d68801300fc005806100020a44004871b07ce1c642f58f750c0e001c00884831ad23acc15e8ca2807f1c6c00083e70e3217ac056800980020a44004840f000e12746ff803f0c02357c32b843f015100fe00380011bfe120c6b48d610c56195c0544009801200fc00380610332002c044802f07e23acc363400b800e049c08e8d131d663242004c615000e00041488609001601840048cff19e63acc09380550f510026000806105221824207800700b601946898d191d663f646488d09023a39840044065824e06647bc405b8c2a00042f5803100aa3acc0028cd31fb222b46924055800217ac0178419115a00b2005c0010522182432f83e1000e17b470382e91bfe0a042f5870b190231a463a8c73190e3acc117806d18d63f640908c77061222b46428c6f0d1e17542e3835b10ca218c1528f8510be3d4c35386a91eb2152c26784fd08fe18bc3cc4007893a0004148863b0016020c02a800718f600046ff863b071e0e0c14e83e70bd60a44005808300aa31fc2e28065015e17b438a8717081e031c639805b02c6182430d82a3190e218c407816518e203747b440c78016015400085eb07ce1c6c38c80ad9eea00fa032cc7518fe1c6c38c8c6d045a31cc3098f7500ca31ea02ac083000237fc31d838f07060a7414880c7015a183402a810b196a35146868cf90b8a08b2085c0ad000237fc31d838f07060a7402a82910c12183404185ed090a32bc65f8cb900da171430d80c588fa218a056c0011bfe18ec1c78383053a02b403280558002381c02a83e7071a14e411880c4815b00046ff863b071e0e0c14e80c7015a3522063c0011bfe109c86980dd015102b631d80011bfe0e3c1c1829d000202b42138e0700aa0f9c1c685390462121c65a80c580de04ac057809d1e32003c7c68150815b00046ff80a901ba0312041c0011bfe18ec1c78383053a002c1488e070de6180402d84331d3a0d6406e80a702fa1f7a032c4850e99016e63d803f8906320a01bcf271c0d002e31d800a805b32746478ca721fa324a005c49d00020a4400580010522188c0008dff071e0e0c14e8083093a0a4429a8389087e1a1c054866b005900d645684ea805b03747e0401189063582005c6f3000f182c3434001800e1274000808300221bcc336800b00221bcc0008007005a171401a8d0b19ee017c08985fb05460a5469c4035800e002c00080110de600b43228ecd10ca08a2016cd351a2233f401a85cf08aa049c0168f54801700443798001000e00dc69b8d5f006a17240058cff1a2600ee2fa81270a49002e01b82310e321c6c00883e9001635a430585c10bd235ac0008d37006a001c0868d131976049c02d85a8801700dc00886f3001500de01b80110de60fa40008007093a1f8c38c82311d66179416a88370c86182c01d8457193a328c6488c8f0b923b2a01dc2310022179432186f3000234d40cf8d0b19ee017c3bc4039855a091201bc001010600443798007093a1104003849d0fc62dc2008c0010106001c24e87e3007e34c4008843b006e351c7598c9708ae2dc201bc03f1a620044003849d0002020c21d87e308aa2dc2008c001007e34c401a8007093a1f8c11885df0022351c2e784551eaa204443980390502411401b8d48807300fc69880070022351c22a8001006a173c7aa880d0fc2177c1ef871b0e3208c40ee81430036170430186070072353467c8d4b20860c2468f4001800e12743f1803f071e0e0c11880010bbe1bcc6988c7b008e058484580111a8e0a7422a80371a9202b406340378e361c6430081290b81004601f86f31a62177c003849d0fc61c6c38c871704623acc3388c970cfa352422b8d5102521704301862518963532000c03f000231ec003803f1a62351401d8d4708aa011c24e87e3070614bc1188d0d0022325c0328cf9101624d465a806f006d031e2438cb480cb00fc0038d311a8a00ec6a38455093a1f8c1c1838902b6001c01f8d310076351c0cb88191a9635342f8812c8023172443a810b002235240868cb4807700fc69885c9000e12743f18eb305aa325c68682810076115c44288111d9a1e7443280c7196a004408690731a910046100819a8003001c00880650002320463c8eb3036231ac2f7819a80030fa4003849d0fc61c6c38c83830a5e08c402380750002067c08d81b11ad2182c2e085e91ad6134c0978ca1006e32ec6898117101633fc15782a30262092414081c682630ba40988cd3060e414c5b3412f8002067c0d885c9000e2214766886500ea185c2fa812f19fd06c61f480070e361c641188eb30bca17042f6860b0336328a0cfc3e90e361c641188d371a72179430585c08003001c24e87e30462000469b8eb30bca0b5464a86431a160a0467b8121055a071a000c5ef000e172430b88651d9a221450e800110260cc42dd40018bde001c2e4861710ca3b344428075008e0fa424e87e304624004000819f1d6617943218c911de6323a0cfc3830a5e328401b84871975046e297853920520cc4273406580220fa4003849d0fc61c6c1c78719071208c46af8d351d66179464e86430b82344422b8cfd0c16358416282ad169100461f48007093a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58e1d8874282c312b4050c5630141056e32a8f3a82af0f44165415581b611d20a1c769026319546f9412f8eea0bd2096c3e707da158487c412987ce0fb485b412787a238d2092c09b0875048e2b28e0082430dbc0fc411f9e5e04761e88f6a823716048654117824216f42d98117124a047c32e89090c82385a08bc1210036009c08e811b01de088c08b8dac8243265448c822311e5047e08e90931221047608e909312f50476111909311d5046e4a8801b004e265407780c31b590466315868c822f030c46f411591de2454111898c8227224c410410d88b61364102410b8a2a25e2063c25b12d900fe04e897b12da0fa41f382250446230c01f88ea81430fac1f38e0e813b0284315809c814302847c580a1013a1a0c79f40a18aae26142ad8559132214a404e85b30046006c01387c90eda231c074859b0cfe0284063864112960a6c12783a9028a0a741c38f6a818f031c08c81231ba1031e6c9811f1b1d02763b6859b095e25b404e886c815b111487f409d9f2a0fa4011801b07ce02b421e84b106de0272056c36f096a231c47787710442025c48a40a787861f9a044c3c1112d021e1e68e34810714a4106406587462aba02dc02900360f9c1f6805b031501863a4894480b7139c2b0818480ab0fa41f3803f8c56026c21e403b8dda142201cc3a11c5900de1f483e7096610e201ac3d10eba00c61d083d8805f1ee42a4402d86460ab412c401183da3a8a005c3a5069d00262ad8f3e800f077c1ab400580824082000c2310e321c6c00083e71bfe17ac703829105d20014004800b1a420044264835904fe343c3c28d53000e0f9c38d853b0a6a14bc67d802d0a223d6c63e81e31ab500b667d8d43057e27fc3bc8d5b0c12355a008c009000a002c6908001052217b470382e90a6a0e241c685390022354c37986030c0e350c6ad850906920afc0e9881f10fe33940f38ccf05e631f2008c009000a002c6908001052200441988ccf03be00b46ab860b0c1a18246a182bf103e356a016c009002218540008e071bfe197c35e861f04fd0046004800500020a442f68d5902ae001400480010522381c1748d590b8e00446ab88651f0a1aa43478d5b0c1e18446a18cfb1d1a343a005c0050012000470382e9052217ac6ff852f0a720c244568d5909d6333c13f84d70016354c2e3861f0023182c30686091a860afc0088d5a8017000470383090bd622b4297853909d60d643138290801300240008e0700161af4016400b8002002c2f588ad0a5e14e4275802e80170004005802f86b200b6253827e801700041488e0705d213240048431085e108c0058c771a4634a468f85c700c2004469586090c22349c67a87791a11002e0008291001618443048009085e10c4016848f18fd00b6000800908620a4400586110c12108c7038383071a0c5c0be802d0c42218c3f0802f19f235247348d0c805f0e3c1c482c5000200bc68a8cf309220494658402f80020a442f6886300c221ac7f081d1005e34048368522805f1c5c0f384e0805b31ec63a8c8318e601b43bc400b800200242178036801300041c185eb1bfe0e3c2358086800b00240058615000a0004703802d0d7a1c241488609093a37fc30f876f0eda2dac24f8b64805b0024002800b0c2a00dc0004009800a002400085eb0a5e14e41ee8034800b002c30a80011bfe17ac1f3871b0e320d6413f8005000f3dd47e84005800209fc1ac800b0c2a37fc7e880010bd60a44304827f001618540038dff005a00140188331115a1c12016c0010bd6002428882910c1209fc0058615000e17b46ff838f070600b41ee87070df21db44ea84a31705001600085eb0012144413f80071bfe135c01783dd0cae351c6928cff13fe0012018c65719a500b6016802f8cae35aa016c5c70c2e195c4318d4719fe00147a9806d203d0046347901f1f0e1aa2005c009000e00042f58dff0a5e14e401684331abe002c1ee88ad09d6195c13f400b8012000401684330016351414885eb07ce1c6c38c8d23006233f47ba8010805b00240008e071bfe02a41ac802f071e0e0c01c817d005900e61c1838d0d7a0c5a018c9ff090635943048d60805f00041ac80a9001217ac29c83dd115a401a016c6f9014d002e00083ef084e1bfa004c007000217ac004802d115a00bc005848b00020a442f68d471a8a333475986010c0e00c464b8d0d1a9200e467c400b805e00042f5802d115a381c1848009000e0a442f68dff05020f9c38d8719007e351c6a58ccd1d66171c0188c970016343401d861919f2219c4358f750fca3f846a482d1056204541518cb519c60cdc133403f846200042f58643005e00fc2148cf2807f000401782310bd6190c005853507ce14bc38d853b1eb6001c02f805b0f5100be0008009000e37fc1408291190231ec75986f30c1631ac63a8c7f190604840aa81c6805b002400082910bd60f9c38d853b0a6a0e24297838d046200b463d8c770c863d6c3058c730692321c19186e8805b00240008dff05020a442f583e70e361c64005802d0c0e184c7ba8d451a1a35240e68780805b002c00480011bfe0a04148802d091635146868cf90c02017c42a8d48805b002c004800700020a442f6803f1d6600b464b8d0d1a3e33e4017824500be3f641568d4d0c123522016c6150016000414885ed1bfe0a042f583e70e36) (ReplayFast.packedGroup 6 0x346c1c1838907aa0e3401687d10f7a001c1508d83069217f41918707001a1c6c38c884f0c0a13cc368868f1b02176c4b185c0800f34b468d802d0fa61fe43e88f1b04a60e0c1c483d5071e3544003814b1af20b14236400784a634b40008cf10a6a0e241c685391b060d24284832305e633741768006829701b42ff81cb0117182438c871708de1baa016c71b0e2e00b46a8806d0212275c04782a31af20a9c6c1402d8542360c2fe8323005a09640458d78824b0e241c686c506922d6a08dcd411ae60004678838f0a760e0c2978cab053e11ec14590d481af052c754837d0419033600680cd01ad042e00680d310ed00de8718036813b00342f28e7e806f30e461f85171549003601b800c803703fc71c400d8036003409283e707da02744a08e1512ea046c085401b801a2444109801a824b006c01b800d21ed047e1d886551e81045644f84e281eb03fc1e68ee681d716040cf40e7873e0812050c63b109900363b790930019004625980a0801b00340308797013a25040f78010818f1d24402400d813a00342598061018d008e3b79112801b008c006862b0ede1a2a050c62b0d15008e04e89410142008c1f583e701ce231c11289150aca0e9423a876f044e4094106834f07863e7c0f588ee81cf027447d80c78f2e0452050c9330c5600342de85b30d161a1c3b4865c80c31dbc04b405b877a198c07a84d080ab35cc1438d1a807f3ad440240298eda1662013c001052d0036006801b813a2502006c03f018e1dbc3a5811f0b7a16dc006866e802322d411288d6801b0f0c00880a1001a16f42d9905f0052006c33987c50cb9006e013801b01d23b0c0f781de80530f0c050800d0052006c01383a5012e0674339805501d63dfc82b85290a5e158410e818b05760bea02ac3c30b66006c100827505320be4127401180b6047c2de85b70e920154073801080ab047c02a4011823e018400840e7a0be19ba050c0a1007e04941e680e70b02096c0ee412d8ede002a094c3c31da9045e801909c8143047c2de85b70cde03fc2db85bd023e19bc01f800d027204ec011801b004e0f340738e391c6e085c294904705e60e0413a888880b7047c4a2403f814200fc08d90c30d2500fe050805b12f200fc28a8911025a25d2050c05b074219ec08f85bd0b6e0d3c337405b814219d433d800d00b61d2c0aa811f130615c4387895b12e216cc2df83e7039225fc08b81290d8625d441086a311363a147398d7d08a6132c3be41179222084c25981cc80b7028433d800d023e197c0b081c9022e240447589050ae2016c39c83bb042a239a02dc8e307320f9c451889310421c8447b869f00b613b208bc00d02c2028433d85850052006c11381d90d26025c0c2811682c319d433d887b0fda058446b851b1239058633d811f0b7a16dc33782230b3e23aa050c6750cf6047c050822b02ab21ec0aa84b312d905561098910824b047c2de85b70cdd028608f85bd0b6e19bc82f811f0cf616f42db874b002219bc1e08ed9024a01861118924801b00343a380a10cea01844a1887b02c1018608f8060824b1d2411189288143049408f80a1001a08ac3a38155124a1d2c111801082ab047c030800c824b047c050800d045601563a385bd0b6e002c337401192021d24482400d802211441f483eb07ce01540e88565024a0b7c23a86731cde39d473c85f302aa3acc006412580aa047c2de85b70cf6129c337800b12d9015602a822504460494256867b04261d2c45a4125836219dc1f38055044a088c1f488bb1266049446d41b180aa0044732811f044a06c43468e7d1c8214bc22883e71cde080c00682871d89080e1f48e750b7a16dc011801b1c12397c03685ff047a39320d8c5bd0b6e0fa41f386730cea19c47378e751cca39e42f98f4b10ce1f9411e82d282ab1724020820280ab0fa41f3815500aa19c421b891482ab12b433d81ef11ae1d2c488405587d60f9c239847700aa03740f788d702aa244202ac529023e16f42db81b120b9004608f85bd0b6e0fac1f3849d002211cc16f84770a5201540d8c66f033f03fc3fd40e781fe087202ac01b004e039c02a88b90446084c45a815587461e9202ac2250361004602a86710ce6127408f85bd0b6e0fa401483e7033e055433780ff079a245421d8911042e029c008422b93061d244bf419f80aa06c43398097033d0156339863b093a028408f865f0b2208ac7528589044a088c448889f00aa234c10988b50e720f6c1dd8363117d0156339849d0446047c2de85b7005219bc07f83cd043a085c09d858100aa00461ed834f00220e0419b82c28457047c2de85b700460894111897f119e24041e183db06c60f64337838101fe411a114c0bb027105561f583e702a9084e11288c2840300041c78383053105562b2815483df089c87941e381fe3b8a0efc8b5120223cc7b188de83bb23bc28c898a83a70f143ac88fc83a30fac1f386790ce20b7a0c1c75502ad05860b086390d6504b60c1812c839b1d2c4b6411f823e00de01b8932823f009c08f41c98a8a150c4cc41c786de423a0dbc3a5155d06c625188b8834b1bdc346419f8946230a02ac8eb094625b402a88c283370f240d487be83331af47ae412982ee04a208fc583023d065e32a8e0c82fb194c706411b87d20fb408d415b8ace0ecc43d88b102b505961d886550841)) (q (ReplayFast.packedGroup 6 0x138a11ac7b705fd08ce2538f64845f1dbc397874b045e0e9449e88d90446241a118c4ad027908be7e18930845b15f4187422b8e8e3cfa004c76d001107be36681ee842b1d8c2ac8f3e8427142428586c503221f72108c71507663aba101c749038507be16b909683db1b64369806d222d07ae32381eb098e14a42998ecf0702119a0f5c37d070e3b3c296846683cf027c1e5408b8592022c16140e9803a005407441998786447a054c19901520c620f0c3cd1f69077e1e680ff042d04762c1811c801b0f3400641dd817614120e4c7570391076e003882083b3087480e809083af13140da850c813b09d404e41d184ea3b9c04ec2c31d5a027414b41cf86da07d20e6c4eb1d06139a0e5c57d100100362be8fb5001a086a0e4c55b1ae1026604c809300550716057804b001906e610e81b186fa083a0d6c5590afa0ecc10681d51c963ed410d80af0019068e34a84dd0d8506761bd911706fe0df4780873f0cd201b20cac1a3035a03320a0c6330166113a006c00d0281061e006911c830b00348904161801a43c20aac00d046d052e00690c0824b00347c6411b801a3eda08ac00d0d59044600681b8801f0034007410f801a428a084c00d214d032e0068f90818b00346dc409f801a1b92048c00d1e71023e0068f108117003473f4085801a20da040c00d0ccd01e600686d680ef00347244073801a3ba2036c00d1c7901ae006864880d30034775405f801a044202ec00d01950166006830480ab00347c14041801a1ac2019c00d0b8100ae006802a805b3bdc2da844e80432a7450582211621001e08a8890800b2b940108d67000a3544003802d0dee13dc6c1402d8042359c0028d51000e2dd40168d790bee00cc41181c50082341c03689d71a35010629a853903ae142a019cf590826341c03581d719d900b600680211ace1c6c38c8601126218a42e04021800a354429a8539005a00846bc80051aa2001c2f9800119e2172c378861d1b0221944318f091ea609040c3849119ba33b466081eb028e0cec03b877b037e341c27988191d023222010c0051aa217cc00387190e2e0084683860d00660ce440c86f10dd632246c084f31d0240248354033800a354429a8539005b360c284802c8043000467885cb00da00846c180c51cf50086036800119e217cc2e58f2304ba218c18f8f53011500160108d830a6a0e241c68539000a33b428684fb10a6341c1a883271825001601980211b06001442d8d66800b00046788d410bae010400387190e2a17c41088d911e96360466e88650616051c0f58ecd0fe2001402584c9216a046a019c0210066184c3028055000233c46b385cb1a0e360c73d805f10ca218c6448f090fc2017202acd831ace341c67684fb064e3c7403c8700806700846c1800119e214d429c80591ace172c73d88630fc200cc676850d1fe6214c68340338042360c02c8d67000233c42e58e7b10c61f844328f0900ba3224019880900be341c11986430bc6015202fc00119e2360c6b385cb1cf600cc4358fe100be206a02ec07f000e000467880491f3207b4683809f1a36223415c8cc1025632aa02cc71b0e32177476b8ef6804314d41c490d8800f00046788d2d000e32240398d670b96008402c8d51054233b402e8efd0dc6341a02cc00100d233c2010c00119e201cc6b385cb00b2008469680071912360c2f880811ffa35447838fbd0382073c0ed886319da33747a981470b463a02040cd831a5a049468340798fee3372039c0730e0600340398d83000e322469681e7000233c4019871b0e32176c03c85c1088e181c6a881951a0d01e60398d831a5a01641198d070646259a039c00d1a5a0004678871b0e320e0c1c686030c521bbc2e08d81062a0bbc4ae405980f201640398d5110a60e241c68e9105421c1a03cc059046601cc6a886431a5a00046788007191200cc2ed85dd1b02350442587c71e1640aa039c00d00b208cc696800119e21c6c1c7871907060e340398d670c0e17042ed85d921ce36046b98d1b05320bbc1438b9a80e700046788007191234b4034c1e11e0d016618f8d2d000233c40038c8907120e346838349068e0a8403440219a5a0004678800719120e241c68021063e0164683834700fe01a66a8872b00e61f4a02cc535071201e410e40219a5a001c64485350a720084040807d1aa233b40e780591b06144c19284ff182501660408d5119120004678871b0e32184476b86291e0e359a010c00d00b20084696871b0a7614d42978d0700d2360c0428d5100fe3d6c67686290e12179c1908d670f5a3502042c0691b06341c696871b0e2e17fc04287d3021202441518ced00ee330415982a71af10216696800119e2001c64480739fc239c2034cd0700b234b4003808f0fa61fe4039807f00d23542039cd2d000233c40038c890066341c02c808f0fa61fe47f08ced039e02140348d5100f633040878d1a80d33ffc64440079a5a0e3c1c4838d1a36001c037807300e233041618d0719da0d1c15583211791001e0038d071ffa14d429c82cd00d20fe428440699aa20b341a28d83005b13dc5ba40079a5a001c676802d1f023542016c00d19da01a4696832107120e3412983470e361c64016860f029618a44b385c082971c6c6b387090f5a24b440a8d40805b33b41298d2d0a6a14e46c1850d09f60d32003c2531a5a) (ReplayFast.packedGroup 6 0xf8c07080d1080e23d447488ed11ba0e9474a834507fa0e747c780690a62449402d869f11c21c841c6889100fe34bc1a1440781a203842b2800f080e261c1698e9506de05a404c81f6880f0c04744817712d60df480987d687eb0fd445988c507fa3a248548e1b1c2a0df406885310982407401544019e260df406d834d11ea23b419d84a920ca3d121a6c12301b615941a643fb80c225da1fcc3df07ca0f8c22e87ef11320dd439143f59196145446442d392ee14544b941a383460b4c1f8ce8906fa38d2169c1a30e9215c41698f43035638d471b82bf06fa0edc1e681cf07ea01ec08280af041e14ac1f88fca87eb1d242b8850f07e31b1439b88a3112620844ac43e7815e07cc3ff804300550afe1f882be85a7068c3cb897283470fcc0d1851b0e920f8c0de89690776089c2c689731192029c07580f305a6255a0d1c3e70e3a25ac059c581090212f42b083f51d1e0834274820b0d720df41c184010346086c059807687eb160425e817103020e2472c80770056105c17a43898b0212f42b08219043a06e403b838920ed0c26320830887e7018447442bf835638d471b82bf070a0df407e820d218a042a1f5c581074e08641f581b887e305cc0b483a71c6d04de256813687df3d0c4be43ed8b02029c1e18eb91c0a071410d43eb819201da1f4c3e107c615bc24941cf835605d40e743e78b020d120b7c4c5036a05bc72b42f9916e243c17c89210ae20f841f185810786087407580f31216198c271883509350f761f083e30ade12521eac5411236150c48b85452236248a1e9ce891c360dfc1be80d301923f6c1d3800f042d06c61d381b0869b42a40b4820f06fa0e9c10b81b9034e0d3400743a781fa0e9a1e5ce3906ba0e9e07c802a871f05dc74490a91c360dfc0688fdb001e00ac1be87ff042d0e361e680cb042d061e068818702390da6007901a86c70d741e48561042e08740d9853302160b441a8435d81fa38a21adc3a50d2d0d662c1834486af243c454892286a301a482d434d8a660b4219dc0fd06750d2617c893e868b0e941e181d8867b406c75c8e05038a3b8a17cc2f91f8626241a2833d1f86145c3c988ec868f12ac79643459f8625aa1a1c3e507c61c3c2ba877e867b0cf41168fc3130d0cf64b983378aaa0cda184c3df07c6153c403880485f315e417c855b1bf10be67e1896b06120d0c2bc833d05f20d140fd8221068e02fc38783df07ca0f8c2bb87730f32166c3f7849d08bd0d1e7a188f0868b3f0c489430986860d141408f4306110d1648789810442049c474434386861f2446043439f8623143b88790868315643b5859685f314fc2cb82f90ed6243c2a8896e85f30be44918551132d0c261848926867b15e4124433b81f201a4091433980e600ac20284e8866f1db479f43198e1e0f941f18318801b0ebc77880cf041a037c006431d9f96142c36f831c866320e41e8901b1ece092a196ceb921f6045a193c70f07ca0f8c2ba842506690c9604d81ab1f961bd40fb43238ab60ebc77881c504190c862008e448633138c2bb8424862f1a7c391863b0fb10c563b987c4861715f42ad85988613088448143078b3a117a182c3e507c21b3428042fb813607ca0a9c15303f10be62a9854f122d0bd62c087a085df0e847bb404d84ea0dfc17182991d5a013401542ed87c60f943bb42df8c56129c22042d58766159c72142d38cc61342168c10b1cba02e2167c57d0222086a06bc0d70a790b361d990e885730b5c428412b8256403a117c22f05710abe11782ae833b08bc0ce41d1845e0742137c22f04dd071611781c483cf08bc0f34099845e02620cac22f03290036117800c83b308bc0ec410b845e042a066c22f0199061e1178186830b08bc0c24161845e05820a5c22f029504961178124823708bc08d4115845e0452088c22f0221003e117800e821f08bc0874109845e0422065c22f0195031611780c4813f08bc04f418f845e063a048c22f0121023e117808e810b08bc0424081845e020203cc22f00f101de117807680e708bc039406d845e01b2035c22f00d501a6117806880bb08bc02e4059845e0162020c22f008100ce1178032805708bc01542c5846614dc3eb42bf8412082c1be8529043508be117892e857b0eac789424b8afa092c7b540298afa12ac01442bb879a093215cc56100d23a3a15ac68b0c621a320aac24302a90ace1a0833d07210ac687d909c8107020c10d42af8abe1ad43b091170c9a191c232870106fe188c25f8032855b18a484242ab8a9e111429342a789563eca11cc3b321e906c610c82170a5206c200cc019002a06fa023c04704710a963a48aa685430a6c0f6ce0708ed07461e382750586098438a83b103a2423402e41d187621c541e382751e5207420cec74f03da1ad40ce4295878e0e2c172808a852312b489342338aba08ca108c355212900060008e0883d71d440f541d78b02075a0d6c211035905062348140851740747af418f8e2a063a144c57506b905861d58160850f0db485940c58eaa0312141c6b51c390a061e28759059509be80c80591dc5099e7e08e1a84bb0ec432d869c84b71dcc04b42598ee6424a127c0dd1d4d093638a909a82631da488c83a70ace04c47bf424b8af61d6a124c76d0b25057616b815c848b15c439c422f878608ba120c2731ead08f685082379146))) (q (q (ReplayFast.packedGroup 6 0xc12199c22715450c8e1e68275075e0c24041838d0196003c811821c810706840b48082805300a45b4417b82f607d218ac38d0a6205a47294309875e0cfa011c36f004500a63cb8029188200a45628347064e088412d8b3481831c64794400d8ab60032027c4e3166d00e602785aa80530d1c0148aa306320c8c0148aa3068e2ae41848a47078200e4547857d061e0c54060432380522a8c1a38319064e29f455c83c3062a0a3453840c194e2227455f402980520304191433187820e8c13a83330b7103061938221068e0c641938b27088a12843b9857d07861f14574828d01822be4392834f07422c0c35182b716590c8e014832704422c5a0eac44308f100a61a3855b064e15f412d81d5079a072c0f0821b02020c8c0b08bad17de00a43a3830b093a12ac15b8c2f186e030422286a30e4900a612d855b1ec600a461741d5868e096c1938bd503aa1d1c18584af1849075612d81d5175a20ec61787fd0386310a0eac25b075e03940ea8c2f06620da46214347868e30fc1a3831715450dd60658eec86e73f5444081be868f0d1c1b9806116650dce5618221064d0da624b883509c50d1e1938317044a01845234317844e0c9a167c3170e4107562ad81d5041a012c1674327864e2842167c3c9059e02bc7da4327868e096c1a3819914660da41b989c713fa27941a3857d061e28ac44e832686e70f0c1a383a10b150da612c834684db09b44264359810a01321a3c34714210d5e331849f0a3d0d1e518834700c2271a1a4c56702850d1e3b782230e9626da1a1c74702c501ae035868c864f289418cc557068d05360a6831881a338140b48eb91c960e34068800e863301f40df43098ee6002a182c1710fad0be62ae80cd080a393a11dc60f05f1074e3b79092838b1af4827404f809e0d24112822303a623044598f211e862334465856d04761d6480d85030322071211dc04f03f60f8c1f283490a8e08940e988c1044622cc79088cd0e1a3d0c465856d0f321e1c18488d1064e22f471c80f30b1a0f720e9c04f06920c242a381fb0686074c4c0823b0632255211dc3e507c60d240278e47107e15c411188e903be03ac00d819112ee0c144b241d38686013c1a482230612151c0fd81d304761d94790859f12060c64470423b8f2e23fa0e9c343009e0d2411183090a8e07f40fd83e507c61c343cb89030ae2391c18c877d107e238444d819f03be03ac20485310a52064447c869f060a074c472823b0399071636281c486870d242b7804f0612151c0fd83e507c20f8c77180f30eaa03c4281865f0db2126c3c3879902ae0be46a743218abe010420f43098b1e0d2217ccee11e6e01ec1bb42f5855e193432382ed8dbe1b5401942df86ca3e9a10fc74f02ad081e3198ece83d719940f541c5809e154c38681fb07ca0f841f18840809f013c1a44181840e06041c481c5012201ec17a41878b0201dc10f404f809e0f542c7818685a71af437341c787fa0b7a0c3c04f121e013c0e389270e1e16342b7818705a6224c17683730786244c6fb91231f9a248a169c04f114620c427183dd07d2242c079865f07820b241c0872e838f013c48781c7030d0b2e31584b30881061e02788d50a32247c0c389270502243a0c3c04f11aa146448f818705f2013c11388d4830f013c28d891b0e920d5a027c04f030e0c8416581d307da0c220e9c2d30a36074a169c8f50a322672165c04f030e0c841658f2105a50b2e0278187064238140b48e4b1d7206ac71b80af005601ec0d7886f05950c864cf851b0a2a23fc1f789a2861325cc28d88e8859721ec1ef83e11d7211c42c78e6c83470344070802a830f013c14181871346146447f830112f9061e059898e813315840dd807700d20c82027c1a3009e02640c382cb0a3614644d0828113390b2e48188f50502074e28a88f8830f02640c3890311ea14540c188f8830f146c4b940998e3a061c04c81b71205026628c83590131061e38e88e90a3225ac05989768133264c05989a4809f068c02780990602386c4c0896f21523cc40c3404f8b1a163c2c385450e1a0f7c1f283e308a20c241fc863b07e60dd4027877f104a117c05d8e1b1ade09fc0e9875507f61454410895f128e0b2c1d78fec809f0dd42c3858f0b1a0fcc2a283f90c760c2422883f50802101c2c78343009e033c1b44401929a254c28a8127129d0fd6777830112910dd62c3858f0b1a0fcc2a2870d07be0f941f184010176117c41287ef0efe0dd4390869f1da60fd4203c9a10a2a20844d281cf12c110062c3858f0b1a0fcc2a283091c3635bc0e983fb0a2a2084093895e87f7386c4a6806512e509be1e8826e87e715141fc863b0612114438683df07ca0f8c44888990efe1fbc22f80bb1c3635bc0e9834307e50fd61ef83f38eaa34fa1a1ce1b04fe0d0a0e9c9a112c2074c4a943439ade0fcc1a141d3875e24ac0e943f38a2a0f4471a895f0eaa031435185e71af90d0e70d894d075e0a7c80d820904ee05cc00741d387be0f943518821107a136a04cc1d3024e074c4cd89810aca42a47638e9501a2264c0b4809906de384401541d385a6074c4d285151341068e0d183fb06860fcc28a87490b1a1e5c4b9896f1dde0c244a443f38a320fca1a1c3fb0a2a14641a18ec71ca225cc0bb88e886870fec28c851508020fd42c680e50aca1d242a283df07c2) (ReplayFast.packedGroup 6 0x55a01dc141153e088c01d8b1282ff2a741118b108283127c0024119893e2a7a087cc3d0e9230ea06bc2f5222d02e6259811880b701dc10d403b837a160438a80d6807310b487d818a805b017409c4005807205040de80b90e8e043c08d805b030600140eb817f030100163a38581097a158405980050a7a06ec07c80fd005a00ec11741bb8ac216041c480d3037105fe0de834702fe16041ab80f3043206d40dd9111021612cc09c41d7980630cc0abcbeb02ba30b202dc18300b502e60de80390282055c02d82270172300c50681451866046c5f5815d185a02cc61040b9828200e40ab805b044e06f40c083470b1e02e40eb83ee817306f40ab8181068e079405980b9179d07960de8347017205fe28d8bd2817311142c0866309a202e407980d3019205fa05cc581088a198c26880f3043a086405c837d00ee08240d8c0450265060611381bd142e3034624811b0b1e2fd40ae8c3d016630aa08dc58102de046c06980c9074e05fe03b8218823716040b7817f036201dc1d380b880b706f42c08a9f14f22a545538aa9077211142b787490cc61ce402d8357114626cc0798893043a0864402837d036a06ec535810b03020ccc1048aa1023620845434039830606f42c090cd02824324279821f04462c745898af1121a2c1458d84450ade1c3c1de86630e921ce426888a3114a229c07988930fe61e1c10c84930322103c0f2851b162a12f428482130d8a0dc41bc82db05b20cac39187770976095431e863f0071087e0de8581153e29e454a8aa7155228fc1dc874909c60d5c45180f31126087410c88051d4a0df41c381b5037629ac31d805d0539050638a8581037a087c06bc5671d72392c13f810f01920fac03b80d7098a050411c86ed0a1909fe75c83b30ace0d64216837b00c60ac210fc1bd0b02087c38a827f04462c745898af1088a15bc1a38663053e1d1c2718357114e03cc3c3821d09260df4207851b162a12f42af8f410a1214f472d863305d90a7e14f83f38a362c5214fc58107e509fe0de8581043e2a7c53c8a95155228fc1dc84450b1e138c1ab88a301e61f54723821d06fa0e1c3b08a9f0a8628fc1bd8aa10996133440187c10176030c31d8a6b1e4a0a7c0c4827f1c250fce1bd84bd0abe1b0435a837d039a086a11ac39b03f60b5c11a417f875605fc10443598b021c5443d85671d72392c0a080d707d5043e1f9835901e61d1c4f68a0107721d5408743f386b2018c3a390cd044e0b345358a9f14f220ec5534359a19a0d641f7c58100c608741be90ed0ac20e2400b8f7e87d3127c50640b9843a0e1c05c81b886b31d1c0318755044e2aa453581c314f1098613a826085cb089451d42638ade1e32130c26107220b94131835880ab0e2c0a880548093012402284e8856b1a2c15a866e87cb2a0c3a48a8087c7298c3a48a60866709dc19943e187320e5c58d429985ae056484f414598661d2461a40e997ea1d245f9400184ea0ea40a282991f9e1a14074824300010c7635d86290e11081e2b78445093e12520c7c207031d045685686df02290aee0d5858106390a8613a82ba81c7038c15043df80e613aa028c29d0536014402a43dd8c6a02dc22743d5893e288a1bbc44d00d10d1e1de910e848f091c14d4115897a04541768403224902e629680b8868730cc616882117d50cfe1c3901d00a9058e2c083cd043a086c0da80ca820b041410c40638b02058c1d78063079a09d410e821b020201dc06f90ab04110596502815d13f5050e1de835680c7018c030816280c7058c0b280630e8e050c0ab8a1682871ccc0cb81ae80c70594031814302c506061d785611d1606041064143875e16044d98143142e0f440ec90ea828726cc0a180f313da06f450083b901ca1ccc0874143837a28042c0821d0432050c1c38a0f066601dc7259017142a05744fb4333819e02e42968e8a82bb0d540ae41d781e6043a0b2c06302c6089c0b2874703ae055c55441d7844e065c152416580c6089c53c816301ca2a7c0c183691551050e79a8388815f0da454f406382c61614093816500c6050c3a380af0de2387c0d7ca170e9228520a1c16301ca018c71b80f31c6a0edc093810f93da285c1ab8a0c80c7058c0b281270b0a018c3a380af0de2387c45740af861238dc0938ff1035e05a401580af1d7222ba031c165061238dc71a8387075e018c37a8ff1035e05a401580af021e0a72031c1650daa0c240e78e3703560fc41d7858102863fc40fb81af02d200ac0578eb91d1614ac2858b5f0e12018c36185e1115505961848e370356143c0eb8fcb00f614ac01580af1d15050e0d585810286049c5b78353039e38d41c383f101ca0ebc0de816506661bc48378fcb0bc2130c361433398ba2d9419982d706d22f1a199c33306d22f62199c5710e1e0da45e984450d4620846be84df112213343bf416597d60da45e2416383a6436a0a1c16502c61bc46f7401f8052034479080290ace034488c81430659005600f8015031503460688215005106b61e681ac829b053416140d1987e00a41938333044a2c5c19e83b318860cfc45880e501a21d1c5d681c317a90cfe01483b3067a310c70281690afe3ae42b38715064e30bc19f8bd506460f340848f7f01620b561c8848d1c3e08e433982d4867f40d41b483431759000600082c6865b0a0c19643058982)) (q (ReplayFast.packedGroup 6 0x936003872280b7160402d402f83f60bfc25c802e849712844dc423f829a093210fc573005107be17a8a9e829f08fc0f780970e2e005400283d10b06092c80d8ee3203a00640df826f029e06dc10f856105160f740788fb90e89092e00a800504461464593421f849630ba0f3c5ad0cd2079a0f7cfb1012d051e3b28462812f07bc0a38015000a025c10f82830252092a04bc747012e051210fc129185d07be00a81ef186a01840a341ef828e005400281ef0902087c413824b8a2e30b210fc827185d07be00a8005044e07bc10f806117d5087e108821f00c2300a10fc35b141a145c0488c2c83df01846174147802a07bc1118b13165604a40a341ef83de00541118b1316560b7c4138b0904222c02100c27b005507be002801504462c9a0eccf250d6e0eb47f7836b03de37d20a3c7491651044611381ae81230d741b180f901220d44034837f01a6042c08887ae81b30eb435b8f2506c20b7442140158b1e0052026c3c9075e0132060c58307a23eec77140998eaa3cbc2054015844e026400282230182005419e82ec802b0264002801501820cac28c858307a2407477185430b0a0c9c5d68c4101f219044028899088a127c3f78461006e02ec1a840c18a32001404c8223036e2b5a028d1091635005604c8717000a030400a805107a2160c80d901d06e6406c2c183d1000a3ec46c34051800a02641959017075203641378208802b030404c800506560ebc00a80d107a2160c0ec8517141d00561d78099000a03648388209002a406c100826f028e0114028813d0ca2192c340867503cd080606c83af203641c400c821e8183019404c408581fe067c1ae81df0a5214cc0d982d102c1009e1d48275004e3892026c275009a03043288085010238fa026c27507920ebc7568201019e09841c882c30206013204cc099047f1464002831684532f844548bde8133001414f83310a32310c1998bd501fe067c0ef85290496006411f8099175a3104402864111321fbc612884d096608a2199c58509c600dc451828320e2224c86f4331800a0a7c195c22305db146458b429f80c20a7a044c3a51efa0d3c07f819f03be14a41258e9505e6022481e429f844600143b783db06ca0a7c1e082e5869e0e0416dc0ff2096077a14fc76f0a320a7a158c33509c62bba14fcaf90252424c0278b35007e2ba204cc3b30131092e1ae83630366042c74f8133008a082a04cc76120060dec7d48e04811301f4125813a80733dc4040400b83be067c29a80ff079a0224773833100fa19ac81640058072001404c8a9e800b001401c876f001603ac14f8223044e270a14fc9b5044a290a01cc2ed0e8e00141e782b1053e0b6c17280630072433214fc2b105ca0bb4002905f0e8e025c1e7829e85630b9403182ed0e8e00141e782b1044e433419681ae85df2ecc3a48bb085630b941768747000a0f3c04b8223044e417c15842ed8b020014172806301320f3410e82ed05de0b3403082f593663d8c55342ef8b0a1f0c82f827f100a22643f786411ec6213406189a685db0a640308a6a813300140b18017079a160410d822705ca0bb403090ed0132282a176c227044626f2172c581033e001216dc2a5155100e61d985671d72392c702837b00710b1e8828a1484cb099416342d996361d2458e428195c22014586426d874a42ec7c7810a849719ec163420381e6062a008c1390276010c0774005800a0a0400841658c8209b2008c0050022080c0b28a7b0446018457a42038022001455e822300c22caa0b2c011000a092c0318165136a29bc1128a4307da080c55d4165837a1604111822713860fb41a28a2714461d24413816484970014094800500220b642c08abb0e92138c451889305b6290c08d834504950b6e002801105b22aec3a484e3114606f454c81fb0ede209c8498a8b04aa29ba16cc223000a00440308ad284731dbc11c42ab88922132117c0f3028500460028129045e0014008806305560b6454083e5135a3d8c53242d9844e27d44f98581037a0d143a489eb13e2057441389e885570aac17289ac8557088c11389be802308bc002806100222a041f28a3b0ede424c12f8a648023088c57e8afb0e9206f40538aef01e60eec222849f09a2197c3b7801115e5098e87289a8845f0014094800504c6018c15582d9045e0a7e13f8749053d0b6615580050ede118c0de826300c608bc13f82990e1a09cc41d839d100a26ec4d889af134e22441de82d703f60292155c00504c6018c1118227055608bc158c9cb0e922722155c00504c6018c11782270446001405380f304c6050c4e54263800a1dbc84980a7012e08e407982ab07c6098a155c22305562b743a48ada8557050c591429f949608944dd42999356089451c427f949208944dc4263828629d45638a4b04bf201432080c304d908e6259823884ab0ef438790be84972adc4108a8a847318ac05c8e6b056908be1d283c30b023ac41a287951f3a209c10d821f9f520822109ca35100a279a0f7c3851085079625183e883af1c34155419387a2092a0c5c49f04c506061cb829882af0efc17741178776045a095c06f0255043622c810c822f064c0f7403d807a097a059c283022d00ee1d89026800b001401d849f184100ee01d80b3000905064028a6a816706f42c884a307d20464111849f18662c4c601811b0166) (ReplayFast.packedGroup 6 0x24419d8171042e3a8c09a4053895a2a1c27188a31126088c57f8f131c16048c06d856506fa0e4c5f985450e4618ec40b82910372086c029805881a705f41118afe815f013c057811b009e051c3a3810f015e424c0ba8747212603a40cb80d2828f051c0878065009e02bc087814702eb034c2c183d10e2e03ee18483af01063a6481f833f04120e440cd80fa828f043c057804f0f2e2fd406980e506d22faa087c10f015e013c08dc79713ed043e057804f023602bc01180af021e013c5cc8147067a2fcc05b828d17d5051e5cc8bf501d205f481a8bea821f013c057810f02371e5c069410f821e02bc027833d036e2fcc5cc883b016e2faa087c0af0f2e013c5fa81c31731034e1128afe819f442c2048ade815f013c4e6822714a101b611d8e2f0e89013e027806d06da03143aa831c80db013c036803514aa02a602a814e80db0264027c0af019e0d2c07b806d1886013c05480c8809f03dc621804f1f2e032628a8c3c80db032407b8e3b00da046c0a3874701a61d1c2a381fb06da198c08786b71ff240c46008c2303121114610410f8a2a043a0a3c11b019203dc71d8147009e02a40ba41479f2e051a0bac66309c6228c45387870a2a0a7c61641478a2a2d9a0a2c2771845046e07b8b688193032456740cf904e02bc0678111844a273a067c82702221d1c1b680cf05b21adc8188b10819f0db42bf8895019e06bc0a282ef02360a34624411b8afe0bbc44a9035028904460888b1d1382046c0318079162e2c1419a88a70f0e051c24b8b12828f145458a82d31621046e0e18ae2822305d47a6852907560db40678fd3070a1e7a057c279015e209c0888a3f0902161408d80368223025c15e82ed012e0af408881c51621044604b82bd07e502be13c80af0e8e118c13c80af022228fc55490030549044613c80af0e8e025c0f68279022202be15c8147015d0ae605782b9200628fa15cc14f1ff202be41382b9147e2aa44d980af13660b8607282dd838629aa15cc82705720b74819822721d50b7628c80288573089c4e0429f893e0a1e2228e4709ea124a13cc223104e2952137c3351529086606d812304de07ce022813c83e30ed405a4125a0363b8c07c800f012a06841e88583203a0334118411d81fa03e47ed807305f20e9a06fcbf9002a2a42069cf970752037a02ac4ad018a1d54314864f0d19013e06e83a90cae015201fc04f007e2c9a064cea11ade034c064812481ef03dc0bc80f7035602540f940b7a036068477181270b061c5c2b2838f023a02dc29e841b033716c4062407987520db41e482dd03363f9413c807881bf0db435e82870f161c0c38482e12101033e0ba8d6f1e9a037c0678529001e086483d81f0849f28bc19a8a0683db158c21641b1895a037432b81ed049d012e7e2804b036102d638b83d101e2140c77180b520350a7609d8133095a03ba121c5530e1a0e540618243100a224444d80a50f120baa149c2d7077242843e7428f895a036c09c4277896610fa097c2d7077204ba130c55d0671092e1e1876f05be0b920cac195022e0332121c64101860a3c40241d99f8e0a4a0ddc33b037505461bf8150816b02d4173409f813e07643b29092846b00647e2405585360a74121838704ee003c10d82170a6203f405e805483b3027c32a87610172309a07bce3701ee0e9a092c00f0a5614a410d8219070a03f41d3812502a1027e04f876103b22daa0f3c39504e6092a047c36704d500ce2b187610ca6107c35588b106fa19640f5808f205e00ca04fc09f0f2e2daa0c0d10701de01cc7f5411785c605b43d7409f82522ebc5f88261053e0e545528c09163205640c08c3901ae067488d8c3f188e30c408b9005013d06063b081fb05ae0e5415c8c470e1e0eec28b8c3f01d62f5c13980a5046a1fa461881e703010ae60c18517187d09861308761053e0cf41ac8bf10766302462382b9187d0a7e2e18b6a852b12b414f408b8ec20f1c88b837b0c8e193414a838100f2422404541e78ac6194c85740678ea207ac0f38066853f0f241ae8217053e04e204fcb19013e154410242bb96b20b5c5b0415382a6081215cc2110e8e0dec7d041cd897a073214fc1b301990a4e3948bfd08f5096e15d8e368497198c144421f80e607ca06cc76101b101b616e835f079209aa033c1eb0ea20c84020864d00ce01b2076c27501d9064e0b9820a83131c3c25c84250e7505ae0d581f682bf1ee417e41579d920ca2076c01b079a0b6a054c0a906da030604d8e9a817b05ac0bc802a813f2ebc0618b1880cf027c1fb402f94be0a7c130802f04b60f0c89581bd03221dcc12c89d301da03044da8a43153229bc55b81fb073602f40c98abd0e1e0eec0ab8abb08c6166c545818900ce057c16b82fd057236ac3d887350cc61f2c0528a7b05260cba060c25b04b200bc3b989d302ae03020c9c7730ebe019c2cd41578af20d02017c22d005e3f0c555402f8ee600bc38e825b04b203067e18463062d00be3b9825b01821c3c0cc80290aea0964231802e818306644dc8ac714921c5c3af83c50af63cac0328193017e44ac0338fc10182092c7b38c9902ae087c01742b982be152c15c8dad06a602f41eb83a314dd06362b9818c862f29b45598a41155a2274544402f958a29cc5248ac1005e2a4217ac399073e28f214fca5f1f862a72130c7c914bd)))) (q (q (q (ReplayFast.packedGroup 6 0x283c13983b91e42090c51640d98086034c0e28037164a27140f68f6301b1034e02f83d1024e010c06940e980be3cac830813680bf010c02f81c5006e03a41128a23018628bc87083d5088a052c51680c70c82095a0a5c05f006e010c0e280e9044a3c8450740e9964a2cc44e281ed01d2070c57b40e9a0be3d8c597405f8086052c021805f01d20f0c7a180d281d3073c4e080b595c6070c578405f8086021c1e680d2808700dc870804303c63b8c80d812701f2003c04a805f01d2054c80d81a11f7e161402780b482cb09cc1dc8242816b00541cb81fb2036064477180f30b061c5c01a8bab17a63014061827305ae0ee41218c3b0ea207ac05a80f10a06113c32f86c50d32062c29e883110661c9c3d990a10fe608146bf82f10651054e2c2804f185903a656a805f8086406c77180f9001e025407981e3024e00dc2c2805f0a2a03a40278015175a0bfc44e87b1188220bc0c587511ec103a60278c2e80bf010c80d8ee301f2003c04a8127006e161428a804f162d010e01b8035008603a40fd815302ca05c47a18c5917f62eec02f8bdf077a09cc121812918c505c66168c371c6e021c079814317a5059661e8f4318c9054e0748043006e438409081410f2e07ec01a8bed1756030c611809b02a62f4c0a181e701e638e46024153872e077c00d8191180a0b5c19a8fe711460d4c3d9815282831e5c61641218f2e30f2074cad5008700dc87080430f2e03a202fc3c30336067c0ef80ff0a6a069c0d0813300be0482074c51516de1c3c2b8817101d238e40de80f3185e050c5ea40e9806a05940fd814102f22eb40748b9282f30d1c2b881fb05fe1ec43dc889f0e6e091436285710e1e17442a484b71f9505066018ba902822f420b8c03502ca07ec0438c2f175a030c17f84450f621ed43bf87ef0996200a0b2c015010e2fba021c797006e010c28a8add15922c4c0a180f31c6e2b5a021c087033603fc09d84b30085052e11281fb006a145419381bd1e86021c50081cf13be27dc4f6814184aa08da09bc03501bf0ed43aa80b481a7145406980d081b33c8459740378f2e00da069c5151bee00a2047cf21005100de01b90da810b06a40fb826b012a0b8c1e540378f2e049401b8085002a03645a2808f16ce06f406984e31146224c4108b6c81a71454621408f83f600540698c3d011e08da069c01507c207ec06f80d303f6005427188a3112609544108c0a81bf31246068bb30e1a20841dc82d7048103660428037002a2c5458d8af110422244092889f09c62c72069c1db1761021601b8acf006612b432980d31d320d7404240d38ca612b400a856301b22dbc06981a503f6138c45187b304aa301c04782fd097202ec0ea8e4681b32f4c28a8bd501a738d41be8ff6811f2eac12a8c04810b205c06682e30792023a021c515163d00de0cd81df01fe069c0d08136806b06bc0218035006e0014068814f219a12047d14037a19a120417480150b0a034c01b404385d200d400a819f0a5203fc0ef8043000a053c06c83ab010a0834179813b0966295a06cc2e9006a00540218005029e06bc06f80d902962a7c5358aa7018605940a0414b829e28da06fc0ff03be028e00c8f67053a00440388b4280870ba401a801501d6077c07f8295095a04ec17980710272010c06f86bd0dc2028a06fc2bd05d200d400a80eb033e14cc0ef84ad01fe0a5409d82f302720f3404e852905b6037c1c0814b06363acc0b84137819a04da01ac03506da0ba400a81df0342069c00d80ff03360f340fc8179026900d610088951ade3a84294836d05d200541e6821d1fbe00d2100cf97035e0ba400a83cd1c6a034428a8a0f03db089458a41cf942e089458e41c595ce08944f141b982ca031a0d7c3a105d20dac7be8014834b2eac28a8bac8337077c0d381a1003603fc1e68095026900d608081030069061e2328681082105d61408b088283050454f41719bfe11ca0b7c49f1579053637a81a482971aec35786fb0dfa0204345412b8256415206fd04b0702037a0a3c26f155100e61e682750d960ea401c80f4826b080482340f78cd6099206fc019062602761c5814c80ff03fc1e68275075203d406e8f71013901b603f806c81a70f340b78e2101963bb40c340c18a8a151c52440bd829e2ae2057c14f154502a65cb88a9172901ae57d88a915ed00d605e81f8802b005401a806b01521e5c07b8bd506da14545e780c117a501ae00a803500d602a63cb8bc480d7209c4f6806b07563a240e78bd30a2a0342035c22515e100d600a80d30b0602bc05480350eba0f6c53b814f00d6140a054c0af01a600540548a7881a7005405780d3104e29dc04b88fb04462bb2069c0af002a2f1453c8097057a088c57840af802a02bc41389e9044e29da057c01500a727b41138a78809f406c0d0858307a240747718717036e1d6435f836f1e42141c0a583dd0ad2403200ac0d300a602bc00a8ee301e6160c02781b702523ccc032865f0236053c06f8a3d14ce2a2c32080c303163ebc426411b8eba160c28183db00d712b402acf330cd21d7435f86f700d50056027801500a601540574015950e00545f5410f895a0862029c05301a71e5c06940e9845e38da069c04f16a1014e02983c3009e1dbc76c8acb04462942029c04f150e025c02980d301d1014e057804f150e025c0298bf480b3) (ReplayFast.packedGroup 6 0x226432087ef02e1013e003838f00871e5c01fc01721b500ae04289c080470e340b681f48037336c0ff8ca8802f005c80d8ee301f2003c04a800700860f4c01a85850036013c0ce80de8037049400bc03f0056005c011800700860f4c00d8c191746097c585403f807e005c01580230036014412f8797173d01463cb8c02807f005c037802b0046001c38e83d300362c3c0ba8891113e0ac2015c0070086008c00b8051005600541e9803f00ae04dc1dd81fb002a01ac121827301b101ae3cb8c2e80af07ec5e08c6102ca2f8a01fcae9007e2be2028c7970056005400b8057066a228c44982d7077601ac402800707a6008c02888a70f0e03a45c9406b802e1c3400a800707a6008c449805103f61e5c5d490a117a1014638e806b0f2e0142035c7971625015e0158015002e008c00383d301061e5c0fd8bb3186a05945ed40439c6e03f407c807303560bec0364017800e01ac00d80170f2e302c06b8c06802f001c00d806b002e2e944548b9e802f008c0358057008615b4003801b002e01ec06180a1077a1e5c60582af222e1b1431d82ab0e6d02865e588a9178d01ee6018f211835010e003801b07a601ea00dc01b008501ee58688a91609015e035800700ae0a8c0218c1f11523032035c00700d6028406388a900f62eb2050c06b014215c405283bb000e02dc0fd802b0152095445187370d8a420c1578152815313240848f431c6a12f4036832501522f62084c22917a902de035800707a602dc454807b162d02a61be837a814b001c01a801501d62ffc4548bee8143001c03587971886035c624407b8b0238d40d584bd0a163f2c03683250e2a157c1be807b0a7901ae011800707a601ac05083351146229c3c380a5015204240748ba882130f0c6fb8bb901d3198c24f80d38ada0a1a054caeb11522b8a052c0a1066a228c387800707a601ac151801505ae0ee485081fb0f2e2c6c3b0858d162212cc6ae40a1800e02845e188a91765028600383d300d60a8c00a82d70772008c1ca8273014207ec2a38797186a312406186b50ec2445c31d884d104a20b405287b90fb60c446bf40a187a62ce44548b1c80d700ac00384c900d602a45c9406b80ae00ac011833511461f54003806b0f2e2f445ec80c30142445a035c4c900d62bc202bc05700de2f34021c367008501be0038023002f0f340cf81df01fe006c00b4057800e00ac5f288a917b500ae18f8023000e0f340cf81df01fe005e069819b0a6214a40d381a10266060400b8134804700d4003802b00ae03a40118797180d008e084834d006a001c0118015005601bc386805701d2052c3cb8bad05ae0ef458b81fb0479042600380e900ae008c06c40e980da12a40744057806a001c015806f004600541a6805702121e5c0858c010136071a085c4ad0f2e0e642a283351146224c1678b3b066a228c12a81fb1621042602b8007006a008c00a802b00de1e5c2568bc70732151419a88a311260b3c5e74057800e00d4015806f0046005402b81090f2e12b460681fb0732151438682d707722ecc13980a511220b3c6154109869a020e3cb8b1c80af001c011879717b500ae2ae8e991c720d740d4853301f2065408b81d9005601cc04a805680f7183c0c7406f869a001c011801500de01ec3cb84ad01d231246208083181503a671a8e37070a0472063cbbf1e862ec205bcb1b1e862cd2041cbb1006e2c6a03dc0230f2e2f62037d11b000d01b625e825a806f07ec0f34023833e077c8318531034e06841304007806e001c093806d004601bc04181b700f630b2041c33d036e30ea03dc109141d01b601b800707a2160c80e901b03423b8c1d381730216415c04a812700da01bc0628629028901be01b8007024e06dc28a8b6880470d3404180b6800f03a4003803700f601bc01180c681d300dc03780231879001e01b806f000e008c50740c797a6070c5d5407b80de00dc043807b018e03a403081099ec60692074c08300c230b203dc007006e00d403d808700c21b6a063c00700de00dc041803500f60424043801f13c6288c51680c71122227c074824e821328bc6338bbd1ec6317a03dc083079a1c54702856702120ecc0b48f7f04f60b52037c007006e0504037807b0242145400f80371c6e38d41be8f7b0a5603cc0de8f43068e00542b88fcb0d8a1cdc4518893104200d40a18bd906d20d0a0a1c9f30286289a090c037000e01bc1668e37024103a674c81a906ce03a429481732162082a0a8c367214901ee01b8007010e0482037c007006e00d42b2808302f238dc71a909906fa083c0d1806f00f638d41be81ab1e8607040b5850f10de1bdc86390bd1cce38cc6ca8f071cc5020e854808303420dd40074083879a0e3410d8169010614c40a84179800e048401b4171909a28a20a0c007006e04847a18b6e8243145400f40e99d3206a418a400781d2001c3cb8baa800f00dc0748171069a05e409080070282031c3cb8c3a82f303a47908b6682e3034c3cb8bd2826f1e5c5d640e9806e034c00a82bf0a2a03a409b814b03b6054e3cb8c4082971e5c6214137857e3c845b440e981a60afc06cc79717a9034e0cf81df01fe14a429981a70342042c1688193005502d604780d0810b02d458e405f963a0cd458240438792021201bc0370086017c7df80d3038a03a400a80d903f608945118a0713e2)) (q (ReplayFast.packedGroup 6 0x224046804a805b163c0168042811b003c0058adc8097003c51a89cb142e3c844dd804b007d022e00781bd166d015e0078c0d1412015c58740899892015c59c402784ea0ea40138155052d02161fe81c70c56129c049861f1c5e10da011c367035205ec01140839dca0bdc827407f941e011c505405d95f2017457b407d89c606f44518255153501ee08f8a14802f06ec00b40759546138c0dd88a302262a82039c00f0b1e000c50b406f801e013a02ec58f002212b4007876f00ba2bca036c58f000501761fe862b1c460ad2027c17d007d00ce2c78019832e001a007cf2f002a013c174805d001e0704015875500660064866400f80ba013c2c7800f219a000c0c18aa280d33c5c22590590c163f5a007c05d009e163c00790da80bb163c02e810f0021017602e809880cf28541138aa680cb163c01581ef14d501761e8858305d21c5c2c78007064603ea02cc58f01ca001a005c58f001500162c7800500c6001a02bc58f11f60042027c58f009e046c008404f809e026202ac58f2126001a027c58f00ca001a025c8a91c4e04c2012c02502b5011e31584a7038e0ff4182843700ea068c7a28377210d01060988025804a02ca01ec3c3011900e60f9805a806f14545e9403594f22a1c85f8a6a805b004403f8034803306c40f840179e260df409180db00b1000e28c80028017382c008400380d6004400b802d11f6446406084ad09e601c400a81e30016067c07f81df006a299c2948533027604e414a8019037e2a4c51e8a91073a094405d8a85027e000c19a851511461ecc4498205007a033a016c011095a01ac00a80ff02722a1c06e8034802f004425680170ede0f6c016876f0b060154281402d802e0ba400881b111f601ac3b783db06ca092c7688a4f149a294c01b8a36803703fc147401780d62952008c01100c2004400b8015003600b4036804e805b074c008c01100d60014871401180ae004400bc06b0016001404481df01fe0b7c051401180ae078c02b806b000a067c1e680ff03be14a4299801120e2024400b809d005a01ac0158aa7153e01ac0158a6b100a224444f8147003900b61d98e0504fa0bcc034813b01ee01040c34011833e14d40ef80ff079a01ac002804b005a00d41da817f096604e400880b11ece0acc161402d83be06440cf856b01fe0f34015806b04ea00e407a82c30cbe094c03e802d03662a1c0158aa9003a2a5436682d7195900b602e802d026612cc33a80470535012e0ef80ff079a01ac002802b00ce012c01a8a86809701ac00283cd01fe077c033819f0a5214c4174804b00de00647b38011053a1ad488b8e7709dd01be07f808a80cf09d40e8823e80af005402b806700371d741ed835300ca1d4c0db806b0086001401586dd1dc6406c0788503105608d400c80f301f2064432f86c501de01cc00d870d00de29bc5218a9903f60a4a037c06f03f601ec13980c30486371c1548dd480f729a40c582d70772055a037c06f1471006e5398a9b149207ec00d829280e700ac53d8a8114ca01be0c58efb1009019e02b806700d600142b0871720360244771858307a23d9c07e828b06a209a40b3406780d6010c0028ee301f2019c06f806b018a1d5432880b902fd019e1e885830e2e157c03381eb089e0a2a02bc07300de015c24e806d04da01c607e84f100e204ea036c015005601ac03d808502de07ec035808f0056127c53781e705be2a6202bc06f00c201bc039804f80d600ac531812900d600140158057148e29c45628083009d015e035802b002a015c53d8a6f14860e5413981fb0cc60b7c1448a9880af04a411c806b005604a404a805700d9025651d8a8114ca020e06181b880df01ac015811900e601bc035802b05062aa4035802b153e01ac0158083154e01ac27188a3112620145264083805629e2039c07303a6020a047c49f009d021624f8a7a810701ac015811880f7127c5214073a0e2074c037c06b005601bc54f8aa9003a29e402bc66300ae138a037c06b000a01ac886406d80d600ac520406b8f2e003e00380ed001d015e45188a70f0e034a007c00700d6010c00381b1000e2d8c04d82cb0c5612cc09e800f01aa015a007c13b027a03e407e80d5001e087a035c0c51dc6406c07e80f90ca20684007805d048d015e20684711f49014631583fe803b00140574017803a005a027c0050179010e1748014807f070404b402b8382053a00bc02505a1001e0158007002e0dbc027401780560f442c18017000e010c133803e809f03143aa82ac80873cbc015c017008600ac7a1808e8057013c0038043002e03441f88225010e00aa027c04f002e079402780070086005c068858103563fec36284bd0a16103c02885711c6e03cc71a8087076e1cdc45387870932198c10389ee809f001c0218017016a06ac2ae84bd0b02045422588288087013c021800706022cea027c043009e014402b8035000e21e4180806d02ee0544864806b18163d8c601406b9c3605dc744837d06fe3f6c0358191060221e419a82d711463f9c449835303f23f7c10e85311f921a7c8858b6c80db2fac7b18bf280af01440278057008501ae1f3821680af001c43c801702ee0c040a88a0d058e40545004051800e010c1808bb30086001c43c804f00a20c0461a8f63189101460278043000e386c05d8879002e279c5148213146a) (ReplayFast.packedGroup 6 0x10c153806100ae07246158c21001a1e9c16084b50ece2e9c5e7830b00460e7432087470a9e0932006c06100ae07242ad8a0b001a08ac00a400d80c2015c0068ba71842128402b855b0afa06b40e581e1185204040088f6302c21d1c5f482b71c31015e030804280ab0a9c0174033806615f402a8ab518a630ac1878517189d015661587930065014e38e82150031011e02387c91802011c5018061160e088454b8199182e0f0c3b982590632365c4438ba1181e2f9c44e8c1080a30e7c0fd854b0e1a02fc22281d709421cc418387b90219006600c8129001d013e0fd80bf02be075a026c04d044200fa026c061003d000e00182ba8097000c04f402f800600ba024c0031839011e0018c14808b000c62840438006309a020c003156100fe0018a5e807b000c5c4403b80062d3201cc003168100de0018b8e806b000c62a40338006315a016c003143d00ae0018bf6804f000c5ee402580062eda011c0030e5a311200fc00315b100760018b588037000c5bb401980062e3200bc00313b100566158bcf06d23082008c0ad1841003e0018b6a80174054390400783220a4a002cb610007002c001824b0006002c00a800504460092001c015000a088c527858f0016004400a8017095a01c400282230006003c003839f0a8e2974053803d01f206d403b80cd027a00b40954017801e005400282230086163c0058011000e1c340fd8a7900060ef455181bd152a005c01a8236802f12b406e86571e3e04e407180f900b5003e00a80050446003c554876f1da20f6a005c0150016001200ac7970b1e01ac0888004800f0014111858f000e002c0018015079a03ac5518ed51589005600280070b1e002c0088003044607ec0078043002a005c0d89119158e2a04562807d14e5005e0028007044600541cb80430b1e002c008800303f6003c5538a7915522a8c1de870f037a138c54a88a305ae1d0401a827104b9002e11181fd04c5001e3cb8005044a163c035800700c60c9c03d8018800b002c0118005002e0074125801a803b007487289a68037005400f801b0b1e009c03682df159a057402e858f02ba01b41cc8545005600b631d824c80570f0c3b783d907060f6c007803f095a1a240a68ad70b0201a456a4027803e0f0c007801b007e163c0368b3701161604053803d161e407407c81b500ee05740668b310aba12f40248230803f006c00ec2271379006e0218545001e163c51d82f51496005400d80110006291c271803d1146224c4108721148a1a7c2ae81cc803728ec4d3800f1496163c3b7909303860a6200bc0050046163c866801715e203ac0018b16802f002c38e8005004643340168aff07c2163c008800f163a28fc0018b17037a2c141aa82d702ba2c5427188a30fd6020c0bf4005802e04b40078005007e089c00b801b139d001600b8023004a001400e801f02c60384728804500a22a7200ec023000a14545508047153900160118017004a0f34005871d000a019400e83af009a09d428a8aa11f1e3cd41c681bf01964122012c58f01d6000c551401780c2009401380230b1e004425680170a362d9a013c0270b1e009400880150046002c001807514f1009e2c780250022041c00a80230016003c5548073188606ec0de8c3d02ba015a012c02300a6002c38e802700ca0094113851b00fd009601180250b1e0b744d94027804600942c780e500562a7c1b489b2804b003c50b82271551008e3cb858f00d6002c38e800700c600a401289c1004614540f6808521b9008e2c7806b001600944e080330946001c13a83cd0e3a018c0148545001e2c4c222802315fe0ea43658f7100f2020402f82c9114604040818fcf0faa07740134023801600942c7806b138200dc0f68033000e09d41e6800f163a1c7403180290a8a0f840118b0500be0eec16b86cd1146229444987f30e421a7c86e8039032206847f3832f06a6094c0c280cb058500e61e682170436040408185310a520f7a01bc58f00d6002c38e800700c6145401440338b1e001c005802500662c4c32b806b0e3a018c01489c10a2a07b486e81c704660b140f480930a6611340824033801600942c7806b13822bc40078369163900962c780070646163c00380e51dde01ac38e80630052009401980370a2a0da46164033801e0322012c58f000e3bbc035871d00c600a400cc515141d002e025800b020e089c00c802504fe1e5c58d40258096002c00c8585004a04a479e40259e42163c003800b020e018c068804b0032145408f81ec8033041c00c802500c2019a012c0190f2e163c0038eef020e018c36d4019820e00cc020817d1c0a041c0198227003229e41968567007601340a482a0803300cc113802500322a7a012c033044e163c17040198b1e0da2005c04b00162b6c025800b0b1e006488c802b00223c844d3401980962b3c005c0610016163c50a806b0022000c2568f1301b6048c620837d0376389c01c400b8b1e002c012800b001e006402a804f136501562c78323000d00660058019064e05f40024019801600542c780551402084400c89b280ab002c4f6858f00de198c27189b3114e016471c878704062832025c00f0096041c1138089039e2ce4525876900a902261138107001e02246248797158d02262c78089004b0d243b4800700490226007858f00322aa2025c00f0096))) (q (q (ReplayFast.packedGroup 4 0x74c0074015904e003a008c2df001d00260048061001d0036083800f0f2e013400b400b803e056401f400784960b040074001800e010c0008c2b0eae001c0218001185615ec05580f3001a2b440298c290aa61c340fd80f10cbe1ff479f859b1842155424e8c23088a002c61287bb0045002e25c818c8003001c0218337000e006c505870f0086003456881fb1846153400a8c250aea12e40298c29073e008431b8047004a002c3a38f3f0b36155c24e8c211e2a00440278445174e2fa40c487310cbe198c31d8001179d009600380430afa00941248c20804b001c0298c291846005461284b90aea006c505800d00a22b42010c00d000e006c0104023800e010c00680211e7e14ac12d4015800e010c2be801b14161ccc0068021010e096c2958f3f0e8e092400a401b800e1f2402140078ede0f6c0038365008d001e00d80070066008c0068ad10f2e0104110802d07861dbc018802b2126009402281fb03ce092c01340078046003456887970082088401683c30ede00c401583db06a6424c012804b006a1c340fd85030dba078c80d86c5008e001c01340238ee21e443cb8055045a006c0cc8029001a2b4411085171435006e3cb800d15a2006c0cc8771094a08b4181859b0aae12d401782211432286c51089f9113a09644f0400d80c2) (ReplayFast.packedGroup 2 0x3c008802300421b14012876f0f2e0f6c01f8353000a000c01e8f93006d00963ae85028047003400b8007007500860078a7f0042006c00a800d002e002400f81fb0022001c0c8901b000a00ec00e803d0072079c01b402180360054004801f03f6003400b801100321c3400380050076007414980388037)) (q (ReplayFast.packedGroup 1 0x8405380f3078638d400d80150032002400f8553073e07ec3868005003a000c01c8037001600fc139866306aa0c34009812f0f620a140734021802a) (ReplayFast.packedGroup 0 0x8fc30042060c0068017000e00ec0088049001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28861 : (runProg 6 (evenMask 217) (s28861,get4 s28861 0) p28861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h32 h36 h39 h44 h79 h80 h84 h88 h103 h108 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s28861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z685 16),(R Z4838 u32 32),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1753,(R (R Z5653 u32 32) u36 36),Z1753,Z1753⟩,⟨(R u113 Z2602 113),Z7087,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3850,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,Z4977,Z1095,Z1095⟩,⟨(R u39 Z1982 39),Z6012,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u120 Z2880 120),Z7844,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u79 Z340 79),Z4116,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1343,Z5118,Z1343,Z1343⟩,⟨Z2215,Z6436,Z2215,Z2215⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z503,(R Z4551 u32 32),Z503,Z503⟩,⟨(R u93 Z1486 93),(R (R Z5397 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6708,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u16 Z788 16),(R Z4866 u36 36),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R Z1817 u103 103),(R (R Z5708 u32 32) u36 36),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z7390,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R Z190 u84 84),Z3881,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1147 u88 88),(R Z5005 u32 32),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z2034 39),Z6084,(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z2953⟩,⟨⟨Z369,Z4171,Z369,Z369⟩,⟨Z1368,(R Z5155 u36 36),Z1368,Z1368⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u60 60),Z6504,(R (R u44 (R Z2267 u36 36) 44) u60 60),(R (R u44 (R Z2267 u36 36) 44) u60 60)⟩,Z3181⟩,⟨⟨(R u79 Z539 79),Z4671,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u93 Z1527 93),(R Z5444 u36 36),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2492 49),Z6895,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z907 u20 20),(R Z4911 u36 36),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1870 u108 108),(R Z5741 u32 32),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2754,Z7531,Z2754,Z2754⟩⟩,⟨⟨Z263,(R Z4007 u32 32),Z263,Z263⟩,⟨Z1194,Z5040,Z1194,Z1194⟩,⟨(R u109 Z2116 109),Z6168,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2991⟩,⟨⟨(R u1 Z408 1),(R (R Z4296 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1403,(R (R Z5322 u20 20) u84 84),Z1403,Z1403⟩,⟨(R u45 Z2330 45),Z6568,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3260⟩,⟨⟨Z565,(R Z4757 u32 32),Z565,Z565⟩,⟨(R u93 Z1581 93),Z5498,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),Z6962,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,(R (R Z4950 u20 20) u84 84),Z979,Z979⟩,⟨Z1948,Z5806,Z1948,Z1948⟩,⟨(R u39 Z2801 39),Z7625,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z291,Z4067,Z291,Z291⟩,⟨(R u93 Z1287 93),Z5090,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2179,Z6256,Z2179,Z2179⟩,(R u124 Z3034 124)⟩,⟨⟨Z479,Z4467,Z479,Z479⟩,⟨(R u124 Z1443 124),(R (R Z5358 u20 20) u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2362 109),Z6660,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R u16 Z582 16),(R Z4803 u36 36),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5575,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z7000,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z718 u77 77) u80 80),Z4848,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1761,(R Z5658 u32 32),Z1761,Z1761⟩,⟨(R u113 Z2612 113),Z7094,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3857,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1111,(R Z4981 u36 36),Z1111,Z1111⟩,⟨(R u39 Z1989 39),Z6028,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u120 (R Z2890 u88 88) 120)⟩,⟨⟨Z354,Z4132,Z354,Z354⟩,⟨Z1348,Z5129,Z1348,Z1348⟩,⟨(R Z2236 u108 108),(R Z6452 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z508,(R Z4567 u36 36),Z508,Z508⟩,⟨(R u93 Z1492 93),(R (R Z5403 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u16 Z2444 16),(R Z6719 u88 88),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u16 (R Z802 u15 15) 16) u32 32),Z4875,(R (R u16 (R Z802 u15 15) 16) u32 32),(R (R u16 (R Z802 u15 15) 16) u32 32)⟩,⟨Z1850,(R (R Z5715 u32 32) u36 36),Z1850,Z1850⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z7502 u88 88),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z194,Z3885,Z194,Z194⟩,⟨Z1153,(R Z5011 u32 32),Z1153,Z1153⟩,⟨Z2069,Z6099,Z2069,Z2069⟩,(R Z2970 u60 60)⟩,⟨⟨(R u16 Z373 16),Z4188,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1383,Z5163,Z1383,Z1383⟩,⟨(R u109 Z2313 109),Z6524,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3205⟩,⟨⟨(R u79 Z544 79),(R (R Z4735 u20 20) u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u93 Z1531 93),(R Z5455 u32 32),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2497 49),Z6911,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3730,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z930 u84 84),Z4919,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5752 u32 32),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u120 Z2763 120),Z7536,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z275,Z4023,Z275,Z275⟩,⟨(R Z1198 u88 88),(R (R Z5074 u20 20) u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2136,Z6192,Z2136,Z2136⟩,Z3015⟩,⟨⟨(R u65 Z440 65),(R Z4327 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,(R (R Z5331 u20 20) u84 84),Z1408,Z1408⟩,⟨(R u45 Z2334 45),Z6588,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3267⟩,⟨⟨(R u16 Z570 16),Z4766,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5522 u36 36),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2525 49),(R Z6971 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3797,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z984 u84 84),Z4954,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1960,Z5874,Z1960,Z1960⟩,⟨(R u120 Z2818 120),(R Z7680 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z295,(R Z4079 u32 32),Z295,Z295⟩,⟨Z1307,Z5096,Z1307,Z1307⟩,⟨(R Z2184 u108 108),Z6280,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3044⟩,⟨⟨Z486,Z4487,Z486,Z486⟩,⟨Z1451,(R (R (R Z5367 u20 20) u32 32) u84 84),Z1451,Z1451⟩,⟨Z2381,Z6676,Z2381,Z2381⟩,(R u120 Z3305 120)⟩,⟨⟨Z593,Z4813,Z593,Z593⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5598 u32 32) u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),Z7022,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z722 u77 77),(R Z4853 u32 32),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u39 Z1783 39),(R Z5665 u36 36),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2616 113),Z7207,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z174,Z3873,Z174,Z174⟩,⟨Z1127,Z4989,Z1127,Z1127⟩,⟨(R u39 Z1996 39),(R Z6056 u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2916⟩,⟨⟨Z360,(R Z4148 u32 32),Z360,Z360⟩,⟨Z1353,(R (R Z5138 u32 32) u36 36),Z1353,Z1353⟩,⟨(R Z2240 u108 108),(R Z6472 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z512,(R Z4584 u36 36),Z512,Z512⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5417 u20 20) u84 84),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u16 Z2455 16),Z6798,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3682,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4889,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1857,(R Z5720 u32 32),Z1857,Z1857⟩,⟨(R u113 Z2708 113),(R Z7510 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3973,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1158,(R Z5016 u36 36),Z1158,Z1158⟩,⟨Z2074,(R Z6124 u88 88),Z2074,Z2074⟩,Z2978⟩,⟨⟨Z392,(R (R (R Z4274 u20 20) u36 36) u84 84),Z392,Z392⟩,⟨Z1388,Z5177,Z1388,Z1388⟩,⟨(R u109 Z2318 109),Z6536,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3209⟩,⟨⟨Z548,Z4739,Z548,Z548⟩,⟨(R u93 Z1535 93),(R Z5462 u32 32),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),Z6931,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z934,(R (R Z4939 u20 20) u84 84),Z934,Z934⟩,⟨Z1924,(R Z5774 u36 36),Z1924,Z1924⟩,⟨(R u120 Z2773 120),Z7542,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z282,Z4047,Z282,Z282⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R (R Z5078 u20 20) u36 36) u84 84),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u44 Z2147 44),Z6212,(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z455 u77 77),Z4352,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1412,(R (R (R Z5341 u20 20) u32 32) u84 84),Z1412,Z1412⟩,⟨(R u45 Z2338 45),Z6600,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4789 u20 20) u36 36) u84 84),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5533 u32 32),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2529 49),(R Z6977 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,Z4960,Z1042,Z1042⟩,⟨Z1969,Z5968,Z1969,Z1969⟩,⟨(R u120 Z2867 120),Z7761,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z299,Z4087,Z299,Z299⟩,⟨Z1323,(R Z5104 u32 32),Z1323,Z1323⟩,⟨(R Z2188 u108 108),Z6400,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 Z3082 124)⟩,⟨⟨Z492,(R Z4520 u32 32),Z492,Z492⟩,⟨(R u29 Z1469 29),(R (R (R Z5373 u20 20) u36 36) u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2385 45),Z6684,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z612 u80 80),Z4819,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1729,(R Z5603 u32 32),Z1729,Z1729⟩,⟨(R u49 Z2577 49),Z7030,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R Z4859 u36 36),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R Z1812 u103 103),Z5674,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z7308 u88 88),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z182,Z3877,Z182,Z182⟩,⟨(R Z1143 u88 88),Z4993,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z2002 39),Z6071,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u16 Z364 16),Z4156,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1357,(R Z5143 u32 32),Z1357,Z1357⟩,⟨(R u44 Z2249 44),(R Z6488 u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z534 u15 15),Z4616,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u29 Z1507 29),(R Z5432 u32 32),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2485 u80 80),Z6887,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3368⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,Z4906,Z883,Z883⟩,⟨(R Z1866 u108 108),(R Z5733 u32 32),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2731,Z7518,Z2731,Z2731⟩⟩,⟨⟨(R Z244 u77 77),Z3980,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1187,Z5023,Z1187,Z1187⟩,⟨(R u45 Z2084 45),Z6148,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z2986 124)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4289 u20 20) u84 84),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1395,Z5192,Z1395,Z1395⟩,⟨(R u109 Z2323 109),Z6556,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3235⟩,⟨⟨(R u79 Z555 79),Z4749,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1564 29),Z5479,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z6951,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3458⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R Z958 u20 20),(R (R Z4943 u20 20) u84 84),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1941,Z5796,Z1941,Z1941⟩,⟨Z2777,Z7553,Z2777,Z2777⟩⟩,⟨⟨Z287,(R (R Z4058 u20 20) u84 84),Z287,Z287⟩,⟨(R u29 Z1266 29),(R (R Z5083 u20 20) u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2156,Z6228,Z2156,Z2156⟩,(R u124 Z3030 124)⟩,⟨⟨Z471,(R Z4427 u32 32),Z471,Z471⟩,⟨(R (R (R Z1438 u20 20) u32 32) u60 60),(R (R Z5347 u20 20) u84 84),(R (R (R Z1438 u20 20) u32 32) u60 60),(R (R (R Z1438 u20 20) u32 32) u60 60)⟩,⟨(R u109 Z2358 109),Z6620,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R Z4794 u20 20) u84 84),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5540 u32 32),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),Z6986,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),(R Z4968 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1974,Z5992,Z1974,Z1974⟩,⟨(R u120 Z2872 120),Z7807,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u79 Z328 79),Z4099,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1335,Z5109,Z1335,Z1335⟩,⟨(R u44 Z2198 44),Z6416,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u124 Z3089 124)⟩,⟨⟨Z499,(R Z4532 u32 32),Z499,Z499⟩,⟨(R u29 Z1478 29),(R (R (R Z5380 u20 20) u36 36) u84 84),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2409 109),Z6700,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3319⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4828 u36 36),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1735 u36 36),Z5623,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2588 49),(R Z7083 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3594,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z686 16),(R Z4839 u36 36),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1755,(R Z5654 u32 32),Z1755,Z1755⟩,⟨(R u113 Z2603 113),Z7089,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z141,Z3854,Z141,Z141⟩,⟨Z1106,Z4978,Z1106,Z1106⟩,⟨(R u39 Z1983 39),Z6016,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2883 120),Z7846,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u79 Z343 79),Z4119,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1344,Z5121,Z1344,Z1344⟩,⟨Z2230,Z6440,Z2230,Z2230⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z504,(R Z4552 u32 32),Z504,Z504⟩,⟨(R u93 Z1488 93),(R (R Z5398 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6712,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u16 Z790 16),Z4869,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1845,(R (R Z5710 u32 32) u36 36),Z1845,Z1845⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7492,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R Z191 u84 84),Z3882,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1148,(R Z5006 u32 32),Z1148,Z1148⟩,⟨(R u39 Z2039 39),Z6088,(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z2965⟩,⟨⟨(R u16 Z370 16),Z4183,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1369,(R Z5156 u36 36),Z1369,Z1369⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u60 60),Z6512,(R (R u44 (R Z2268 u36 36) 44) u60 60),(R (R u44 (R Z2268 u36 36) 44) u60 60)⟩,Z3182⟩,⟨⟨Z541,Z4687,Z541,Z541⟩,⟨(R u93 Z1528 93),Z5448,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2493 49),Z6896,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3725,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,Z4912,Z926,Z926⟩,⟨Z1871,(R Z5742 u32 32),Z1871,Z1871⟩,⟨(R Z2755 u56 56),Z7533,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z267,(R Z4008 u32 32),Z267,Z267⟩,⟨(R Z1195 u88 88),Z5042,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2121 109),Z6172,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2997⟩,⟨⟨(R u1 Z420 1),(R (R Z4308 u20 20) u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1405,(R (R Z5328 u20 20) u84 84),Z1405,Z1405⟩,⟨(R u45 Z2331 45),Z6572,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3261⟩,⟨⟨Z567,Z4759,Z567,Z567⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5508,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨Z2522,Z6965,Z2522,Z2522⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3793,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z980,(R (R Z4951 u20 20) u84 84),Z980,Z980⟩,⟨Z1951,Z5841,Z1951,Z1951⟩,⟨(R u39 Z2807 39),(R Z7659 u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z292,Z4072,Z292,Z292⟩,⟨(R u93 Z1292 93),(R Z5091 u32 32),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2180,Z6260,Z2180,Z2180⟩,(R u124 Z3035 124)⟩,⟨⟨Z480,(R Z4470 u32 32),Z480,Z480⟩,⟨Z1445,(R (R (R (R Z5363 u20 20) u32 32) u36 36) u84 84),Z1445,Z1445⟩,⟨(R u109 Z2363 109),Z6664,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4806,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5576,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z7003,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z719 u77 77) u80 80),(R (R Z4849 u32 32) u36 36),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1762,(R Z5661 u32 32),Z1762,Z1762⟩,⟨(R u113 Z2613 113),Z7165,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3861,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1114,Z4982,Z1114,Z1114⟩,⟨(R u39 Z1990 39),Z6036,(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u120 (R Z2891 u88 88) 120)⟩,⟨⟨Z356,Z4135,Z356,Z356⟩,⟨Z1349,Z5132,Z1349,Z1349⟩,⟨(R Z2237 u108 108),(R Z6456 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3105⟩,⟨⟨Z509,(R Z4568 u36 36),Z509,Z509⟩,⟨(R u93 Z1493 93),(R (R Z5407 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 Z2452 44),Z6722,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u16 Z803 16) u32 32),Z4883,(R (R u16 Z803 16) u32 32),(R (R u16 Z803 16) u32 32)⟩,⟨Z1851,(R (R Z5716 u32 32) u36 36),Z1851,Z1851⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z7503 u88 88),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1154,(R Z5012 u36 36),Z1154,Z1154⟩,⟨(R u120 Z2070 120),Z6100,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u124 Z2973 124)⟩,⟨⟨Z380,(R (R Z4261 u20 20) u84 84),Z380,Z380⟩,⟨Z1384,Z5164,Z1384,Z1384⟩,⟨(R u109 Z2314 109),Z6528,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3206⟩,⟨⟨(R u79 Z545 79),Z4736,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u93 Z1532 93),(R Z5457 u32 32),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),Z6913,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3732,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z931 u84 84),Z4920,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 Z1905 109),(R Z5760 u36 36),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2764 120),Z7537,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z276,Z4027,Z276,Z276⟩,⟨(R Z1199 u88 88),(R (R Z5075 u20 20) u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2138 44),Z6196,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3017⟩,⟨⟨(R u65 Z441 65),(R Z4332 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,(R (R Z5334 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u45 Z2335 45),Z6592,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R (R Z3289 u32 32) u56 56) u60 60)⟩,⟨⟨(R u16 Z571 16),Z4767,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1592 93),Z5530,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),(R Z6972 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3799,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z985 u84 84),(R Z4955 u32 32),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1962,Z5956,Z1962,Z1962⟩,⟨(R u120 Z2820 120),Z7725,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z296,(R Z4080 u32 32),Z296,Z296⟩,⟨Z1315,Z5100,Z1315,Z1315⟩,⟨(R Z2185 u108 108),Z6284,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3051⟩,⟨⟨Z488,(R (R Z4515 u32 32) u36 36),Z488,Z488⟩,⟨(R u124 Z1452 124),(R (R (R Z5368 u20 20) u32 32) u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2382,Z6680,Z2382,Z2382⟩,Z3306⟩,⟨⟨Z594,Z4814,Z594,Z594⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5599 u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),Z7024,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z767 79),(R Z4854 u32 32),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R Z1789 u36 36),(R Z5666 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2617 113),Z7256,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z176,Z3874,Z176,Z176⟩,⟨Z1138,Z4990,Z1138,Z1138⟩,⟨(R u39 Z1998 39),Z6060,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u16 Z361 16),(R Z4151 u36 36),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1354,(R Z5139 u32 32),Z1354,Z1354⟩,⟨Z2241,(R Z6476 u88 88),Z2241,Z2241⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z522,(R Z4587 u36 36),Z522,Z522⟩,⟨Z1500,(R Z5420 u32 32),Z1500,Z1500⟩,⟨(R Z2482 u108 108),(R Z6824 u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3683,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4892,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1860,(R Z5723 u32 32),Z1860,Z1860⟩,⟨(R u113 Z2713 113),(R Z7511 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3975,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R Z5019 u36 36),Z1167,Z1167⟩,⟨(R u120 Z2075 120),Z6132,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u124 Z2983 124)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z4276 u20 20) u36 36) u84 84),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1389,Z5178,Z1389,Z1389⟩,⟨(R u109 Z2319 109),Z6540,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3211⟩,⟨⟨(R u79 Z550 79),(R Z4740 u32 32),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1536 93),(R Z5463 u32 32),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2509 113),Z6946,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z936,(R (R Z4940 u20 20) u84 84),Z936,Z936⟩,⟨Z1930,(R Z5778 u36 36),Z1930,Z1930⟩,⟨(R u120 Z2774 120),Z7543,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z284,Z4048,Z284,Z284⟩,⟨(R (R (R Z1226 u20 20) u32 32) u56 56),(R (R Z5079 u20 20) u84 84),(R (R (R Z1226 u20 20) u32 32) u56 56),(R (R (R Z1226 u20 20) u32 32) u56 56)⟩,⟨(R u44 Z2150 44),Z6216,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u124 Z3026 124)⟩,⟨⟨Z459,Z4367,Z459,Z459⟩,⟨Z1413,(R (R (R Z5342 u20 20) u36 36) u84 84),Z1413,Z1413⟩,⟨(R u45 Z2339 45),Z6608,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3294⟩,⟨⟨(R u44 Z575 44),(R (R Z4790 u20 20) u84 84),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5535 u32 32),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),(R Z6980 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),Z4964,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1971,Z5980,Z1971,Z1971⟩,⟨(R u120 Z2868 120),Z7767,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z300,Z4088,Z300,Z300⟩,⟨Z1327,(R Z5105 u36 36),Z1327,Z1327⟩,⟨Z2189,(R Z6404 u88 88),Z2189,Z2189⟩,(R u124 Z3083 124)⟩,⟨⟨Z496,(R Z4527 u32 32),Z496,Z496⟩,⟨(R u29 Z1471 29),(R (R (R Z5375 u20 20) u36 36) u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6688,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,(R u120 Z3310 120)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4824,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1730,(R Z5606 u32 32),Z1730,Z1730⟩,⟨(R u49 Z2578 49),Z7039,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R Z4861 u36 36),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R Z1813 u103 103),Z5678,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z7311,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z185,Z3878,Z185,Z185⟩,⟨(R Z1144 u88 88),Z5000,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z2003 39),Z6072,(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u113 Z2934 113)⟩,⟨⟨Z365,Z4163,Z365,Z365⟩,⟨Z1358,(R Z5146 u32 32),Z1358,Z1358⟩,⟨(R u44 Z2255 44),(R Z6492 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z536,Z4619,Z536,Z536⟩,⟨(R u29 Z1508 29),(R Z5433 u36 36),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6888,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z904 u20 20),Z4907,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1867,(R Z5736 u32 32),Z1867,Z1867⟩,⟨Z2734,Z7522,Z2734,Z2734⟩⟩,⟨⟨Z247,(R (R Z3988 u20 20) u84 84),Z247,Z247⟩,⟨Z1190,Z5027,Z1190,Z1190⟩,⟨Z2107,Z6152,Z2107,Z2107⟩,(R u124 Z2987 124)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4292 u20 20) u84 84),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1396,(R (R (R Z5316 u20 20) u32 32) u84 84),Z1396,Z1396⟩,⟨(R u109 Z2325 109),Z6560,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3237⟩,⟨⟨(R u79 Z556 79),Z4750,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1566 29),Z5488,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),Z6953,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z959 u20 20),(R (R Z4945 u20 20) u84 84),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1943,Z5797,Z1943,Z1943⟩,⟨Z2780,Z7559,Z2780,Z2780⟩⟩,⟨⟨Z288,(R (R Z4060 u20 20) u84 84),Z288,Z288⟩,⟨(R u29 Z1267 29),(R (R Z5086 u20 20) u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2161,Z6231,Z2161,Z2161⟩,(R u124 Z3031 124)⟩,⟨⟨Z472,(R Z4428 u32 32),Z472,Z472⟩,⟨(R (R (R Z1439 u20 20) u32 32) u60 60),(R (R (R Z5353 u20 20) u36 36) u84 84),(R (R (R Z1439 u20 20) u32 32) u60 60),(R (R (R Z1439 u20 20) u32 32) u60 60)⟩,⟨(R u109 Z2359 109),Z6624,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u120 Z3298 120)⟩,⟨⟨Z579,(R (R Z4797 u20 20) u84 84),Z579,Z579⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5541 u32 32),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2550 113),Z6992,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3839,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),Z4970,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1975,Z5996,Z1975,Z1975⟩,⟨(R u120 Z2874 120),Z7810,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z329,Z4102,Z329,Z329⟩,⟨Z1336,Z5113,Z1336,Z1336⟩,⟨(R u44 Z2199 44),Z6420,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u124 Z3091 124)⟩,⟨⟨Z500,(R Z4536 u32 32),Z500,Z500⟩,⟨(R u29 Z1483 29),(R (R (R Z5381 u20 20) u36 36) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2411 109),Z6704,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3320⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4829,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1736 u36 36),Z5632,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2589 49),Z7084,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z696,Z4840,Z696,Z696⟩,⟨Z1756,(R Z5656 u32 32),Z1756,Z1756⟩,⟨(R u113 Z2604 113),Z7091,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3855,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1107,Z4979,Z1107,Z1107⟩,⟨(R u39 Z1984 39),Z6020,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7847,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4120,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1345,(R Z5127 u32 32),Z1345,Z1345⟩,⟨Z2233,Z6444,Z2233,Z2233⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z506,(R Z4556 u36 36),Z506,Z506⟩,⟨(R u93 Z1489 93),(R (R Z5401 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,Z6713,Z2435,Z2435⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3671,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u16 Z792 16),Z4870,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1847,(R (R Z5711 u32 32) u36 36),Z1847,Z1847⟩,⟨(R u120 Z2660 120),Z7493,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z192 u84 84),Z3883,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1149,(R Z5007 u32 32),Z1149,Z1149⟩,⟨(R (R Z2056 u36 36) u56 56),Z6092,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,(R Z2967 u60 60)⟩,⟨⟨(R u16 Z371 16),Z4184,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1370,Z5158,Z1370,Z1370⟩,⟨(R u45 Z2306 45),Z6516,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3183⟩,⟨⟨Z542,Z4691,Z542,Z542⟩,⟨(R u93 Z1529 93),Z5452,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2494 49),(R Z6905 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z927,Z4914,Z927,Z927⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5745 u32 32),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2757 u56 56),Z7534,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z268,(R Z4011 u36 36),Z268,Z268⟩,⟨(R Z1196 u88 88),Z5045,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),Z6184,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2999⟩,⟨⟨(R u1 Z421 1),(R (R Z4312 u20 20) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1406,(R (R (R Z5329 u20 20) u32 32) u84 84),Z1406,Z1406⟩,⟨(R u45 Z2332 45),Z6580,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3263⟩,⟨⟨Z568,Z4761,Z568,Z568⟩,⟨(R u93 Z1583 93),(R Z5510 u32 32),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),Z6966,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z981,Z4952,Z981,Z981⟩,⟨Z1956,Z5842,Z1956,Z1956⟩,⟨(R u120 Z2815 120),(R Z7666 u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z293,Z4075,Z293,Z293⟩,⟨(R u93 Z1293 93),(R Z5092 u36 36),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,Z6264,Z2182,Z2182⟩,Z3038⟩,⟨⟨Z481,(R Z4471 u32 32),Z481,Z481⟩,⟨(R u124 Z1446 124),(R (R (R Z5364 u20 20) u32 32) u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2364 109),Z6668,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u124 Z3303 124)⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4807,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5586,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z7004,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z720 u77 77) u80 80),(R Z4850 u32 32),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1763,(R Z5662 u32 32),Z1763,Z1763⟩,⟨(R u113 Z2614 113),(R Z7203 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3866,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1119,Z4984,Z1119,Z1119⟩,⟨(R u39 Z1994 39),Z6040,(R u39 Z1994 39),(R u39 Z1994 39)⟩,(R u120 (R Z2892 u88 88) 120)⟩,⟨⟨(R u16 Z358 16),(R Z4145 u32 32),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1350,Z5136,Z1350,Z1350⟩,⟨(R Z2238 u108 108),(R Z6460 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z510,(R Z4572 u36 36),Z510,Z510⟩,⟨(R u93 Z1495 93),(R (R Z5410 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6725,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3351⟩⟩,⟨⟨⟨Z35,Z3679,Z35,Z35⟩,⟨(R u49 (R u1 Z840 1) 49),Z4887,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1854,(R Z5718 u32 32),Z1854,Z1854⟩,⟨(R u49 Z2682 49),(R Z7504 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z218,Z3889,Z218,Z218⟩,⟨Z1155,(R Z5014 u36 36),Z1155,Z1155⟩,⟨(R u120 Z2072 120),Z6116,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u124 Z2975 124)⟩,⟨⟨Z383,(R (R Z4266 u20 20) u84 84),Z383,Z383⟩,⟨Z1385,Z5172,Z1385,Z1385⟩,⟨(R u109 Z2315 109),Z6532,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3207⟩,⟨⟨Z546,Z4737,Z546,Z546⟩,⟨(R u93 Z1533 93),(R Z5458 u32 32),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),Z6916,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z932 u84 84),(R (R Z4937 u20 20) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1906 109),(R Z5772 u36 36),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2771 120),Z7540,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z277,Z4043,Z277,Z277⟩,⟨Z1204,(R (R Z5076 u20 20) u84 84),Z1204,Z1204⟩,⟨(R u44 Z2140 44),Z6200,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3018⟩,⟨⟨(R u65 Z446 65),Z4343,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R (R Z5335 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u45 Z2336 45),Z6596,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R (R Z3290 u32 32) u56 56) u60 60)⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z4786 u20 20) u84 84),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5531,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2527 49),(R Z6973 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z986 u84 84),(R Z4956 u36 36),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1963,Z5960,Z1963,Z1963⟩,⟨(R u120 Z2822 120),Z7740,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z297,(R Z4083 u36 36),Z297,Z297⟩,⟨Z1321,Z5102,Z1321,Z1321⟩,⟨(R Z2186 u108 108),Z6292,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z3079 124)⟩,⟨⟨Z489,(R (R Z4516 u32 32) u36 36),Z489,Z489⟩,⟨(R u124 Z1455 124),(R (R (R Z5371 u20 20) u32 32) u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2383 45),Z6681,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z599,(R Z4815 u32 32),Z599,Z599⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5601 u32 32),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,Z7026,Z2575,Z2575⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z768 79),(R Z4857 u32 32),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨Z1799,(R Z5667 u36 36),Z1799,Z1799⟩,⟨Z2628,Z7285,Z2628,Z2628⟩⟩,⟨⟨Z178,Z3875,Z178,Z178⟩,⟨Z1140,(R Z4991 u32 32),Z1140,Z1140⟩,⟨(R u39 Z1999 39),Z6064,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u16 Z362 16),(R Z4152 u36 36),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1355,(R Z5141 u32 32),Z1355,Z1355⟩,⟨(R u44 Z2243 44),(R Z6480 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z528,Z4604,Z528,Z528⟩,⟨(R u29 Z1505 29),Z5424,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6828 u88 88),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4903,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1863,(R Z5724 u32 32),Z1863,Z1863⟩,⟨(R u113 Z2719 113),Z7513,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3976,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1172,(R Z5020 u36 36),Z1172,Z1172⟩,⟨(R u120 Z2076 120),Z6136,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u124 Z2984 124)⟩,⟨⟨(R Z401 u80 80),(R (R Z4280 u20 20) u84 84),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1391,Z5181,Z1391,Z1391⟩,⟨(R u109 Z2320 109),Z6548,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3216⟩,⟨⟨(R u79 Z551 79),Z4742,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1552,(R Z5464 u36 36),Z1552,Z1552⟩,⟨(R u113 Z2511 113),(R Z6947 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z954,(R (R (R Z4941 u20 20) u32 32) u84 84),Z954,Z954⟩,⟨Z1936,(R Z5781 u36 36),Z1936,Z1936⟩,⟨(R u120 Z2775 120),Z7544,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z285,Z4051,Z285,Z285⟩,⟨(R (R (R Z1227 u20 20) u32 32) u56 56),(R (R Z5081 u20 20) u84 84),(R (R (R Z1227 u20 20) u32 32) u56 56),(R (R (R Z1227 u20 20) u32 32) u56 56)⟩,⟨(R u44 Z2151 44),Z6220,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u124 Z3028 124)⟩,⟨⟨Z466,(R Z4379 u32 32),Z466,Z466⟩,⟨Z1416,(R (R Z5343 u20 20) u84 84),Z1416,Z1416⟩,⟨(R u109 Z2356 109),Z6612,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R u16 Z576 16),(R (R Z4792 u20 20) u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1654 u88 88),(R Z5536 u32 32),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2531 49),(R Z6981 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),Z4965,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1972,(R Z5984 u88 88),Z1972,Z1972⟩,⟨(R u120 Z2869 120),Z7775,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u39 Z310 39),Z4095,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1328,Z5106,Z1328,Z1328⟩,⟨(R u44 Z2191 44),Z6408,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u124 Z3085 124)⟩,⟨⟨Z497,(R Z4528 u32 32),Z497,Z497⟩,⟨(R u29 Z1472 29),(R (R (R Z5376 u20 20) u36 36) u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2394 45),Z6692,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3317⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4825,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1733 u36 36),(R Z5607 u32 32),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2579 49),Z7054,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R Z4862 u36 36),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R Z1814 u103 103),Z5701,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z7312,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R Z188 u84 84),Z3879,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1145 u88 88),(R (R Z5002 u32 32) u36 36),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2030,Z6080,Z2030,Z2030⟩,Z2942⟩,⟨⟨Z366,Z4164,Z366,Z366⟩,⟨Z1359,(R Z5147 u32 32),Z1359,Z1359⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),Z6496,(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,Z3158⟩,⟨⟨(R Z537 u15 15),Z4651,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u29 Z1509 29),Z5441,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6889 u88 88),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z905 u20 20),Z4908,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1868 u108 108),(R Z5737 u32 32),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2742,Z7523,Z2742,Z2742⟩⟩,⟨⟨Z261,Z4003,Z261,Z261⟩,⟨Z1192,Z5028,Z1192,Z1192⟩,⟨(R u109 Z2110 109),Z6156,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z2988 124)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4294 u20 20) u84 84),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1400,(R (R (R Z5317 u20 20) u36 36) u84 84),Z1400,Z1400⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6564,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3242⟩,⟨⟨(R u79 Z557 79),(R (R Z4752 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1568 29),Z5493,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),Z6954,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z960 u20 20),(R (R Z4946 u20 20) u84 84),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1945,Z5800,Z1945,Z1945⟩,⟨Z2785,Z7562,Z2785,Z2785⟩⟩,⟨⟨Z289,Z4063,Z289,Z289⟩,⟨(R u93 Z1281 93),(R (R Z5087 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2170,Z6232,Z2170,Z2170⟩,(R u124 Z3032 124)⟩,⟨⟨Z475,(R Z4430 u36 36),Z475,Z475⟩,⟨Z1440,(R (R Z5354 u20 20) u84 84),Z1440,Z1440⟩,⟨(R u109 Z2360 109),Z6625,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u120 Z3299 120)⟩,⟨⟨(R u44 Z580 44),(R (R Z4798 u20 20) u84 84),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5546 u36 36),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),Z6995,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3843,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),Z4973,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1976,Z6000,Z1976,Z1976⟩,⟨(R u120 Z2877 120),Z7811,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u79 Z331 79),Z4104,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,Z5114,Z1341,Z1341⟩,⟨Z2206,Z6428,Z2206,Z2206⟩,(R u124 Z3093 124)⟩,⟨⟨Z501,(R Z4547 u32 32),Z501,Z501⟩,⟨(R u93 Z1484 93),(R (R Z5383 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6705,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3321⟩,⟨⟨Z671,Z4832,Z671,Z671⟩,⟨Z1749,Z5633,Z1749,Z1749⟩,⟨(R u49 Z2590 49),Z7085,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z714,Z4842,Z714,Z714⟩,⟨Z1760,(R Z5657 u32 32),Z1760,Z1760⟩,⟨(R u113 Z2605 113),Z7093,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3856,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1108,(R Z4980 u32 32),Z1108,Z1108⟩,⟨(R u39 Z1987 39),Z6024,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7848,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z353,(R (R Z4126 u20 20) u84 84),Z353,Z353⟩,⟨Z1347,(R Z5128 u36 36),Z1347,Z1347⟩,⟨Z2235,Z6448,Z2235,Z2235⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z507,(R Z4563 u36 36),Z507,Z507⟩,⟨(R u93 Z1490 93),(R (R Z5402 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6718,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u16 Z795 16),Z4874,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1848,(R (R Z5712 u32 32) u36 36),Z1848,Z1848⟩,⟨(R u124 Z2662 124),Z7497,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z193 u84 84),Z3884,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1151,(R Z5010 u32 32),Z1151,Z1151⟩,⟨(R u120 Z2068 120),Z6096,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R Z2968 u60 60)⟩,⟨⟨Z372,Z4187,Z372,Z372⟩,⟨Z1380,Z5159,Z1380,Z1380⟩,⟨(R u45 Z2312 45),Z6520,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3203⟩,⟨⟨(R u79 Z543 79),Z4733,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u93 Z1530 93),(R (R Z5454 u32 32) u36 36),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2496 49),Z6908,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3729,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z928,Z4915,Z928,Z928⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5746 u32 32),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u120 Z2762 120),Z7535,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z270,(R Z4012 u36 36),Z270,Z270⟩,⟨(R Z1197 u88 88),Z5056,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2133,(R Z6188 u88 88),Z2133,Z2133⟩,Z3012⟩,⟨⟨(R u65 Z434 65),Z4319,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R (R (R Z5330 u20 20) u36 36) u84 84),Z1407,Z1407⟩,⟨(R u45 Z2333 45),Z6584,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3264⟩,⟨⟨(R u44 Z569 44),Z4762,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1590 93),(R Z5521 u32 32),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z6970,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3795,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z983 u84 84),Z4953,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1957,Z5852,Z1957,Z1957⟩,⟨(R u120 Z2817 120),(R Z7677 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z294,Z4076,Z294,Z294⟩,⟨Z1304,Z5095,Z1304,Z1304⟩,⟨(R Z2183 u108 108),Z6272,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3043⟩,⟨⟨Z483,(R Z4474 u36 36),Z483,Z483⟩,⟨(R u124 Z1449 124),(R (R (R Z5366 u20 20) u32 32) u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2365 109),Z6672,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u120 Z3304 120)⟩,⟨⟨(R u44 Z585 44),Z4812,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5588 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z7008,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z721 u77 77) u80 80),(R Z4852 u32 32),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1765,(R Z5663 u36 36),Z1765,Z1765⟩,⟨(R u113 Z2615 113),Z7206,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3868,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1120,Z4985,Z1120,Z1120⟩,⟨(R u39 Z1995 39),Z6052,(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R u49 Z2895 49)⟩,⟨⟨Z359,(R Z4147 u32 32),Z359,Z359⟩,⟨Z1351,Z5137,Z1351,Z1351⟩,⟨(R Z2239 u108 108),(R Z6464 u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z511,(R Z4583 u36 36),Z511,Z511⟩,⟨(R u93 Z1497 93),(R (R Z5411 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6726,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4888,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1856,(R Z5719 u32 32),Z1856,Z1856⟩,⟨Z2705,(R Z7509 u88 88),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z221 65),Z3892,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1156,(R Z5015 u36 36),Z1156,Z1156⟩,⟨(R u120 Z2073 120),Z6120,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u124 Z2976 124)⟩,⟨⟨Z386,(R (R (R Z4270 u20 20) u32 32) u84 84),Z386,Z386⟩,⟨Z1386,Z5176,Z1386,Z1386⟩,⟨(R u109 Z2316 109),Z6533,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3208⟩,⟨⟨Z547,Z4738,Z547,Z547⟩,⟨(R u93 Z1534 93),(R Z5459 u32 32),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),(R Z6920 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z933 u84 84),(R (R Z4938 u20 20) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1920 u103 103),(R Z5773 u36 36),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2772 120),Z7541,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z281,Z4044,Z281,Z281⟩,⟨(R (R (R Z1223 u20 20) u32 32) u56 56),(R (R (R Z5077 u20 20) u32 32) u84 84),(R (R (R Z1223 u20 20) u32 32) u56 56),(R (R (R Z1223 u20 20) u32 32) u56 56)⟩,⟨Z2146,Z6204,Z2146,Z2146⟩,(R Z3020 u60 60)⟩,⟨⟨(R u65 Z447 65),Z4347,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,(R (R Z5339 u20 20) u84 84),Z1411,Z1411⟩,⟨(R u45 Z2337 45),Z6599,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u124 Z3291 124)⟩,⟨⟨Z573,(R (R (R Z4788 u20 20) u32 32) u84 84),Z573,Z573⟩,⟨(R u93 Z1594 93),(R (R Z5532 u32 32) u36 36),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),(R Z6976 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3806,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,Z4957,Z988,Z988⟩,⟨Z1967,Z5964,Z1967,Z1967⟩,⟨(R Z2839 u103 103),Z7747,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z298,(R Z4084 u36 36),Z298,Z298⟩,⟨Z1322,Z5103,Z1322,Z1322⟩,⟨Z2187,Z6372,Z2187,Z2187⟩,(R u124 Z3080 124)⟩,⟨⟨Z491,(R Z4519 u32 32),Z491,Z491⟩,⟨(R u124 Z1458 124),(R (R (R Z5372 u20 20) u32 32) u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6683,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z605,Z4817,Z605,Z605⟩,⟨Z1712,(R Z5602 u32 32),Z1712,Z1712⟩,⟨(R u49 Z2576 49),Z7029,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4858 u32 32),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1800,(R Z5670 u36 36),Z1800,Z1800⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z7286,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z180,Z3876,Z180,Z180⟩,⟨(R Z1142 u88 88),(R Z4992 u36 36),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z2001 39),Z6068,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u113 Z2928 113)⟩,⟨⟨Z363,Z4155,Z363,Z363⟩,⟨Z1356,(R Z5142 u32 32),Z1356,Z1356⟩,⟨(R u44 Z2246 44),(R Z6484 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z533 u15 15),Z4615,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u29 Z1506 29),Z5429,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6876,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4905 u20 20) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1865 u108 108),(R Z5732 u32 32),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2720 113),Z7514,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3979,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1186,Z5022,Z1186,Z1186⟩,⟨Z2083,Z6140,Z2083,Z2083⟩,(R u124 Z2985 124)⟩,⟨⟨(R Z402 u88 88),(R (R Z4288 u20 20) u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1394,Z5182,Z1394,Z1394⟩,⟨(R u109 Z2322 109),Z6552,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3234⟩,⟨⟨Z554,Z4745,Z554,Z554⟩,⟨Z1553,(R Z5468 u36 36),Z1553,Z1553⟩,⟨(R u113 Z2513 113),Z6950,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3456⟩⟩,⟨⟨⟨Z87,Z3741,Z87,Z87⟩,⟨(R Z957 u20 20),(R (R (R Z4942 u20 20) u36 36) u84 84),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1937,(R Z5782 u36 36),Z1937,Z1937⟩,⟨(R u120 Z2776 120),Z7545,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z286,Z4052,Z286,Z286⟩,⟨(R u29 Z1255 29),(R (R Z5082 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2152 44),Z6224,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u124 Z3029 124)⟩,⟨⟨Z469,Z4395,Z469,Z469⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5345 u20 20) u84 84),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2357 109),Z6616,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u16 Z577 16),(R (R Z4793 u20 20) u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1655 u80 80),(R Z5537 u32 32),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),Z6983,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),Z4966,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1973,Z5988,Z1973,Z1973⟩,⟨(R u120 Z2871 120),Z7789,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z321 u15 15),Z4096,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1330,Z5108,Z1330,Z1330⟩,⟨(R u44 Z2197 44),Z6412,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u124 Z3087 124)⟩,⟨⟨Z498,(R Z4531 u32 32),Z498,Z498⟩,⟨(R u29 Z1473 29),(R (R (R Z5377 u20 20) u36 36) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6696,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3318⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4827 u32 32),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1734 u36 36),(R Z5612 u36 36),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2587 49),Z7082,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 (R Z776 u77 77) 79),(R Z4863 u36 36),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1815,Z5707,Z1815,Z1815⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z7314,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z189,Z3880,Z189,Z189⟩,⟨Z1146,(R Z5003 u32 32),Z1146,Z1146⟩,⟨(R u39 Z2032 39),Z6081,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2946⟩,⟨⟨(R u16 Z367 16),Z4167,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1360,(R Z5151 u36 36),Z1360,Z1360⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),Z6500,(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,Z3169⟩,⟨⟨(R Z538 u15 15),Z4667,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u29 Z1510 29),(R Z5443 u32 32),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2490 49),Z6892,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z906 u20 20),(R Z4910 u32 32),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1869 u108 108),(R Z5738 u32 32),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2751,Z7527,Z2751,Z2751⟩⟩,⟨⟨Z262,Z4004,Z262,Z262⟩,⟨Z1193,Z5036,Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z6164,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2989⟩,⟨⟨Z406,(R (R Z4295 u20 20) u84 84),Z406,Z406⟩,⟨Z1402,(R (R Z5320 u20 20) u84 84),Z1402,Z1402⟩,⟨Z2329,Z6565,Z2329,Z2329⟩,Z3259⟩,⟨⟨Z562,Z4754,Z562,Z562⟩,⟨(R u93 Z1580 93),Z5497,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),(R Z6959 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z962,(R (R Z4947 u20 20) u84 84),Z962,Z962⟩,⟨Z1946,Z5801,Z1946,Z1946⟩,⟨Z2787,Z7611,Z2787,Z2787⟩⟩,⟨⟨Z290,Z4064,Z290,Z290⟩,⟨(R u93 Z1286 93),Z5089,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,(R Z6248 u88 88),Z2171,Z2171⟩,(R u124 Z3033 124)⟩,⟨⟨Z478,Z4447,Z478,Z478⟩,⟨Z1442,(R (R Z5357 u20 20) u84 84),Z1442,Z1442⟩,⟨(R u109 Z2361 109),Z6656,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3300⟩,⟨⟨(R u44 Z581 44),(R Z4802 u32 32),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5566,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z6996,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1091,Z4974,Z1091,Z1091⟩,⟨(R u39 Z1978 39),Z6008,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2878 120),Z7835,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u79 Z334 79),Z4115,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1342,(R Z5116 u32 32),Z1342,Z1342⟩,⟨Z2209,Z6432,Z2209,Z2209⟩,(R u124 Z3096 124)⟩,⟨⟨Z502,(R Z4548 u32 32),Z502,Z502⟩,⟨(R u93 Z1485 93),(R (R Z5389 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2420 109),Z6707,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3323⟩,⟨⟨(R u16 Z682 16),Z4833,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1751,Z5641,Z1751,Z1751⟩,⟨(R u49 Z2591 49),Z7086,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28861 ok28861)
