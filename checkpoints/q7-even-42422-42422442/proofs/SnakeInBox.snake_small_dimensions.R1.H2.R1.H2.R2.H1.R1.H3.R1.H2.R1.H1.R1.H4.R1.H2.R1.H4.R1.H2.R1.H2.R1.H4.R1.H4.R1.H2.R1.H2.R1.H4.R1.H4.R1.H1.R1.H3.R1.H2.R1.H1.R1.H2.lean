import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s32493 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 1107967979624644630) (lf 57349)) (node (lf 11068532865973856059404) (lf 116553869934608) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1925323) (lf 9371864819434403758126) (lf 1925323) (lf 1925323)) (node (lf 16040943791) (lf 16845766726) (lf 16040943791) (lf 16040943791))) (node (node (lf 40133315338247) (lf 109962102112272) (lf 1098969576328708134) (lf 40133315338247)) (node (lf 64325255864341) (lf 1144050653250650128) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 9298122893429356281928) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975031351) (lf 1108013062084804712) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7748434236364146507923) (lf 112163272884264) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 819754091852234782) (lf 12416639157) (lf 12416639157)) (node (lf 6241755165) (lf 1098963530357309448) (lf 6241755165) (lf 6241755165)) (node (lf 1139548161054703836) (lf 8707745983091911983112) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1400995) (lf 1116992774085738550) (lf 1400995) (lf 1400995)) (node (lf 104466222612656) (lf 963886874261880872) (lf 104466222612656) (lf 104466222612656)) (node (lf 1892455) (lf 1098963531162615828) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 8707610878401625505806) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204363) (lf 3162467) (lf 7231952429390097743908) (lf 1204363)) (node (lf 6936768500368374268044) (lf 963864884028997648) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 819754094670823476) (lf 130306155323589) (lf 130306155323589)) (node (lf 1990771) (lf 138001057890360) (lf 1990771) (lf 1990771))) (node (node (lf 5033287691) (lf 138551552344080) (lf 127555160834118) (lf 5033287691)) (node (lf 134702322458773) (lf 95663954444316) (lf 134702322458773) (lf 134702322458773)) (node (lf 135254830145746) (lf 1144026463994642508) (lf 135254830145746) (lf 135254830145746)) (node (lf 140204310421687) (lf 6051171642093026263048) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 30238650327059) (lf 900814494413422636) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548467) (lf 112156629106718) (lf 1548467) (lf 1548467)) (node (lf 6510338129) (lf 137998105100300) (lf 6510338129) (lf 6510338129)) (node (lf 8523849825) (lf 6051207673089068548108) (lf 8523849825) (lf 8523849825))) (node (node (lf 1026919682631049378) (lf 1144026463994478659) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111747322053) (lf 9150368781461153497132) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781927) (lf 1062934734277804054) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 6051207677487115059220) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 1098968476817080356) (lf 4630814725)) (node (lf 131403519221931) (lf 1144013269854748688) (lf 131403519221931) (lf 131403519221931)) (node (lf 16040730767) (lf 1135006070466150452) (lf 16040730767) (lf 16040730767)) (node (lf 68727329300565) (lf 1130531062973005892) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 94567463469188) (lf 6442999836) (lf 8781695115361749106744) (lf 94567463469188)) (node (lf 65424633159703) (lf 954875276826345500) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549304248285167688) (lf 9298276023513268551766) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 8121147449) (lf 6789140484234552836104) (lf 8121147449) (lf 8121147449))) (node (node (lf 12416376981) (lf 878300895061114926) (lf 12416376981) (lf 12416376981)) (node (lf 4094074925) (lf 1144050653250650142) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 1130494775464869902) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 1044931879969292300) (lf 3326211) (lf 3326211))) (node (node (lf 31338833174565) (lf 1135024762163740739) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504384708614) (lf 7896125292435443646508) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 90168208441380) (lf 16040960235) (lf 16040960235)) (node (lf 3424565) (lf 8560036929110215540756) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 1098975077242667046) (lf 4764803079)) (node (lf 11879694508) (lf 112156629106704) (lf 11879694508) (lf 11879694508)) (node (lf 14027432137) (lf 9150548930943806783542) (lf 14027432137) (lf 14027432137)) (node (lf 139104664461525) (lf 138004682096710) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 95667109314694) (lf 117653516083230) (lf 95667109314694) (lf 95667109314694)) (node (lf 7010591510958326464662) (lf 139646433230876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 747682759421771784) (lf 1827019) (lf 1827019)) (node (lf 136905708437688) (lf 882802293115224072) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10478164998020038606868) (lf 1144009971319988270) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 918834384642424872) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 1130494775867523092) (lf 7315693637) (lf 7315693637)) (node (lf 3440913) (lf 6051207674188580175886) (lf 3440913) (lf 3440913))) (node (node (lf 7181033515) (lf 1135043453861691459) (lf 7181033515) (lf 7181033515)) (node (lf 7047094345) (lf 9372062976718496792620) (lf 7047094345) (lf 7047094345)) (node (lf 130307497500845) (lf 91269867552806) (lf 130307497500845) (lf 130307497500845)) (node (lf 3506491) (lf 738672806958759958) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286727) (lf 3424597) (lf 7231871364596804927524) (lf 286727)) (node (lf 130304007577771) (lf 139646432690192) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710733) (lf 9371900848231422787630) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114718383) (lf 138004279984232) (lf 17114718383) (lf 17114718383))) (node (node (lf 9740061023700435124228) (lf 116553870237712) (lf 8707908129171172032550) (lf 9740061023700435124228)) (node (lf 93091568025198314593337364) (lf 136347495153692) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 9298276015816687157320) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113039213253971785714155574) (lf 1099008061853302892) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 29139004465157) (lf 6442778659) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711622839) (lf 1116991671687872542) (lf 16711622839) (lf 16711622839)) (node (lf 16980353229) (lf 698136016963354636) (lf 16980353229) (lf 16980353229)) (node (lf 9335178535360133824700) (lf 1062924286098456584) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 29139809902597) (lf 963880277192015907) (lf 29139809902597) (lf 29139809902597)) (node (lf 680003) (lf 1144030862041055272) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 738675561106538518) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 1044931880103510030) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597587) (lf 3178857) (lf 8707691955289546227748) (lf 1597587)) (node (lf 8707709974640019669132) (lf 819750793317302288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 9371846808334429126708) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443662547) (lf 1130531062167699512) (lf 16443662547) (lf 16443662547))) (node (node (lf 7453250302387237781643) (lf 94568939094044) (lf 1044949474571255888) (lf 7453250302387237781643)) (node (lf 9002839869819446395028) (lf 954862082686615580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135254830145686) (lf 9150548947436481200212) (lf 135254830145686) (lf 135254830145686)) (node (lf 135805189939383) (lf 6051198663690790535176) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10256632915856606773254) (lf 954870334929666092) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564851) (lf 116554675683358) (lf 1564851) (lf 1564851)) (node (lf 794705) (lf 1062934733606715404) (lf 794705) (lf 794705)) (node (lf 1024121) (lf 6789140486433576091660) (lf 1024121) (lf 1024121))) (node (node (lf 1368103) (lf 963886874261880899) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 7896017206044386557996) (lf 125907571875973) (lf 125907571875973)) (node (lf 108807751456828358694338600) (lf 1130537656955863062) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309867) (lf 6789140490831622602772) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3277173) (lf 8781587017975575740452) (lf 13221568645)) (node (lf 105015240155279) (lf 1116992771199516688) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978771065159822) (lf 9372080995515052818484) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 112434676557187076642734132) (lf 1130534361507938372) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 918828891447050372) (lf 138546787147804) (lf 936856480001867844) (lf 918828891447050372)) (node (lf 93696104730988573316399126) (lf 1144026463994478620) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761931) (lf 1144050653250650208) (lf 761931) (lf 761931)) (node (lf 66528306077753) (lf 8560027915313891016712) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1220745) (lf 954870335063883822) (lf 1220745) (lf 1220745)) (node (lf 8389107757) (lf 1144008871808172072) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 85221681184782) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 7674674273965792755724) (lf 3178761) (lf 3178761))) (node (node (lf 57728185999399) (lf 1144031966183538774) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 9371864818334892130348) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 1044925283906158628) (lf 1941613) (lf 1941613)) (node (lf 3408183) (lf 828743699994705940) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617434119) (lf 3441023) (lf 7674674288259443916838) (lf 2617434119)) (node (lf 12148170899) (lf 116554675683344) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 1144014369366736950) (lf 16309199059) (lf 16309199059)) (node (lf 9298276040563618513076) (lf 1130531063778312272) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 44531361882121) (lf 136352529055774) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 100059182333982) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 828747552714588168) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 1071953477465128968) (lf 1024123) (lf 1024123))) (node (node (lf 10551816850382935736334) (lf 963877534721294388) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564847) (lf 918844280247222312) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 1130504671472320532) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 6789140487533087719438) (lf 3178773) (lf 3178773))) (node (node (lf 15772000427) (lf 1144050657881211000) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 810743596881182766) (lf 114912455598217) (lf 114912455598217)) (node (lf 1067481769849749676) (lf 1130531060959739942) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3195205) (lf 9002749780780306956310) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 8707610890496253411364) (lf 1138821)) (node (lf 97318390243469) (lf 6442778640) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 9371909855430677545006) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976913) (lf 138004682637422) (lf 7449976913) (lf 7449976913))) (node (node (lf 9740205152083120300038) (lf 6442737680) (lf 936849889374634040) (lf 9740205152083120300038)) (node (lf 99517816152213) (lf 116553870016540) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 9150539935839179931724) (lf 1761367) (lf 1761367)) (node (lf 136905775538359) (lf 1130537662861443182) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12147925139) (lf 138549404860456) (lf 12147925139) (lf 12147925139)) (node (lf 2039993) (lf 963870381587218462) (lf 2039993) (lf 2039993)) (node (lf 8523620447) (lf 747682759690207244) (lf 8523620447) (lf 8523620447)) (node (lf 140204310388959) (lf 9003074032256896827400) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88253503491431971867082756) (lf 954875276826345539) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 1144031961552699432) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 138000521674774) (lf 7986798663) (lf 7986798663)) (node (lf 3195173) (lf 9002839848374808018958) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 882795691616272420) (lf 1409359877)) (node (lf 61026049777679) (lf 1135002771930857488) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 954862083492184116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16309182643) (lf 1130534360702631992) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559941) (lf 100066497314844) (lf 7674728341350577111096) (lf 15944059559941)) (node (lf 31339772796967) (lf 1144013269854748700) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120885333) (lf 1135023662652194900) (lf 8120885333) (lf 8120885333)) (node (lf 9372058511608756486326) (lf 7231790284410349322248) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12282159251) (lf 1116987276527599660) (lf 12282159251) (lf 12282159251)) (node (lf 1466539) (lf 117654187327518) (lf 1466539) (lf 1466539)) (node (lf 942183) (lf 1130537656284774412) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 8707601870102859120652) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120685952352403462) (lf 1135023662652096579) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7822338331541218279556) (lf 9371756731943835041836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136355080093924) (lf 96768030367780) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457325) (lf 8560027921910960783380) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3277175) (lf 9076861023945032040484) (lf 11074183301)) (node (lf 131403384971431) (lf 954873077803057168) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510223437) (lf 9150485880549023481910) (lf 6510223437) (lf 6510223437)) (node (lf 139104664576213) (lf 1130538759554515012) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 17043571204103) (lf 10939072542) (lf 9076861041537218084932) (lf 17043571204103)) (node (lf 135802102669479) (lf 1135023662652096540) (lf 135802102669479) (lf 135802102669479)) (node (lf 680011) (lf 698134917183275016) (lf 680011) (lf 680011)) (node (lf 991289) (lf 6789149491433807593480) (lf 991289) (lf 991289))) (node (node (lf 101165137297544) (lf 95668451147822) (lf 101165137297544) (lf 101165137297544)) (node (lf 2072765) (lf 1144009971319816232) (lf 2072765) (lf 2072765)) (node (lf 1990819) (lf 1062934733740933134) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 9002839847275296391180) (lf 3293449) (lf 3293449))) (node (node (lf 57727112224777) (lf 138549404860512) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047028807) (lf 9371900847131911159852) (lf 7047028807) (lf 7047028807)) (node (lf 8389500973) (lf 1107975678689460260) (lf 8389500973) (lf 8389500973)) (node (lf 3211577) (lf 8781478922788425629716) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10134560903) (lf 10938974224) (lf 9002839861568947552294) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 117654187327504) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 7822338331533634011208) (lf 1744981) (lf 1744981)) (node (lf 9298276040562678857908) (lf 1130537660848177232) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1225023080250834952) (lf 139651063988254) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 66524279136309) (lf 139646432772126) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956932425629850) (lf 85221278531592) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 7674674271766769500168) (lf 2089211) (lf 2089211))) (node (node (lf 86441664369572064459407374) (lf 1135006073083625524) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325167) (lf 1117002666804314152) (lf 17114325167) (lf 17114325167)) (node (lf 15638241445) (lf 137998641971220) (lf 15638241445) (lf 15638241445)) (node (lf 3162391) (lf 8560027918612425900046) (lf 3162391) (lf 3162391))) (node (node (lf 1417261) (lf 98959536390160) (lf 1417261) (lf 1417261)) (node (lf 114362699776136) (lf 7896026214343152943150) (lf 114362699776136) (lf 114362699776136)) (node (lf 1957999) (lf 1130537658029604902) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 828759098526203926) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 936845490522816548) (lf 1138823)) (node (lf 103915460010125) (lf 810742494416699408) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 9298276001523035996206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315726417) (lf 138005219508342) (lf 7315726417) (lf 7315726417))) (node (node (lf 109960357789828) (lf 136350381572112) (lf 1098979475960266808) (lf 109960357789828)) (node (lf 101716973625493) (lf 963864884028997660) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839052823) (lf 9298122895628379537484) (lf 5839052823) (lf 5839052823)) (node (lf 136905775440087) (lf 5534653800828964536328) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14295670933) (lf 139651063988264) (lf 14295670933) (lf 14295670933)) (node (lf 516139) (lf 109957605818398) (lf 516139) (lf 516139)) (node (lf 8523603999) (lf 828739301008433164) (lf 8523603999) (lf 8523603999)) (node (lf 1148555359906676926) (lf 8559928838321111941132) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 99517413499013) (lf 1117004865827602499) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926090784102505085681668) (lf 1135043453861691432) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 1130511268676403222) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 1062927584633339918) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 936838887815823396) (lf 2483134469)) (node (lf 11142328850567594852366) (lf 954862082686615568) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854109071898083468) (lf 9150548929844295155764) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329415221) (lf 107762541969476) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 42334217805837) (lf 117653515821084) (lf 8560226100085774745656) (lf 42334217805837)) (node (lf 65424767508519) (lf 963880277192015900) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120967253) (lf 9372081013107238862932) (lf 8120967253) (lf 8120967253)) (node (lf 8121147497) (lf 6789077433839769534472) (lf 8121147497) (lf 8121147497))) (node (node (lf 14429905047) (lf 1144008874291871788) (lf 14429905047) (lf 14429905047)) (node (lf 2056363) (lf 136347495694366) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 738668406630473742) (lf 1925349) (lf 1925349)) (node (lf 3260675) (lf 6789149493632830849036) (lf 3260675) (lf 3260675))) (node (node (lf 1035927981531652258) (lf 117658683703382) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736550504451858498) (lf 900814489917128748) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 136355080077512) (lf 1130504672546062372) (lf 136355080077512) (lf 136355080077512)) (node (lf 3457327) (lf 792724803814735892) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3219847) (lf 936845490657034278) (lf 1105927)) (node (lf 8781505959783715651750) (lf 1135017065582231568) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750363153) (lf 9371864823832450269238) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028021) (lf 138004279394374) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9961376916589078724614) (lf 100066497314846) (lf 9076861048134287851600) (lf 9961376916589078724614)) (node (lf 135801968418967) (lf 1135024762163740700) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810635) (lf 1130484879457419272) (lf 1810635) (lf 1810635)) (node (lf 136905775456441) (lf 8560036922513145774088) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269907) (lf 1116999921649516590) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 98962489376808) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 698140415546802196) (lf 7852597349) (lf 7852597349)) (node (lf 3211535) (lf 6051198666989325418510) (lf 3211535) (lf 3211535))) (node (node (lf 1400875) (lf 139648916504672) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 1116987273641721900) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639725) (lf 828753601303609382) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359035) (lf 6125057705276382412822) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 95668450738192) (lf 936839987327451174) (lf 11208417415)) (node (lf 64325255864371) (lf 136347495694352) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852433429) (lf 9150539933640156676168) (lf 7852433429) (lf 7852433429)) (node (lf 66528440148023) (lf 1071984265065775208) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14161191059) (lf 109962102112296) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289750364200) (lf 1144008871808172062) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6510321693) (lf 1130531058946473992) (lf 6510321693) (lf 6510321693)) (node (lf 8389566573) (lf 9002839845076273135624) (lf 8389566573) (lf 8389566573))) (node (node (lf 352291) (lf 963870386754863158) (lf 352291) (lf 352291)) (node (lf 12685090993) (lf 112156629106728) (lf 12685090993) (lf 12685090993)) (node (lf 16443547845) (lf 1062934734143586324) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 792724803412082702) (lf 3391773) (lf 3391773))) (node (node (lf 59926403915789) (lf 6442680336) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181279307) (lf 900815589428756526) (lf 7181279307) (lf 7181279307)) (node (lf 8523735087) (lf 138001058758712) (lf 8523735087) (lf 8523735087)) (node (lf 3293511) (lf 9002839852772854530070) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3539277) (lf 9076861016248450646038) (lf 90117)) (node (lf 11068532865973856010252) (lf 6442696720) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1663115) (lf 954858784957300782) (lf 1663115) (lf 1663115)) (node (lf 17114718439) (lf 114361021718608) (lf 17114718439) (lf 17114718439))) (node (node (lf 22541129293829) (lf 109964249595920) (lf 1107976775717666854) (lf 22541129293829)) (node (lf 64324987297813) (lf 1144052852273938448) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 1117002666804510792) (lf 134704470204565) (lf 134704470204565)) (node (lf 113039213253971786519593046) (lf 1130538761970434152) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1220629) (lf 116553870016547) (lf 1220629) (lf 1220629)) (node (lf 136901614297269) (lf 954862082686615582) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369885) (lf 1130537656016338952) (lf 8389369885) (lf 8389369885)) (node (lf 1139548161054703804) (lf 9002893888271801679880) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1466531) (lf 1135007172595253302) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 116554675683368) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 1130537656821645332) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 9002758783581515202574) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335435) (lf 3195235) (lf 828752496087728164) (lf 1335435)) (node (lf 8707709976289488486564) (lf 94564442800144) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 9297978767246163886132) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986913395) (lf 936849887965347896) (lf 7986913395) (lf 7986913395))) (node (node (lf 9597722763) (lf 139646432993296) (lf 130853695766598) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 1116988373152940060) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122060220809366) (lf 9298276018015710412876) (lf 122060220809366) (lf 122060220809366)) (node (lf 140204310323415) (lf 792711608869699592) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 47830836371475) (lf 918828892922937388) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548459) (lf 1117004865827602462) (lf 1548459) (lf 1548459)) (node (lf 794719) (lf 1130517865075179532) (lf 794719) (lf 794719)) (node (lf 1040505) (lf 6789077436038792790028) (lf 1040505) (lf 1040505))) (node (node (lf 1026915284114751620) (lf 1144026468625399884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840344261) (lf 9371729710346070769708) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 1130533258909286422) (lf 1908841) (lf 1908841)) (node (lf 3375401) (lf 6789077440436839301140) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9463472261) (lf 3539313) (lf 1107975676206039076) (lf 9463472261)) (node (lf 105015240155303) (lf 918834384642424848) (lf 105015240155303) (lf 105015240155303)) (node (lf 130856783577290) (lf 1144013269855109172) (lf 130856783577290) (lf 130856783577290)) (node (lf 68727329169461) (lf 1062957274601717828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112159649513604) (lf 13087014940) (lf 9003056044246666379320) (lf 112159649513604)) (node (lf 93694038668630720082395158) (lf 963882476215304220) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549304248956272712) (lf 9372062999808240975958) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 8121131113) (lf 7231862342004387381256) (lf 8121131113) (lf 8121131113))) (node (node (lf 1237129) (lf 878301994572759086) (lf 1237129) (lf 1237129)) (node (lf 4094074909) (lf 1144052852273938462) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 96767426281486) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 1062946278478807052) (lf 3350935) (lf 3350935))) (node (node (lf 22542605918217) (lf 1135024766928781398) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 918828888426643500) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 137999715713060) (lf 15906726091) (lf 15906726091)) (node (lf 3473717) (lf 828759098391986196) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1543626759) (lf 3359103) (lf 1107982276497424422) (lf 1543626759)) (node (lf 1466419) (lf 1117004865827602448) (lf 1466419) (lf 1466419)) (node (lf 14027423944) (lf 9371909859828724056118) (lf 14027423944) (lf 14027423944)) (node (lf 139104664461493) (lf 138005084799046) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9346855575561) (lf 117660831105054) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 1135043453861691420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 1130494775062216712) (lf 2056415) (lf 2056415)) (node (lf 1121531563521933496) (lf 96766150623240) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10478164998020038606860) (lf 1144021519413788718) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341871) (lf 100062001020968) (lf 8523341871) (lf 8523341871)) (node (lf 7315693605) (lf 96767426330644) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 675618014128947214) (lf 3457297) (lf 3457297))) (node (node (lf 90068884478223274941366282) (lf 1135043458626453624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436416009) (lf 9372080991117006307372) (lf 5436416009) (lf 5436416009)) (node (lf 139104127393965) (lf 137999849930790) (lf 139104127393965) (lf 139104127393965)) (node (lf 3350935) (lf 7674584207470803320854) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548871) (lf 3539285) (lf 747687702794911780) (lf 548871)) (node (lf 95119232770189) (lf 100059182333968) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 963865984212058158) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144045712696983726) (lf 129754184507500) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9740205138888510980100) (lf 116561319460880) (lf 9076861025044543668262) (lf 9740205138888510980100)) (node (lf 93091568025196665124454420) (lf 139646432690204) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098995421161226388) (lf 9372062992111659581512) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113039213249465437307715638) (lf 1130537662727225452) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 46732801187861) (lf 10939531304) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515701) (lf 1135006070465789982) (lf 1515701) (lf 1515701)) (node (lf 138553297895628) (lf 698139315498287116) (lf 138553297895628) (lf 138553297895628)) (node (lf 2089087) (lf 8560226073697495678984) (lf 2089087) (lf 2089087))) (node (node (lf 55528894308389) (lf 963880284506996808) (lf 55528894308389) (lf 55528894308389)) (node (lf 1614019) (lf 117654187327528) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 747682760361295894) (lf 7986864231) (lf 7986864231)) (node (lf 3490079) (lf 7231952417295469838350) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 8781478931584518651940) (lf 7158066364012550996100)) (node (lf 8707709976289488437388) (lf 963865983540641808) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 918833286473154612) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 1062950677531951160) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 95668450738204) (lf 1071984266475061352) (lf 1155085)) (node (lf 9002857884217955877012) (lf 963869282075574300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 9298122900026426048596) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372063017957968363734) (lf 6124985639985762959368) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10256777031044682629126) (lf 963864884028997667) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564843) (lf 1117009263874179102) (lf 1564843) (lf 1564843)) (node (lf 843877) (lf 1130533258238197772) (lf 843877) (lf 843877)) (node (lf 8389599329) (lf 738667309400621068) (lf 8389599329) (lf 8389599329))) (node (node (lf 30239724216359) (lf 963886881576763476) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377247941) (lf 810742497369554988) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835915977) (lf 1107970730551590934) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375405) (lf 7231862348601457147924) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3309941) (lf 9002947946860493013028) (lf 10000375941)) (node (lf 131404458762415) (lf 1135007169977434128) (lf 131404458762415) (lf 131404458762415)) (node (lf 130856783577230) (lf 7822320307239519846454) (lf 130856783577230) (lf 130856783577230)) (node (lf 139104933028083) (lf 1098986071620747332) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 112161729912964) (lf 138551552344092) (lf 1044942872669372484) (lf 112161729912964)) (node (lf 101717107957927) (lf 963886874261880860) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007709) (lf 1144052852273938528) (lf 1007709) (lf 1007709)) (node (lf 8121131065) (lf 8707601867903835865096) (lf 8121131065) (lf 8121131065))) (node (node (lf 1515669) (lf 963865983540813870) (lf 1515669) (lf 1515669)) (node (lf 8389107741) (lf 900815587817930792) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 137998239318030) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 8560117989505461846028) (lf 3211529) (lf 3211529))) (node (node (lf 57727112241161) (lf 136350381572192) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 7896161321232462676012) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389501035) (lf 1062939682415673380) (lf 8389501035) (lf 8389501035)) (node (lf 3424567) (lf 7674674278363839266836) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764917767) (lf 3473791) (lf 8560118003799113007142) (lf 4764917767)) (node (lf 16308936883) (lf 1117009263874179088) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 9298276005921082507318) (lf 16309215443) (lf 16309215443)) (node (lf 9298276040563618382004) (lf 1062963871671484496) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1224988445433233416) (lf 138546787147806) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653868811560468630) (lf 109955994943518) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 1130504670667014152) (lf 1728667) (lf 1728667)) (node (lf 1040507) (lf 1098975075229401096) (lf 1040507) (lf 1040507))) (node (node (lf 10551960965571011592206) (lf 98966986031156) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2089151) (lf 954873077803057192) (lf 2089151) (lf 2089151)) (node (lf 15906709733) (lf 882790749048438804) (lf 15906709733) (lf 15906709733)) (node (lf 3195157) (lf 7231862345302922264590) (lf 3195157) (lf 3195157))) (node (node (lf 11745452171) (lf 1144052854756982908) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 9150395804158429397038) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930401964) (lf 1062940781927301158) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3260741) (lf 9076536757075279380502) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3293529) (lf 9002758795676143108132) (lf 1204357)) (node (lf 130304007577765) (lf 136347495235600) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 1116988373153349678) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909417) (lf 134152231018612) (lf 909417) (lf 909417))) (node (node (lf 9740205152083120300036) (lf 10939531280) (lf 1044936280431722552) (lf 9740205152083120300036)) (node (lf 134702322573477) (lf 6442778652) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839151127) (lf 9371900864724097204300) (lf 5839151127) (lf 5839151127)) (node (lf 140204444672231) (lf 1108016360619688046) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14295408787) (lf 138551552344104) (lf 14295408787) (lf 14295408787)) (node (lf 499763) (lf 100062001020958) (lf 499763) (lf 499763)) (node (lf 6510338079) (lf 1130494775330652172) (lf 6510338079) (lf 6510338079)) (node (lf 1148555360443678942) (lf 9076861008551869251592) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88255274378863047984037892) (lf 963882476215304259) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 136347495694376) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798631) (lf 828747553654112278) (lf 7986798631) (lf 7986798631)) (node (lf 3260709) (lf 882783596988366862) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483101701) (lf 3178861) (lf 7674728330355460833316) (lf 2483101701)) (node (lf 11142112669538808283150) (lf 1144009971319816208) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707800064226900869260) (lf 9298113875234985246772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224480056519836713138) (lf 1130537659237564472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 24740957921293) (lf 109962102112284) (lf 8560172056890246201400) (lf 24740957921293)) (node (lf 31339772796951) (lf 100062001020956) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510272585) (lf 1144030862041153620) (lf 6510272585) (lf 6510272585)) (node (lf 2039929) (lf 7674512142180183867400) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 1116987273641484332) (lf 14429642899) (lf 14429642899)) (node (lf 1466523) (lf 1117010363385823262) (lf 1466523) (lf 1466523)) (node (lf 843811) (lf 1107970729880502284) (lf 843811) (lf 843811)) (node (lf 3187075) (lf 8781388846397831544844) (lf 3187075) (lf 3187075))) (node (node (lf 100617059360903) (lf 1135023667417153620) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 819749696624312364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108541542600) (lf 96768030105636) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506477) (lf 8707601874500905631764) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221666949) (lf 3309943) (lf 828759099599945766) (lf 13221666949)) (node (lf 105015105872015) (lf 963880277192015888) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750395921) (lf 9298059833138968330294) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664576181) (lf 114359611818054) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 25840603766799) (lf 94568939094046) (lf 1044949469739221062) (lf 25840603766799)) (node (lf 135802102669463) (lf 1144030862041055260) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608356753915930) (lf 1130480481410842632) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121032761) (lf 7231871349203642138632) (lf 8121032761) (lf 8121032761))) (node (node (lf 1269787) (lf 95663954616366) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 900818886352863272) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 1071941932995690510) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 9076626823570268815372) (lf 3326217) (lf 3326217))) (node (node (lf 57728185999369) (lf 138546787385411) (lf 57728185999369) (lf 57728185999369)) (node (lf 4899528713) (lf 963864884700430380) (lf 4899528713) (lf 4899528713)) (node (lf 7315497005) (lf 96768164585510) (lf 7315497005) (lf 7315497005)) (node (lf 3277113) (lf 7674728321559367811092) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208302727) (lf 10939072528) (lf 882796791127900198) (lf 11208302727)) (node (lf 1482805) (lf 1117010363385823248) (lf 1482805) (lf 1482805)) (node (lf 5704933397) (lf 7896125307828606435400) (lf 5704933397) (lf 5704933397)) (node (lf 2023543) (lf 1130538760359821392) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 94568939094056) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136297) (lf 963864884028997662) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 137997836664840) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 8560117987306438590472) (lf 2056435) (lf 2056435))) (node (node (lf 1335331) (lf 1135014320561684532) (lf 1335331) (lf 1335331)) (node (lf 12819308721) (lf 1135017065582231592) (lf 12819308721) (lf 12819308721)) (node (lf 16443613413) (lf 1130517865612050452) (lf 16443613413) (lf 16443613413)) (node (lf 3277079) (lf 8781388847497343172622) (lf 3277079) (lf 3277079))) (node (node (lf 24741897609229) (lf 109955994845200) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476249731208) (lf 819750796135940142) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449960495) (lf 1130538757541249062) (lf 7449960495) (lf 7449960495)) (node (lf 3211591) (lf 96767090147350) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1044931881579905060) (lf 1204359)) (node (lf 130304812884133) (lf 819749693805658128) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114897932) (lf 9372062977818008420398) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 893009) (lf 882806692436803640) (lf 893009) (lf 893009))) (node (node (lf 1138699) (lf 136352529055760) (lf 1107986675215024184) (lf 1138699)) (node (lf 134702591025317) (lf 94564442800156) (lf 134702591025317) (lf 134702591025317)) (node (lf 7986667543) (lf 9371909871923351961676) (lf 7986667543) (lf 7986667543)) (node (lf 136905775440055) (lf 6124949611188743929864) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 117110136283269) (lf 783720904101576748) (lf 117110136283269) (lf 117110136283269)) (node (lf 417835) (lf 1117002666804314142) (lf 417835) (lf 417835)) (node (lf 1827031) (lf 828747552983023628) (lf 1827031) (lf 1827031)) (node (lf 9408965512754617893054) (lf 6051198665889813790732) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229502117) (lf 1117004870861127756) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 1144050653250650152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 137998776188950) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 1071934784022298638) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 1044925280483328036) (lf 4630618117)) (node (lf 11142328850567594819598) (lf 98962489376784) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14027415695) (lf 9298122882434240004148) (lf 14027415695) (lf 14027415695)) (node (lf 68727597867093) (lf 138001863196740) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 80999653353768227677749252) (lf 117653516083228) (lf 8707800052675719594040) (lf 80999653353768227677749252)) (node (lf 65424767508503) (lf 109957605818396) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120967241) (lf 1117010363385905238) (lf 8120967241) (lf 8120967241)) (node (lf 991351) (lf 675614715594063880) (lf 991351) (lf 991351))) (node (node (lf 963870385950048390) (lf 1144008871808360492) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056347) (lf 138546787385374) (lf 2056347) (lf 2056347)) (node (lf 1990885) (lf 738675560569667598) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 7231871351402665394188) (lf 3285391) (lf 3285391))) (node (node (lf 1035923583015338118) (lf 117660831187030) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027664485213765386246) (lf 9298059827641410191404) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925227) (lf 882795697320525860) (lf 1925227) (lf 1925227)) (node (lf 3506479) (lf 6789149498030877360148) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1044931881714122790) (lf 1006706695)) (node (lf 8781505959783715651726) (lf 1144024264971190288) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436416017) (lf 954863183003811894) (lf 5436416017) (lf 5436416017)) (node (lf 136905641205973) (lf 129752774836294) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9961448974183116652550) (lf 116553870237726) (lf 9076861061328427384936) (lf 9961448974183116652550)) (node (lf 105015642742935) (lf 1144031961552699420) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 698140414741495816) (lf 2056413) (lf 2056413)) (node (lf 136905641238713) (lf 8707610875103090622472) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269899) (lf 1135002774548742190) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 1135006070465789992) (lf 4228309039) (lf 4228309039)) (node (lf 7047258181) (lf 1130485979774369812) (lf 7047258181) (lf 7047258181)) (node (lf 3244303) (lf 6124985643284297842702) (lf 3244303) (lf 3244303))) (node (node (lf 3154485291) (lf 139646433230915) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 1135001672419639340) (lf 7047028805) (lf 7047028805)) (node (lf 130307900154029) (lf 1130504672680280102) (lf 130307900154029) (lf 130307900154029)) (node (lf 3391803) (lf 792723704437309462) (lf 3391803) (lf 3391803)))) (node (node (node (lf 747680011046158471) (lf 98966985670672) (lf 1044926379994955814) (lf 747680011046158471)) (node (lf 29140480991253) (lf 138546787385360) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 9298113886230101524552) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975260759) (lf 1130534363923857512) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12013723795) (lf 109964249595944) (lf 12013723795) (lf 12013723795)) (node (lf 1405189058262908968) (lf 95663954444318) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 6241820749) (lf 1062934733338279944) (lf 6241820749) (lf 6241820749)) (node (lf 114852565098911132447113276) (lf 882780298453483528) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 417827) (lf 963877534855512118) (lf 417827) (lf 417827)) (node (lf 1548473) (lf 1117004865827602472) (lf 1548473) (lf 1548473)) (node (lf 16443547813) (lf 1130533258775068692) (lf 16443547813) (lf 16443547813)) (node (lf 3440925) (lf 6789149494732342476814) (lf 3440925) (lf 3440925))) (node (node (lf 11068316684945203691532) (lf 136347495137296) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12175328511995280900106) (lf 9298059828740921819182) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 13503584176538450182190) (lf 107763951951940) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3342663) (lf 936831191234428950) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 792724804888477732) (lf 155653)) (node (lf 97318390292645) (lf 136347495153680) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 9150539919346505515054) (lf 1679437) (lf 1679437)) (node (lf 140203773452463) (lf 138002669371472) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 40133315338245) (lf 112163272884240) (lf 8560226090190170095654) (lf 40133315338245)) (node (lf 93089501971846011145191444) (lf 117653515780124) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653364932) (lf 1135017065582428232) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113039213253971786519461942) (lf 1071986464089030764) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 29139004465171) (lf 116561319460904) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515703) (lf 963869282075574302) (lf 1515703) (lf 1515703)) (node (lf 14832804045) (lf 1107970729612066824) (lf 14832804045) (lf 14832804045)) (node (lf 1139548161054572732) (lf 936823494653034504) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1351717) (lf 1135014320695902262) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 1117009263874179112) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 1107970730417373204) (lf 7986815079) (lf 7986815079)) (node (lf 3408159) (lf 828759097989333006) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597579) (lf 3309923) (lf 7674674287159932289060) (lf 1597579)) (node (lf 8707655931444491223180) (lf 1116987273641295888) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960662733) (lf 7822320306140008218676) (lf 130306960662733) (lf 130306960662733)) (node (lf 111830139851395719213236274) (lf 1130517868027969592) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11476770955) (lf 139651063988240) (lf 134152230699078) (lf 11476770955)) (node (lf 9002857885867424759972) (lf 1144009971319816220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 9372062994310682837068) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310323383) (lf 6789041405042750504968) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 30238650327047) (lf 918841537910636588) (lf 30238650327047) (lf 30238650327047)) (node (lf 1548443) (lf 1144026463994478622) (lf 1548443) (lf 1548443)) (node (lf 6510321745) (lf 1044920335097200652) (lf 6510321745) (lf 6510321745)) (node (lf 8523817057) (lf 6125057699778824273932) (lf 8523817057) (lf 8523817057))) (node (node (lf 1026919682161262724) (lf 963886874261880867) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 112713432342661) (lf 7527082324569524437036) (lf 112713432342661) (lf 112713432342661)) (node (lf 8121032777) (lf 1130534358420930582) (lf 8121032777) (lf 8121032777)) (node (lf 3424553) (lf 6125057704176870785044) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000343173) (lf 3359091) (lf 8560226089090658467876) (lf 10000343173)) (node (lf 97318524477583) (lf 963870381587218448) (lf 97318524477583) (lf 97318524477583)) (node (lf 122059750981774) (lf 9298276004821570879540) (lf 122059750981774) (lf 122059750981774)) (node (lf 112434676557187077582389332) (lf 1130533261996294212) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 918828891447050372) (lf 136347495456796) (lf 9003074058645175894072) (lf 918828891447050372)) (node (lf 93696104730989123407855654) (lf 112156629106716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549304248956256328) (lf 9372081014206750490710) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 991349) (lf 738665110377365512) (lf 991349) (lf 991349))) (node (node (lf 1515671) (lf 954858789453594670) (lf 1515671) (lf 1515671)) (node (lf 8389107765) (lf 900814488306286632) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 828747553117241358) (lf 1892547) (lf 1892547)) (node (lf 3482023) (lf 7231952416195958210572) (lf 3482023) (lf 3482023))) (node (node (lf 57727112241189) (lf 1144031961552699427) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 9150503889449974857772) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 936838892849070116) (lf 15906726059) (lf 15906726059)) (node (lf 3506485) (lf 96766955929620) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 7231952430489609371686) (lf 2617368583)) (node (lf 3691421747) (lf 1144026463994478608) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1116992771199860790) (lf 5839167571) (lf 5839167571)) (node (lf 139104664330421) (lf 138005219033158) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44531361898509) (lf 10939531294) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925142) (lf 1144050653250650140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 96767426232328) (lf 1826971) (lf 1826971)) (node (lf 136905708339384) (lf 936845488643768328) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 85837127663780156267462668) (lf 819754099167117364) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341855) (lf 1116992771199516712) (lf 8523341855) (lf 8523341855)) (node (lf 7852564549) (lf 138000521658388) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 6125057700878335901710) (lf 3490065) (lf 3490065))) (node (node (lf 11745468587) (lf 1144050655733727352) (lf 11745468587) (lf 11745468587)) (node (lf 7047028745) (lf 7822230230848925761582) (lf 7047028745) (lf 7047028745)) (node (lf 1135037413930598604) (lf 1130517866820010022) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3547567) (lf 8560027923010472411158) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 7674593222366639472676) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 109955994943504) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 9150548926545760272430) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976937) (lf 138004548419692) (lf 7449976937) (lf 7449976937))) (node (node (lf 79791760605864921497911300) (lf 117653516083216) (lf 882806693846089784) (lf 79791760605864921497911300)) (node (lf 101716973740197) (lf 100059182333980) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 9372081006510169096264) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204444672243) (lf 1108015261108060268) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10182981046450943836164) (lf 6442999848) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622837) (lf 1144013269854748702) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 1130484879725854732) (lf 1826911) (lf 1826911)) (node (lf 8523800687) (lf 9002947931467330224136) (lf 8523800687) (lf 8523800687))) (node (node (lf 29140078338053) (lf 1117002671837872200) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663171) (lf 1117010363385823272) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 1130494776001740822) (lf 7449927751) (lf 7449927751)) (node (lf 3522847) (lf 828740401459822606) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3260777) (lf 9002839860469435924516) (lf 1089541)) (node (lf 1433647) (lf 95663954444304) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 9150503893848021368884) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577880275) (lf 1130533261190987832) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559947) (lf 107214061027356) (lf 1099005864239333480) (lf 15944059559947)) (node (lf 9002857885867424645268) (lf 98962489376796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510272597) (lf 9371909876321398472788) (lf 6510272597) (lf 6510272597)) (node (lf 9372063017957968363702) (lf 792714907404632072) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10256777044238822162438) (lf 94568939520044) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564827) (lf 1135023662652096542) (lf 1564827) (lf 1564827)) (node (lf 942181) (lf 1071941932861472780) (lf 942181) (lf 942181)) (node (lf 1024097) (lf 7674584201973245181964) (lf 1024097) (lf 1024097))) (node (node (lf 88859811084653856798556166) (lf 116561319559252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289221) (lf 9150395803058917769260) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835899593) (lf 1130538756467507222) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391789) (lf 738671707447132180) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3211639) (lf 9076734923155465437220) (lf 11074117765)) (node (lf 131403519221903) (lf 1144014369366392848) (lf 131403519221903) (lf 131403519221903)) (node (lf 130856783528078) (lf 7896107283534492270646) (lf 130856783528078) (lf 130856783528078)) (node (lf 136905641320661) (lf 1130537660042870852) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1171471) (lf 139646432993308) (lf 8560226106682844512324) (lf 1171471)) (node (lf 105015777091751) (lf 116554675683356) (lf 105015777091751) (lf 105015777091751)) (node (lf 778315) (lf 9372081032898448162936) (lf 778315) (lf 778315)) (node (lf 991337) (lf 9002749773083725561864) (lf 991337) (lf 991337))) (node (node (lf 12416360585) (lf 963877534318641198) (lf 12416360585) (lf 12416360585)) (node (lf 1548469) (lf 95663954444328) (lf 1548469) (lf 1548469)) (node (lf 1925283) (lf 1044920335231418382) (lf 1925283) (lf 1925283)) (node (lf 3227913) (lf 8707691942095406694412) (lf 3227913) (lf 3227913))) (node (node (lf 31338833158153) (lf 136352529055840) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436416071) (lf 954857685445673004) (lf 5436416071) (lf 5436416071)) (node (lf 68726792478797) (lf 1071946881670430756) (lf 68726792478797) (lf 68726792478797)) (node (lf 3473719) (lf 8560117993903508357140) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 8707691956389057855526) (lf 4765048839)) (node (lf 12282388627) (lf 1135023662652096528) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 9372062982216054931510) (lf 14430134419) (lf 14430134419)) (node (lf 9150688575524852891828) (lf 1130533262801600592) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1225023080250851340) (lf 138551552344094) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1515577) (lf 6442778654) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 882790748243132424) (lf 2056395) (lf 2056395)) (node (lf 1007731) (lf 7231952413996934955016) (lf 1007731) (lf 1007731))) (node (node (lf 10551960982613777399830) (lf 107214464090164) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 963880277192015912) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 1130511268542185492) (lf 16443580645) (lf 16443580645)) (node (lf 3277077) (lf 738668408912248846) (lf 3277077) (lf 3277077))) (node (node (lf 15772016811) (lf 1144052852273938499) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035209) (lf 9297969756748374245422) (lf 128107132035209) (lf 128107132035209)) (node (lf 9298226494919463764140) (lf 1130533259983028262) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3293509) (lf 792724803948953622) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3342681) (lf 828759099465728036) (lf 1335429)) (node (lf 103915728511117) (lf 138546786926608) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344237589254090412032012) (lf 1135002771931267118) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909393) (lf 138005085290612) (lf 909393) (lf 909393))) (node (node (lf 13490004103) (lf 6442999824) (lf 1062950678941237304) (lf 13490004103)) (node (lf 134702322573461) (lf 136347495235612) (lf 134702322573461) (lf 134702322573461)) (node (lf 6376054807) (lf 963882476886474828) (lf 6376054807) (lf 6376054807)) (node (lf 140204444672215) (lf 1130538762373087342) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12147925125) (lf 139646432772131) (lf 12147925125) (lf 12147925125)) (node (lf 499755) (lf 1116992771199516702) (lf 499755) (lf 499755)) (node (lf 8523604055) (lf 96767426265100) (lf 8523604055) (lf 8523604055)) (node (lf 1148555360443678910) (lf 6051171644292049518604) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88255274414891845003001860) (lf 963882483530252364) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412128261) (lf 138546787385384) (lf 46734412128261) (lf 46734412128261)) (node (lf 6912794663) (lf 1130504671606538262) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 936826793187917838) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3162479) (lf 8560172045895129923620) (lf 4630585349)) (node (lf 11142328850567594852390) (lf 900818886352863248) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898132620) (lf 9371900851529957670964) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007157) (lf 1107986673805738040) (lf 2007157) (lf 2007157))) (node (node (lf 42333143965709) (lf 116553870237724) (lf 8707746009480191049784) (lf 42333143965709)) (node (lf 34638441930775) (lf 1144014369366392860) (lf 34638441930775) (lf 34638441930775)) (node (lf 8120967255) (lf 9298276022413756923988) (lf 8120967255) (lf 8120967255)) (node (lf 8121147509) (lf 9002677715489687502856) (lf 8121147509) (lf 8121147509))) (node (node (lf 12282159239) (lf 1135001675037114412) (lf 12282159239) (lf 12282159239)) (node (lf 2056371) (lf 1135024762163740702) (lf 2056371) (lf 2056371)) (node (lf 106994141370981130044981282) (lf 698139315632504846) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 9076536751577721241612) (lf 3195139) (lf 3195139))) (node (node (lf 127005875364007) (lf 1144030862041055299) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 9371765739143089799212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117020816129425608) (lf 138000521789476) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359023) (lf 9002749779680795328532) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 882802295128490022) (lf 13221798021)) (node (lf 131403384938639) (lf 109957605818384) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448785) (lf 9371846809433940754486) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028069) (lf 138002668585030) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 25840603750411) (lf 95668450738206) (lf 1071971067906097222) (lf 25840603750411)) (node (lf 100617327796375) (lf 117654187327516) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 698136016694919176) (lf 1827037) (lf 1827037)) (node (lf 136905775554793) (lf 747672309632122888) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 237595) (lf 107214061436974) (lf 237595) (lf 237595)) (node (lf 16980091061) (lf 918833285130780712) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 1130534357884059662) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 1098955282677547020) (lf 3195149) (lf 3195149))) (node (node (lf 10920940896786378440740) (lf 138551552344160) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729259986953) (lf 9298122878036193493036) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824868412175078228012) (lf 138000521805862) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3309881) (lf 9002947938064399990804) (lf 3309881) (lf 3309881)))) (node (node (node (lf 10134610055) (lf 4496621584) (lf 8560172046994641551398) (lf 10134610055)) (node (lf 31339638579237) (lf 1135024762163740688) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852433477) (lf 918844281589432392) (lf 7852433477) (lf 7852433477)) (node (lf 69827109511283) (lf 1062977065811017832) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10134659219) (lf 95668450738216) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119913) (lf 94564442800158) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321749) (lf 1130517864806744072) (lf 6510321749) (lf 6510321749)) (node (lf 2056427) (lf 8707691939896383438856) (lf 2056427) (lf 2056427))) (node (node (lf 303139) (lf 1144013272338382900) (lf 303139) (lf 303139)) (node (lf 1564857) (lf 1144024264971190312) (lf 1564857) (lf 1564857)) (node (lf 15906676933) (lf 1044920335634071572) (lf 15906676933) (lf 15906676933)) (node (lf 3326231) (lf 9002749776382260445198) (lf 3326231) (lf 3326231))) (node (node (lf 59926403964965) (lf 116553869918224) (lf 59926403964965) (lf 59926403964965)) (node (lf 127556839309448) (lf 9150404811357684154414) (lf 127556839309448) (lf 127556839309448)) (node (lf 8523735143) (lf 101166881374235) (lf 8523735143) (lf 8523735143)) (node (lf 3227975) (lf 936845489583292438) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1062946280089419812) (lf 1335431)) (node (lf 130303739076749) (lf 900814488306286608) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 9372080992216517935150) (lf 112713566560397) (lf 112713566560397)) (node (lf 860241) (lf 1130511270958104632) (lf 860241) (lf 860241))) (node (node (lf 1006739467) (lf 138549404860432) (lf 107763951255620) (lf 1006739467)) (node (lf 134702591025301) (lf 1116987273641295900) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 1117004865827766348) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775308983) (lf 792710509358055432) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 954862087049461892) (lf 810742501865848876) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124558540946620442) (lf 1135017065582231582) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587351) (lf 1130504670935449612) (lf 17114587351) (lf 17114587351)) (node (lf 8523849849) (lf 792714907673067532) (lf 8523849849) (lf 8523849849))) (node (node (lf 125905692565637) (lf 1135019267223158860) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115941660810297348) (lf 1144052852273938472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 1044920335768289302) (lf 16577847527) (lf 16577847527)) (node (lf 3260711) (lf 1107963581578133518) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3408241) (lf 1062939679261245476) (lf 2483200005)) (node (lf 97318524510375) (lf 1116991671687872528) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040845521) (lf 9371909858729212428340) (lf 16040845521) (lf 16040845521)) (node (lf 68727597867061) (lf 1130517868833275972) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112711552835723) (lf 117660831105052) (lf 9002947957855609290808) (lf 112711552835723)) (node (lf 30239992635415) (lf 1135017065582231580) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900407449786155080) (lf 1135024762163822678) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 8121147497) (lf 6125057697579801018376) (lf 8121147497) (lf 8121147497))) (node (node (lf 1237141) (lf 1144021519279570988) (lf 1237141) (lf 1237141)) (node (lf 9224227824150015983770) (lf 139646433230878) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876163) (lf 738668412469018638) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 9002758782482003574796) (lf 3293443) (lf 3293443))) (node (node (lf 1035927981061849222) (lf 1117010363385823299) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736542807803314182) (lf 9371846803936382615596) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449976939) (lf 90164651393051) (lf 7449976939) (lf 7449976939)) (node (lf 3375413) (lf 747678906701889556) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1062946280223637542) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 954875276826345488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223377) (lf 9298113876334496874550) (lf 6510223377) (lf 6510223377)) (node (lf 136905641205941) (lf 138004547862598) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11745222795) (lf 116561319460894) (lf 9076870070726705397868) (lf 11745222795)) (node (lf 135802505322663) (lf 136347495694364) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810587) (lf 1130485978969063432) (lf 1810587) (lf 1810587)) (node (lf 136905708437736) (lf 9002758780282980319240) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10478020865789331144716) (lf 1135002771931029550) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309023) (lf 1144013269854748712) (lf 4228309023) (lf 4228309023)) (node (lf 7047258149) (lf 738675560972320788) (lf 7047258149) (lf 7047258149)) (node (lf 3375377) (lf 6789068429939049660430) (lf 3375377) (lf 3375377))) (node (node (lf 7181017131) (lf 139651063988320) (lf 7181017131) (lf 7181017131)) (node (lf 4899512329) (lf 1144008871808598060) (lf 4899512329) (lf 4899512329)) (node (lf 139104127590605) (lf 882796796832153638) (lf 139104127590605) (lf 139104127590605)) (node (lf 3440955) (lf 6789140491931134230550) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122313) (lf 100066497314832) (lf 1062940778772873254) (lf 1122313)) (node (lf 31339638464533) (lf 139646433230864) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 9371900862525073948744) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826975260727) (lf 1099005862830047336) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14161207443) (lf 112155286634531) (lf 14161207443) (lf 14161207443)) (node (lf 1405189058262892584) (lf 1116988373152940062) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 8389369941) (lf 1130533257969762312) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527069) (lf 7674728314962298044424) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1351843) (lf 100066497658934) (lf 1351843) (lf 1351843)) (node (lf 1548465) (lf 1135019264605519912) (lf 1548465) (lf 1548465)) (node (lf 15369543845) (lf 1071941933398343700) (lf 15369543845) (lf 15369543845)) (node (lf 3473693) (lf 7231871352502177021966) (lf 3473693) (lf 3473693))) (node (node (lf 11068532865973856059428) (lf 138546786828304) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1679563) (lf 9371846805035894243374) (lf 1679563) (lf 1679563)) (node (lf 17114718443) (lf 138001864065092) (lf 17114718443) (lf 17114718443)) (node (lf 3162443) (lf 1044917583901933590) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155655) (lf 3244369) (lf 6789149506826970382372) (lf 155655)) (node (lf 97318390292621) (lf 138546786844688) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 9298113871936450363438) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 127555161251944) (lf 16040911023) (lf 16040911023))) (node (node (lf 40134926016521) (lf 116559171977232) (lf 9002947947960004640806) (lf 40134926016521)) (node (lf 93091568025198314593337380) (lf 6442696732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990909030104334484) (lf 1144024264971386952) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113038991888536552793096246) (lf 1130534364192292972) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 46731190509587) (lf 117660831105064) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711622839) (lf 98962489376798) (lf 16711622839) (lf 16711622839)) (node (lf 16980353237) (lf 1130538755527983112) (lf 16980353237) (lf 16980353237)) (node (lf 1139548160517701820) (lf 1044909887320539144) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 29140078370853) (lf 1144014371850010678) (lf 29140078370853) (lf 29140078370853)) (node (lf 614467) (lf 1135023662652096552) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 1130538756333289492) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 96766553276430) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335443) (lf 3342691) (lf 8560118002699601379364) (lf 1335443)) (node (lf 8707709976289488486540) (lf 1144008871808172048) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 9298059832039456702516) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577896691) (lf 1044936279022436408) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 10939072540) (lf 135251742343238) (lf 11476787339)) (node (lf 9002857885867424759956) (lf 918833285130780700) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135254360342678) (lf 9372081008709192351820) (lf 135254360342678) (lf 135254360342678)) (node (lf 140204310192311) (lf 8559928836122088685576) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832447049751) (lf 954857689941966892) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056381) (lf 963886874261880862) (lf 2056381) (lf 2056381)) (node (lf 794717) (lf 1130531059214909452) (lf 794717) (lf 794717)) (node (lf 1040481) (lf 792723703766220812) (lf 1040481) (lf 1040481))) (node (node (lf 8412526040113556504708) (lf 963886879429279828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 7822230229749414133804) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121032745) (lf 1098963531296833558) (lf 8121032745) (lf 8121032745)) (node (lf 3457321) (lf 792723704303091732) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074084997) (lf 3195253) (lf 8707800041680603316260) (lf 11074084997)) (node (lf 131403519221927) (lf 100062001020944) (lf 131403519221927) (lf 131403519221927)) (node (lf 130855844003982) (lf 9372062981116543303732) (lf 130855844003982) (lf 130855844003982)) (node (lf 112434528969722038816768052) (lf 1071964473856475204) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 112161729912970) (lf 136352529055772) (lf 9076861034940148318264) (lf 112161729912970)) (node (lf 93696104730989123407855638) (lf 1117004865827602460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 1135043453861691488) (lf 778333) (lf 778333)) (node (lf 8121131113) (lf 7674584199774221926408) (lf 8121131113) (lf 8121131113))) (node (node (lf 12416376969) (lf 954858784151855150) (lf 12416376969) (lf 12416376969)) (node (lf 4094009373) (lf 94564442800168) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 882790748645785614) (lf 1892515) (lf 1892515)) (node (lf 3514795) (lf 828739301948194828) (lf 3514795) (lf 3514795))) (node (node (lf 31338833174537) (lf 1144031961552699459) (lf 31338833174537) (lf 31338833174537)) (node (lf 4899528773) (lf 9298077842039919706156) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023324234301610) (lf 1130517866685792292) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359031) (lf 936845489449074708) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764852231) (lf 3408255) (lf 828753595599355942) (lf 4764852231)) (node (lf 12282405043) (lf 963886874261880848) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 1135007169977778230) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040563618513108) (lf 1044949473161969744) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 44531361898505) (lf 13087014942) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076626847213796245654) (lf 1144052852273938460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 138000521560072) (lf 1728715) (lf 1728715)) (node (lf 136905574121656) (lf 1044931879700856840) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 34636696838159) (lf 954870335466537012) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564855) (lf 1144014369366392872) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 828747553519894548) (lf 7852564517) (lf 7852564517)) (node (lf 3522833) (lf 792723703900438542) (lf 3522833) (lf 3522833))) (node (node (lf 11611234443) (lf 1144050653250650179) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 7896017207143898185774) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135037413930598572) (lf 1044926383417786406) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3178821) (lf 8707601875600417259542) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 8560036937906308562980) (lf 1106053)) (node (lf 103915728511141) (lf 116553870016528) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162573) (lf 9298122879135705120814) (lf 59928820162573) (lf 59928820162573)) (node (lf 909421) (lf 130853696135278) (lf 909421) (lf 909421))) (node (node (lf 9740205152082650513412) (lf 117660831105040) (lf 101166881488952) (lf 9740205152082650513412)) (node (lf 134702591025331) (lf 112155286634524) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098999269653250196) (lf 954875277631717452) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775538391) (lf 1130538762238869612) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10182981059645083369476) (lf 13087014952) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711622837) (lf 900819985864507422) (lf 16711622837) (lf 16711622837)) (node (lf 6510338135) (lf 738675560435449868) (lf 6510338135) (lf 6510338135)) (node (lf 115457101795695841518534718) (lf 8707908112678497615880) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 55528894341157) (lf 1144024269602144328) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 1135024762163740712) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 96767426347030) (lf 7449927719) (lf 7449927719)) (node (lf 3178789) (lf 8560117990604973473806) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3309929) (lf 9076626836764408348708) (lf 872488965)) (node (lf 61026049810447) (lf 1116988373152940048) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898132676) (lf 9371864822732938641460) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880243) (lf 1071957876786708536) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957888523) (lf 98966985670684) (lf 1108015262517346412) (lf 24740957888523)) (node (lf 1499191) (lf 1116991671687872540) (lf 1499191) (lf 1499191)) (node (lf 5839167561) (lf 1117009263874277460) (lf 5839167561) (lf 5839167561)) (node (lf 9150697582724241866934) (lf 6789068426640514777096) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10256777044239291965446) (lf 107213927219244) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2056383) (lf 1144030862041055262) (lf 2056383) (lf 2056383)) (node (lf 827459) (lf 1098963530625744908) (lf 827459) (lf 827459)) (node (lf 991329) (lf 8560027917512914272268) (lf 991329) (lf 991329))) (node (node (lf 88859811120682653817520134) (lf 1117009263874179139) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172896167502018) (lf 9297969755648862617644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117020816129425608) (lf 747687708499165220) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440941) (lf 7674584206371291693076) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 9003074047650059616292) (lf 13221601413)) (node (lf 96218744414351) (lf 918844280247222288) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 900819987475267638) (lf 1712209) (lf 1712209)) (node (lf 136905641320629) (lf 1107993270875504708) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 17043571204107) (lf 139651063988252) (lf 9002947964452679057476) (lf 17043571204107)) (node (lf 101717107859607) (lf 1117009263874179100) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007711) (lf 129752774959212) (lf 1007711) (lf 1007711)) (node (lf 8121032761) (lf 792724803009429512) (lf 8121032761) (lf 8121032761))) (node (node (lf 1515657) (lf 95663954444323) (lf 1515657) (lf 1515657)) (node (lf 1548461) (lf 1116988373152940072) (lf 1548461) (lf 1548461)) (node (lf 1990851) (lf 1130531059349127182) (lf 1990851) (lf 1990851)) (node (lf 3260681) (lf 8781478918390379118604) (lf 3260681) (lf 3260681))) (node (node (lf 57728185999397) (lf 138546787385379) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453641) (lf 9298113870836938735660) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389501005) (lf 1098968479434702884) (lf 8389501005) (lf 8389501005)) (node (lf 3178809) (lf 8707691946493453205524) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9597689991) (lf 10939293736) (lf 8781478932684030279718) (lf 9597689991)) (node (lf 16308953267) (lf 1144030862041055248) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 9372080996614564446262) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298262528114529304756) (lf 1130534362313244752) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1225023080250851336) (lf 139646432993310) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 31339772813353) (lf 136347495235614) (lf 31339772813353) (lf 31339772813353)) (node (lf 1663131) (lf 1130511267736879112) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 828737102924939272) (lf 2072827) (lf 2072827))) (node (node (lf 10551960982613777399822) (lf 1116991671687995444) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325175) (lf 109957605818408) (lf 17114325175) (lf 17114325175)) (node (lf 15638241477) (lf 85222083837972) (lf 15638241477) (lf 15638241477)) (node (lf 3293461) (lf 7674584203072756809742) (lf 3293461) (lf 3293461))) (node (node (lf 8633859947400709554314) (lf 1144052856904466556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127557309112516) (lf 9371756733043346669614) (lf 127557309112516) (lf 127557309112516)) (node (lf 1135037413527748780) (lf 1098969578946330662) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3342661) (lf 747680006213517334) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 96768029671460) (lf 1597573)) (node (lf 130304007577741) (lf 139646432772112) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 1144009971320225838) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893033) (lf 135251742646390) (lf 893033) (lf 893033))) (node (node (lf 13490004101) (lf 13087014928) (lf 1071957878195994680) (lf 13490004101)) (node (lf 103916265447589) (lf 139646432772124) (lf 103916265447589) (lf 103916265447589)) (node (lf 7986667591) (lf 9150548943038434689100) (lf 7986667591) (lf 7986667591)) (node (lf 140204444672183) (lf 1130538762775740532) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14295408773) (lf 139648916504616) (lf 14295408773) (lf 14295408773)) (node (lf 516147) (lf 963880277192015902) (lf 516147) (lf 516147)) (node (lf 6376054815) (lf 138000521592844) (lf 6376054815) (lf 6376054815)) (node (lf 1148555360443547838) (lf 792711609138135052) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88255274414894044026257412) (lf 112163273048140) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943860034904130) (lf 139646433230888) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040927463) (lf 882790749182656534) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 1044913185855422478) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409392645) (lf 3244399) (lf 8707745998485074772004) (lf 1409392645)) (node (lf 11142328842320922066958) (lf 918833285130780688) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854107422429315212) (lf 963869282746941492) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329415253) (lf 1130538758749208632) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 42334217707533) (lf 116561319460892) (lf 936849882932101176) (lf 42334217707533)) (node (lf 31339772698647) (lf 954873077803057180) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510256201) (lf 9372062998708729348180) (lf 6510256201) (lf 6510256201)) (node (lf 8121147509) (lf 6124994647185017716744) (lf 8121147509) (lf 8121147509))) (node (node (lf 14429642887) (lf 1135001672419401772) (lf 14429642887) (lf 14429642887)) (node (lf 1400987) (lf 1144031961552699422) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 1130485979371716622) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 792724803277864972) (lf 3219847) (lf 3219847))) (node (node (lf 819750800901554310) (lf 1144030866671910996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670172895966150788) (lf 7822320301741961707564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136355080093896) (lf 828752501791981604) (lf 136355080093896) (lf 136355080093896)) (node (lf 3408175) (lf 9076536755975767752724) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 96768163889190) (lf 7231862348606289805445)) (node (lf 7010555477762724118670) (lf 1117002666804314128) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510223433) (lf 918834385984782390) (lf 6510223433) (lf 6510223433)) (node (lf 139104933028053) (lf 127553751547974) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 25840603750407) (lf 98966985670686) (lf 1108015258624950342) (lf 25840603750407)) (node (lf 135801968418983) (lf 1117010363385823260) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 698139315229851656) (lf 1810643) (lf 1810643)) (node (lf 136905775554745) (lf 7674593206973476683784) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 253979) (lf 1116988376039227438) (lf 253979) (lf 253979)) (node (lf 16980091053) (lf 954862082686615592) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 1098963530759962638) (lf 7315726437) (lf 7315726437)) (node (lf 3162383) (lf 9076861010750892507148) (lf 3162383) (lf 3162383))) (node (node (lf 10920940888539839889416) (lf 139646433230883) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5436416069) (lf 9371909854331165917228) (lf 5436416069) (lf 5436416069)) (node (lf 139104127639757) (lf 828753594659684379) (lf 139104127639757) (lf 139104127639757)) (node (lf 3326265) (lf 9076861015148939018260) (lf 3326265) (lf 3326265)))) (node (node (node (lf 11208351879) (lf 94568939094032) (lf 9002893904764476096550) (lf 11208351879)) (node (lf 31339638579221) (lf 1144031961552699408) (lf 31339638579221) (lf 31339638579221)) (node (lf 5704818709) (lf 7896161336625625464904) (lf 5704818709) (lf 5704818709)) (node (lf 69827109511223) (lf 1130533264412213352) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12013707411) (lf 107214061027368) (lf 12013707411) (lf 12013707411)) (node (lf 1405189058262908980) (lf 1116987273641295902) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 8389402717) (lf 1044920334828765192) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 8781478916191355863048) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 1144013269854871604) (lf 319523) (lf 319523)) (node (lf 1564849) (lf 954875276826345512) (lf 1564849) (lf 1564849)) (node (lf 15906676901) (lf 1130531059751780372) (lf 15906676901) (lf 15906676901)) (node (lf 3375389) (lf 9076536752677232869390) (lf 3375389) (lf 3375389))) (node (node (lf 59927477723173) (lf 117653515763728) (lf 59927477723173) (lf 59927477723173)) (node (lf 127557309112456) (lf 7896107279136445759534) (lf 127557309112456) (lf 127557309112456)) (node (lf 7449927727) (lf 101166882185272) (lf 7449927727) (lf 7449927727)) (node (lf 3260743) (lf 1107982275423682582) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1107982276363206692) (lf 1597575)) (node (lf 130304812884109) (lf 954857684640038928) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301381) (lf 7822239241346715402292) (lf 121510062301381) (lf 121510062301381)) (node (lf 1657385143260479568) (lf 101165472202808) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5033271307) (lf 138546787147792) (lf 114361021104198) (lf 5033271307)) (node (lf 134702859460757) (lf 1144008871808172060) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116164759) (lf 1135019264605683788) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310421719) (lf 6789032397843495747592) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1237015) (lf 819749701120606252) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 963882476215304222) (lf 1564861) (lf 1564861)) (node (lf 2089183) (lf 882790748511567884) (lf 2089183) (lf 2089183)) (node (lf 1040509) (lf 6789068428839538032652) (lf 1040509) (lf 1040509))) (node (node (lf 810742502000967812) (lf 1135019269370642508) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115943859833552900) (lf 783720899605282860) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 1130531059885998102) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 9076861011850404134926) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3457393) (lf 1071946878650204196) (lf 4630683653)) (node (lf 97318524510351) (lf 1135006070465789968) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966988943) (lf 1116991671688233012) (lf 14966988943) (lf 14966988943)) (node (lf 66528305913909) (lf 1044942876092203076) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 112711552835717) (lf 10939531292) (lf 8707908139066776682552) (lf 112711552835717)) (node (lf 65424633258023) (lf 1144024264971190300) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549291054145634376) (lf 1144031961552781398) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 66528440295481) (lf 792723703497785352) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10134659209) (lf 810743601377476654) (lf 10134659209) (lf 10134659209)) (node (lf 1548349) (lf 1135043453861691422) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 747682759824424974) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 828759097855115276) (lf 3318163) (lf 3318163))) (node (node (lf 8486322024707295297670) (lf 1135024762163740707) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 7822338316140471222316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960523) (lf 90170355925028) (lf 7449960523) (lf 7449960523)) (node (lf 3391797) (lf 7674593213570546450452) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 1071953479478394918) (lf 2617319431)) (node (lf 11879702701) (lf 963882476215304208) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632368042000) (lf 963870382258569270) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 136905641074869) (lf 130852286480454) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11745222791) (lf 117653515821086) (lf 9076897092324469669996) (lf 11745222791)) (node (lf 135801968320663) (lf 138546787385372) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 738675560167014408) (lf 1827027) (lf 1827027)) (node (lf 1121531563521933496) (lf 828759097586679816) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10478164980977407000588) (lf 1144009973803499566) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523341879) (lf 900819985864507432) (lf 8523341879) (lf 8523341879)) (node (lf 7852630117) (lf 747682760227078164) (lf 7852630117) (lf 7852630117)) (node (lf 3408145) (lf 666610814874189838) (lf 3408145) (lf 3408145))) (node (node (lf 3154468875) (lf 1135043456478969976) (lf 3154468875) (lf 3154468875)) (node (lf 57729259970569) (lf 9298276000423524368428) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590573) (lf 1130511269750145062) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473723) (lf 7231862349700968775702) (lf 3473723) (lf 3473723)))) (node (node (node (lf 22541129293831) (lf 109955994902544) (lf 1071947978161831974) (lf 22541129293831)) (node (lf 64325255864357) (lf 1135043453861691408) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 9150548940839411433544) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975162455) (lf 1130537662458789992) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 14161436819) (lf 112161125400616) (lf 14161436819) (lf 14161436819)) (node (lf 12416639157) (lf 1144009971319816222) (lf 12416639157) (lf 12416639157)) (node (lf 6241820701) (lf 1071941932593037320) (lf 6241820701) (lf 6241820701)) (node (lf 139104664527037) (lf 8560172030501967134728) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1368227) (lf 107214598307894) (lf 1368227) (lf 1368227)) (node (lf 1515697) (lf 1144026463994478632) (lf 1515697) (lf 1515697)) (node (lf 9003074085041038983332) (lf 1130534358286712852) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490077) (lf 747675608167006222) (lf 3490077) (lf 3490077))) (node (node (lf 11068532857727317475340) (lf 139646432673808) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758980235) (lf 918829987938271278) (lf 13758980235) (lf 13758980235)) (node (lf 140203773485231) (lf 11812429894) (lf 140203773485231) (lf 140203773485231)) (node (lf 3391821) (lf 1071939182068809750) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p32493 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8140d1482180fe0204030805b223e094c7c98f6d1f3220827e2c00900fe02040308059049e3f147e3824501c21104008802102b604f40a2813b05be0b6c16a908f1cc21cca847c059213a1ccc7328e211ae23964360908ea13b05fc2cd81baa11f05fc88f82531c76370c7fac57d083e069423882730fa120862be88209f8f01847008dff00b2093c03f8441087e3f1c16f82db05aa429c1248ff5067941f63e883e70ade11c41da4ff58882428c1a7870d152e02cc5a44fc78882428c02c817f0c26443a7e2cfc71f8a01840a286d1211d3f167e28fc7848a04e4852424f814e093c0704fc5892201fc0408061027a04e47e28fc7213a429412a824f087610fc06e90a08017002c00090fe970b09bc19e446f88de13c241ac65f0dc5208610781a28fa709140dd473b8e76204426047d1800e00043e882f88e3715a4005800108ee09f41ce911b05f1127e8728ac7016e2a72124c6f10e3506fe41c87d280130abc02e805f00c2016c02c80091ec63fcc07e8fee80130abc074805f00c2016c02c80091f2a427c83c80fd848a44d2004c1bf055e017c030805b00b203f48398de11efe378c1c5800901c210ec21f813d028a00440108fbd027609241f3856f22724422124c49100be0184833805b1efe10fc21d8de31bc201fc83d86d3049213c424f8467083e15e484086e308f22e1220fc38b083d092602f806120ce41ec369805b1efe110483f838b049210a4306907c8493020402f806108e212046aa82812101002602f806101fa415c02d8f7f047e09246f18de1055e0164004813b01f61cce1be833c8013017c030805b01fa3dfc0df907320ae037421f843b049a41fc116838b1bc6378403f808100b2002c0048001027a05140998fbd20ce44f4805827d1fea41ec1f3856f227213c424f846721060ebc2c5842120fa16f40fc856303261e3c3998821106a14d433e85faa27b0e2c0be8055005544261da846709e103f6157805902fe03f40db50a582fe442220fc3b708c20ed207ec1bf00c2016c07e8f931f0e091c20f8f9a9f3301fc040806100b601540298f6d04a63d7a20fc17f055e01fc040806100b6016409e81451ebe3e340de85370a82166c7cb860d1f3210842f482131eda094e13e8ff481fb01841228e011bfe06fc84e825504a6093c157807f010201640038001027a05147e2908f087610fc06e90a1027603ec07e833d09e2107c1a8850b08e2120436890a505020bf43e8c10f0ed61f42850c145211e04f47e2838b214638046ff817f00b21244099802b00aa405c13e8ff521420f9c2b7859b227a13c423584670aa60ebc21085c6a27b15bc1f3838b083e0ebc23886d11aa93fd600480010b061b4c2ae913c885315d421483b69aab001c0008ff48ed721643b5484b8e7e212a6a9cd551aa613c289ec5a9032a44ee3c8882aa273107c23151378afa01541d94425903a1fb20dfc425055e017402f806100b206fc7f7913582fe06da0dfc08100be018402c813d028a06fc0708021004604ec248910920ce3ef43688fc788ee001c0008fc6a21301640db4ff5821e4424260479190b21e420dfc07f0102017c030805b00b23dfc7af8f8d02fe06fc23b859f0b363e6c7fa8f96a2671244260512b8c4e1aba3cbc0f706791d0e3a18796a24f44b47cb40a982b602a288fc4771fe9090e121823d0679443e89690a09feb002c000855b0b061b4c7fa50ff8ab63fd62d4862907393f1e260910f101e216405a876b02193f0641c8810978f11dc7e0442581d201fc04080ab2256449c05a8369055e0174030805b00b244d487f8425226644dc5e38bc2884b0da421283fd0722447c7fa8431027a14242828fc708ee2f343908bcea23f11843938bb8978f1c841c08351178d43fe02d806100ba44d41b482af00b243fc88f9133a26e44ca88fd11d179143fe1b49139084b0d3c84f81e5044205f487f83fd1fe610947c38dff1c02037421f833d1106447c07d8199005544e61fe8369072244e42308ff5086204f42828fc708ee44745e85139a23a2ef289bc1451fe544d61b4825f168e1c9c88e8b48a24f01fc893513386d24462898c17f037944be0bf83f5225b166c0de512b80fe02cc89351298de21c62893d1270e4e2a4a893c369223a2a5a892c5a10379448e0bf81be822f18bc2a941138226045c01551218a0a121a88fc1e521fe0cf421284f10c6203fc138511d8de2147c3048718a2371fa442c87d0a2330d3c1c051178fd61db641c876ca21344243b551158dde1c1a889c8590fd11eb642f87aca2231fb440e8794a21f002c0008399221b1304885c7e92213216440751078f8221543bd47158de21c52314c7e910b220aa237c62908dd44162e085e68b73079412c45b78b6e14dc2dc483f8b3a1ab23a2c745107d440e175833104b944060c08183067943fe0f28226a1fb1bbc1ab85e30e111de63a2876301d91d9642f87788e8f1d1c3b247bf90be1efa441c38d071e13c2440c883110200aa87dc0bf033208a287cc5d1040143de0aa850302c143d62bc83b4a1e7215c3cc50f18e66208429a47b990821ee23dac8650f6943be233848890bb217c42e478390ca1e0a3c5c81f0f15218e4328862a1db1d1c3bf50eb82aa02cc0b190e981da439e3bc885f0ebd43968728bc5016a2892872c0b30172298a871c5c7066e13c2870c4010885) (ReplayFast.packedGroup 6 0x604880010125473616881bca3970c240de51c98ad616c28e3c1411fc547160a58faea38720542604fbd88ea11e48198fbd1f5d47063b287849ff707b419e46899ff61fa2342c6890a621a128dfc035231146b68d69044a37b05dc2ca81aea377166c12951b98b223fca7ffc177056e3ffc04851b7870a05dc2ca81af077e0abc8dac4910d5d46ce3fc9195035946b681c91ad201a018404891b18ea61f8c3fd907ea35b40e403080910ea61f8c3fd91af209a166c0bf91ad1fc60b7c0de51af870a164424b83bea35b40e403080910ea61f8c3fd83bb870a12641dd51ab848e42728d4c6cd0b51469e30b9046a34b052c81251658b120adc36991651fea463a8d1d187011d46863f88857233f1d24047519d827a3f8a8cdc215040e0cf28ccc38302963ebc24c8477077e0e748cbd1130fe5465640e879ea32744e43f3439b8a92182a062c217018a10142159033006a0e6a8c8c00f0032155c823855b042e40cc21580c4a31f155c2d4518d8b52462e83e8f97105146160189184a3130e0c2b284750739461e3a987e30ff641f28c2c13d1f5d460e1c283ba89530e143fb83ba894f129c26f84a8a303119c252517f809202628bec6270af2154a8bdc1491f5d45e623b839ca2ef45b48b7812ca1eb0e2c87a517580ba04b4002808ea2e700cc0178f2ca2e30e141df812b22df0ab43fb516d8b2212741df516ba2a201848b4c82f0ea3023c174c81d0ea10b9e173832905d1459e2b686db0b6900f60ba803ca2cb05dc8b05163909e1d6a8b0c58900d206ba36bc6270dae1aba8afc17701e60adc0d7812d22bb1e74156c8390ee50aa615683210551456e28d84a0909b14d4341882310b2213288ec371223945661f391578ade16ba8aac4db09aa0dbc38b51538d2e093a338c17d009a067a335c3fd088917be338853b0cd517ae2f785390bd51ec642087b0a2a3161c2d4514f83b608e28a6c5c10c15452e05180c0a2930db417051478aa200aa8a2c537228714e43055141816e2b1289fc7e3106144e642b87f120f9064e0ba803903f2064a893c0a301c1447e05180c4a237440419e862f04e1443e313866c88370da420d486990d21f2e42a87caa213088c11581e7018543fe05180c2a1ab056c06150a78fe6429642c8846a14706040f3802aa14341f47e38090a13f1adc6804ff380c23fca847c2b9035d420e00e8552a0ff165483ec385077941ce1c2806d077d212641c8848a0cf099c19e500182fe167c2a94fff835e43cc3a44ffd80de029a7fdc8590e953fd68798828900b3e5c4024ff3870a0ef40468fc78fe2215c3a44fc583ca095a404c85510113ef602983b49f3b165c2d84f9b82ea44440cb4f9987060e6a1dcc38507713e5e42b87f09f2b137427784309f270ae45af4f8d82ea064a7c3c3830ab60f641cd4f6384120cf201ec27d0aba00f40ca47cf8ab60f6c2d4479982ee01a415b81ad05f21e6442b87ce814f079405380e09ebf199438240c7818e00440654e5388a603b26a4c505074210c2546c6f10a3a1a9c38b466186d61bc434687168993198432885528837079412f825a882f105c264841a90431bbc28386570e111c66378836b0e311f4638f872919911dbe38f8b3c8e7f1ca456e47078a121c1a39bc4010dea147c2fe87190656171a39ac6ef0e0a1c1c31385730aa51cce0be80470af60a6c0d2471b8e961ae600687370e691206378868d0e2e137c319447f8ade0eba21fc5710b6510ee7e0874e85b715740c9425382fe0b3c0de400981d20174030805b00123fec7b1825308823ffa129c00900ba018402c805f1fde3fcc02d8f63048a094c84e8ffd02fe06ec2d086b92001094e004805d00c2016402f8fef1fe6016c7b18245213a17c40bf807f037606dc2d090010e1a093c5cd83090dc9093e1b7871481031cfc3b7400981d2017c030805b00b200247ca909f20f209140bf824f01c2008420180811a924352040c0591caa394c2f884430a3604ec16d82d50e65002602f806100b620847bf8009088241fa004c05f00c2208454680090da2419c16986bb21050026546805f00c2208482b800900fe020421d843f00be018402d8f7f00b2038405380230022378c6f0813d1f7a094c83d8f5f20160d9c1be8571067a099c0d2425380be0184129911f20163fd4839446f88fe1204278443b80be0184410843b087f0514833443b80be018402d88211efe020403f800920ae2a3406e843f0876016409e813902623ef47c3907b08de402c0be8571227a41cc23b87d104e6097c0d0446f80c2017c6f18de104fa1c6c3e8907308e211e41c583e7210244e42374f8780fe020402f806100b2447c1299073227a402a7afc0250022017c030871b04fa41f48394a8d801201fc0408b5f08c22d8405a8a8c9043018402d805902fe3f147c388211f36091c6a4c59f037520867e2806100b620841678f8d05aa0b6c7c3817f00b2352484e8f97037614dc7c94d4980b6018416a8d4b1a920df412148219f8a3e640bf8059036e018402d8fc51f0e002441081451f19208602d806102fe016489385a305da018402d8d4b1a9205fc03f808100b204f47af882104a606f45b282431eda150c2d086e301f60a4c1384f9982fe018402d8059028a3e3436091251f393e4e030805b1a96352403f8081027a3d7c88f882104a63e4c19e8f6d1f32)) (q (ReplayFast.packedGroup 6 0x214c1ce852d0d0d1e7e036879ea39f0d3c110477581e611dc09684c10eea1f8c40a51cba04a0adc2ca806b070a471624c83bf0fee20e43b9812d01e645ea8d8c38b076946868ca83bea33b036c8b187f4a2eb1fa442c806d23a9455e8938f6ea143050c7f1483b87d6455a342c03f08ee03cc1ce812d0fce032e42b87708007411406580028d070adc0d744a989ce1282065c4a90d6640e403080cb0db21b6c826883b2095032e81284a92072018406581c7201a1a1480c40cba04a40e4065852d0a564284341904ca143409481c91752031157e1c5804f23c112a625491e9201a071c812903900c2157c82691af092e052c0a287f71f5e3f8c41c80f305821dcc096455fa3ce032a254d039203212a481291cb00c2032c29591a28953032c2aa855f000a00c47d791e3201a12a48ce455f80c2023c8508753201a1f8c3fd855e8f3f46bc8ca908e8d0701848d784970d821fe43f8881d10ae214c3a48687011e0aec8e740cb81961a0c3cf807f20721b6482686db20961acc41dd1af092e208e3f88857101a130423c91c48f3f1a0c8129019038e4034065807f20721a162cd817f037a0abc8d59049213a08f4359855f0ff22074429879f209a125c342479f9b8e37141be82d68d07032c3599019234220ec81286d90db64134825862320720e148d784970b221fcc3fc8859103a208c3cf88530d061c2c38690490b2e46ac8068177035a14d411685bb0c15468602f805b2342403241dc83b2071423e0bb908e8d0b1c34342483ba03245d482691b1107640328d8c0cb20320184359817f0b3606f4157855f0ff220743ea82faa2eb46c42cc806102fe06f415782df0abe3f8c3f887f70932215c41c87490ee645d241dc05f057220ec8de51f1828a3f8a8ccc7e908ee216440784c490771e843f187fb1075032e06591e9010601fc8cc9038a3df16c42db91ed8ade0fc28ccd00d0b2a0e140e39025029605147d78fe301e612648cc83bf20661fdc2b788390ee604b416091db209947ae079812ca3d340648d590490b36472430790468197032c81c51a19ede1aee122909c81971aec8d0802d006a45cc81990190856085c06551e58a8a151c015483b80c241fa35dc0610d764134823883b201a475c7f19185208e018441d875b2019475e1c282c122da46f48cad1950ff1468635d904d00c246848d7483b8d7641342c88061203242748d5822d0abe41243fc85bd103a20ec38685faa363403402f91b123ad478621583b28d7740e435d900d00be46c402f91d7204a052c04780311f5d475e02f91d6a3bb146c27851d7811e001425491cfa30a3f8a254c05f056e12640968773107212a28e5c0312389428602f875ba34241fa35dd03902fe166403081bd055e0b7c7f1875b011e001424c812d0ee620e43fb86ba8eb701843a987e30ff61aee80c855fa356412429dc58d20f90ef602580c28007411429d852b0a5a428435d86b323ae41342af9047077a40948e5900d00be000c2cb9039209246bc24b870d23b9000e80c805f207246bc24b87f90fe21fd440e8857109e214c3a4875b0d0e1a0c0d5870b0e1a41242e080028abf1aec850855f20961b6c8e79024a3af1aec8f090a08d77479c85091e5201a071c8129039209a017c296852b235e125c3fc87f1103a215c42987490d76413402f82c123ae3f8a35dc6bb0d0d47763fc91dd0d05479e2aa91daa3cb15548f1c59b0b6146b6346855285bb01848d742d785ae0b7419e50a1a072018429590a08a7741148d690390a76478482683bd204a472c806859300be1b6c82586230d6646bc24b91e30ff2165c40e904910a61c3434151e38a7647841de90252396403480c904d0b26017c0bb86db2096188c3598385235e125c3f987f90fe21fd442c881d10ae213c41188530e921d6c29a86830d0e16ec385870d03564124001c60b049a000c7b751cb82fe166c8e551d380ba474a8e8c59123a10ef60e3900d0b360ef28f0c5990db240941dec3bd207114ee29d91c90b3640340e3902523bf0dfc80c468b8b220e148b6849d0ff21a2c8eec81d10a5476e2cc85b0a3b315bc2d9484b806a11d48c486450fdb212c3f651d3806a46248e3c689011514ee8239039070a14ec35991c70b02166c2cb8599201a41248268177038e16f481286db2096125c38686231099471e3598061077a409436c86db23a64134825900d0b2246bc24b86230df21fcc3fc8859103a211c42986450d0e11e416091c71f5d0ef60308385038e403480c817f037646ac116824520923dbc2c683bd0fe21fd442b884f0e921d6c001c08b0006036a29dd039208e473c81291d3201a14ec2a185370b2e166482485bd209a16540bb8061070a46bc3f987f110b2215c41187490a6a022c31180350062412c8198faf236b120c14e866c8a77018429d904d235e1fc442b8749236914ee8e9900d0b2a4764030853b236b022c01a85b10ade40ca29dc3850ea61f8c3fd853b236a0efa8ecc2af00c247447f182d3209a46bc3f888570e92475e045803102823eba8e8c061070a12648e883bea3ab1fcc83f40a58096029410380c08a7714ec2d851d380c20e140bf859b04a606f47f182af05a241348b6849d23a31fc43fb885710721d243b9808b000a04b28e7c1c7201a40648d5860f20913ef62388fbca11f164c8474093855e06f2048c5c10bd1) (ReplayFast.packedGroup 6 0x161ed8628800700140a18002835f16240bb8ec7035d1f4e14a833c80073f8c001806b207108ae039817f0fa50896112832304553fd603980989f5f462488584c4903f01a40bb91eb22ba45821dac3db07691fa601f83b48abf15d42af477f8efe0c7440f87e08f4301cc3f847738fc61e82341c1c90d05000e002814923be000a049c3fd0869000e7d780032072161c8128093201a072480c8ff4812740e4001902507a23ebc2c38385000a05fc03990191fc603cc24c87e9077e41343fb85a110721dcc04991eaa033050c0024ff59fc612648af4f6f8b3a3cb62e085528c5300fc3e7862907691afe0e486bf211e3b1e7fa85a8908f05fc16f91248fd30e1442347d58d721fca062c4e709550016763800500c240e2002c0031d8e00140e99025028a03120dec17f05a216840dc40c59fc603147d780031d8e00140e991a4836f05fc0de81bb0596090a062c0031d8e40e400281cb201a05fc0e99025203206dc03b80c5209a0b442d091b5037103160018ec7000a072c80680771ede003c1ea838522da12743f987d510b2038c3f480c51e5906de76380f3000640e41ea8385000a072c806817f03a6409480c87f1209a45b424e87f710721dcc09682af036e06f23f8c17f20890016763800307ca00121dac3830ab645e2002d047000a124476380030b4640e41fb83850b0e01841df87f90fe2207442b882f0e92462c8c2904b1f5e41248a887cf0aaa40cc1c58053076941268c28faf00061acc35e904d209240cc8b4c035011d411e8128ec700061b4c00284910b4640e41fb83850b0e01841df91690ff21fc4819881d10ae20bc3a485a9231e023c2aa90470abe45ca002c005028a3f8c00185a320720fdc24c8b6ca27f0e1489f46d78b420b4436b5169806a45a43e74bf780420472002cec7204a40e403080051fc646848bd40059d8e40e403080030b460fdc80c8771093240340028bf7048a46d28e2c47b073b0e0c1ce515782ee06ba341c1770b121a0a002c22d0006161c1c28ec700c20efc3f888570e921fcc42c87e90002023c016800522e645c406280d322ad46d61238446a3670d5419e41b7836e167c1228446a34f05dc29d823123654646071808c818b406476380030032464406291a6a3431d4c3f187fb000646762c3907ca31715643639150a30b00c4047517f81ba00aa8bdd185011d44fe24c83bea143161c8c550498c4e15e48da50458b4247327ded13f0ea51f66034915e89c3141424443b589060ed2225c3c30b65000e8229039070a1f6402c8fbd0d66000c763807100e63f8c80685950896409436c86db209a412c24c82c12141112e81c87d900063b1c039900d0b2a05dc0378f6f00e23f8c02c8385208a0adc22585970b3241248268231093a1382225c44b20714286311868721422142001d03907a6000a3ecd03900060f0c1e983c71d8e45fc81944e18fb206c2225d04500060f1c81983c323b1111e22384e1089545de2b2847b0c8d428641c87f707813ffe06d875790ae1d5a41bc84f106d3ef600183c30b6e41123ecc7a10fc61fec1e045b58136036a097c8650fb20c72001c003208a04bc0a785b49b8f03cc6e2c477007e043a2dad0450b6a000a429c4790981208e2a085b08b6b40e42da900d0b2a3b1c09788230d661b6436d904d20960b7424b86230ff220744298687058247c2411c12f028a16d4806812f00b23f8c81c8595070a12641df87f710721dcc0a58faf01e604b4160904d0b3247ba2dac12f00f216d2408d19d0a7516d67f18ec7207216d435986d90db64134825849910460b723eac03105ed04be81c812f00e640342ca902500e23f8c15b838500b247123b8c4990ee10bde17b808a883b15ac04842f78ea61f8c3fd9182825f3b1c81c8059025e01e4806813d204a071c7d7821580621d6a097cec7204a40e402c800f003600646e38dc51fc604bc408815107e212642b78771201a01dc2da8f6f0d66038c80c8f2d014a03040618215042e0e8420e811d04e63ef482682dd05761fe440e87d505ed3ef62cd801d003e1b5416b82a5037218bc12385c70aa51dc61c28770908f127415d9176902340e47f18ec7204a016400e800f00323ffc806859b093240648c187f10fee215c41c87490ee6022c0029173025a0abc060825f037116d62cd91ee825f3f8c763902520720e1402c85b502a21264097900d0ee3071c850412fa0723f8c24c8059003a003c00c80771ede038c80c8f2d014a030410a8771209a129c16e82bb0fee313441c81b30ee62fdc069812e8ee3166c6e38dc505ae06e4123841a8b6b3f8c02c801f1ffe40342cd917b0b6a1acc3b8904b0daa413415d91d08ee312641c28fbd0982203c408880d10b220e442b88470fee1d3c3b883bf0002022c2958531000a191c177812ca2f715bc2b6903323a6412a7ffc1c70b2a3ffa850c595234214b615b91bc891f0e0c296400380063b1c822814f0286409481c90a11fc6123c24c806b07d640cc8f0917a891f0abc15b848ea1434284812806b01320054024804520663ebc8ea86b32396403424c859b037a0abc3ba51d5813201147d780492066005403583850932475480682b723c31b443ba51d58b3606f42da82af0aaa1a12896c69d05cd204e39084bc891f40340bf912c8917122c26b848e8a5b11dc01f84c1101e204c42c881d0fd2))) (q (q (ReplayFast.packedGroup 6 0x52482387f71f8245ac24c8128a2d73e8423b91a0a03311dc1cc4fdf813e0f0c82387f7055a01941f58fab829e050c0a490191fbe3eac8afc49923d543d62b68d3d8b321b542d840cb813e03541f590310786032c001468387fa10ba065c1431fc2053c0a490231f5a0adc06540d5813e0f0c69e8f651ee23db43cd900d02863d8424c83bf0ff61dcc34180d49a7b34f487a900e9a7b053c04f83c321ea409c81d90470fee0ab4032814302923f947d884991a7944de2ba83b6a1eb187400141298a52130a06ac14f1ed1032e079803f08ee46841c1806502ee203c40691130d72032c879839d025214ac06a81b0a0ff46643f150438fce0e6280ccfdf056e40827f5c1230d713fa67cb90468c53036c31483989fc700ec8af48658aca0e723cdc5890b2a40ea04fc865013e010c0a1879b1ec23db424c806b0292053c7ac8ff51ed23d9415b859523d645bc1df4d3d856e47aa3cdc8650f3605240a78d3d00063fa403384992306294c3fb8fc10b6e1acc7f14fe98f36050c4328149013e053c0218ff51a7a3e847ec90470fe6444c8c58fe78ade15b47ef8fe91e4300fc8c44d3da316408c7d6856f0ada40c424582a9226e41023cdc79b00e634f2420c4971fd51e6e0a78865013e050c0a488411ec23d647b48f711eca1e6c7b647d989321f62420c0031082408c7d49027200e411c3f991130fc640842af86192051210679080631082402c80784990da6460c52987f71f823f8e22e84c29083018c15b8841039240ec7d8904709323dd63fb82ad23d5210615b916520763eb4369884122d64062790cfe11f423f947ec86d30392162482380051f2e3f7c414855f231e3f9a78ac2b722c934f604f8d3980860262432c00310ca3f8a639c25d06620b824c4c17f0b3e44c4015826d020114be83f9014813f0524001809f1fc6050c42c90fd090e14840a489890a5e1264639845514a514be8188f2b0a5e3eb24c4cf211fbe3e84297c40d08ee31c2290c3fd086111ce2c39192856b01cc82641af8932294a095c4990936410a04fc143035e3c544328003013e46547b8409f9ec234e469e80491eda0e1403584990b0e26241df87f30fee0ab47e0852f0a4214940a4814f1eb23da4079803723d61b4c09586b9056a130404f816f08e63c6e3c684d28a5f130c25f86c708e23dd20d7d19510ca01240a18003035e3fd4297481f9fb612648c187f7055a47ac7d3452f829e052440f80e50a5d207e7908f2f1e4a3c6c794879b83920adc24c881e8a5f14a452a41af829e05247f0903b1e56408c7d68063013a1b4c0798037035e3fd480541af82ee0adc34181c9035e1e6c29786b89637120c87a4b0f95d62c3c1798b1aa34314a4262486590ca46562b7918b9036111a432c86500050ffe1ff80a8a2fb36fc6e184f0801b0ab4006510386da440a580cb0105e60bbc5844b01962a0bd4580517b881a3e628bcc56b0b6545ce0728f26a2e31cc43f3516da2260e728b5c55f207945968239161a32a41228afc40d1f0d457637386270dc944de23b8281184944968759046a1fb137c27384449eeb46c42bc8f74a1f30abc35850eb8ff6438e3b981aca0ff406c0e49004a09b091c825c59f03753f8e1eb83cd2061216626a88589ebf1db4006486587c20f3481d485f8da6001242cc4d90889215e03691b690ab01ac8b8484b87ba212a428c3d522d5213e1a390ea8d7f162435f48458b1a469a345c06b0d151dc60368770908307248b248398dea438a413c34921f120961c58fe2903b0f448c5481b8b2e16ca40cc38b22f9205e03691d68fd30e148b6452d80da14b216dc17505b51f963778f5e82c305540b0416982ae05a20b7c15702dd1bee37486fa832f05d40cb419182ea06420cac1750329058e0aa816282cb05540b2415d82aa05720afc15502bd0e5e1c1839687330e0c1cc439f87060e7a0b8c15702e105b60ab816c82d7055c0b541b182ee06c21dfc385077d06b60bb81ac8e1f1bac38743c1870a0f023f1c3db0fd11e363f2878c8f031f943c047678fca1d9a3a0c7e30e811f5e3f187d68ea71f8c3a9473d903a1cf23fcc81d0ff1200642088008f4f21043d3476390821d8a3e0c8550f811e9642a87a48fbb217c3ee473990be1ce23ffc85f0ffd189643286248fbf21943ef47c790ca1f1a403c83910a11ff642788068eab21643aa43fb90ae0fea398c8570e61189642286248a6b209c29a47e1904a14d2269c81b09a51f7e40b84d28fbb206426943fb8ffa0fea18ec7e106391f6e3ee831c8f531f7c18e47398fb60c720f1c7a903c5003639c800c8e631cc4006473d8e7a00323a0c741001914ee033853aa09301b48de42dd87a60b720c9c5630325411e036907e8e0f1bbc383403d839e00f2214c38b085111fe1c5847e84a701e412950458b3610fa080c159020118ce379863283df06040f747138de21c4a38bc6f10e2d06ee0bf81ba837305fc0dc41a782fa069a0d2c17d034906860be81a0834705f40d143b187160ec21dbc38b076d171e37a85c68e0b1bbc38247038dde1c0a380c6ef0e0109c60c18270833f05f40cf47098dde1c221d9c38b07650ebe1c583ae908f01e4423503980f246ea35dc0770d752a361b78a8ca0670e2c89b50258a1243f280cd00b20621624002500d80ce01b47b24fe388460eca763c33106560b8a314c7570fcd) (ReplayFast.packedGroup 6 0xa340db8243003206e40f782cd06793cae29d8dc39f8e022a07ec29701f93706202907d232e3e626decfe921151b3e36790da931300fc13e8194903f15ec0d247d980820f240ca913b22a11f56133836d05c91dd608c90ee820304cc08047598ae2068a39dc46723b908660208569025a09f43f78743032904b623b839c81fb08640cf40e5a1b243442b7882481b7110486c40678afa0692032d0af00ca422c03980670e761dd4247406780ca422c15a90dd00e603f47cf90d700ce14ec3fa91630eb23d5c04e87d521b2039406d822d226a0abc0a1812d20051f56032908b00e61dd486881491fae1d647ab803701fa3e7c15a90dd21ae14ec3f9911308ee0ed41ce90db0aaa166c3d0c3ed0b651dd602483e901311d6607e8f9f00ca422c15a90dd21ae14ec3f9911300e605247eb804301321cec1f683e921b61f8c868473b80ca422c07e8fb2880f15f40d1412d81fa3e7c032908b056a437486b853b0fee0ab40a48fd701e6019c24c812c801b03cc006812c878308440d140658286400c86b81491fae0f0407e8f9f00ca165410f84990fee0ab48f582b7080d1bfe10f84990d0b1cec3fb462981e6027401b8525870a1f5410f44958b121e4441591a88927011c0cf43c18782436c1e890d687830f04247d0d1078e435a21cc03f070603cc7af8dc68783095486c83c301fa3e7c032817702923f5c024856f0b7e20942d980711eae160486b9003013a00dc1c280f309321d043fd83c084ab0f3486b40fd892a01bc21c825521a216fc86d80490132435c29283c30286400c0358499043e1fdc15691eb055e053c86381c901fa422a12ac407087201bc7478e8d091e4144023825521b60724845822b048a14dc89a81a3034a099c107820506ce0cf212ac04709260f0c35d83ed0ae2422c86b90d9034616541088f57081a095424ac1491fad095612a84950fcd124e21c806f0132011c828814f218e123e0e781c121b61aec845443980de05247eb843921b616fc868803f091e011c8288569029e431c13e81950f261db46e38492891f01bc04c83c3091d16fe02483eb013116d63668004891f123c86d86bb2116435c2ca814f0286052486390030fb23f5a292c5810b1208ac845448fa1ae161c24744398872187486c448f891e12567cb821f0927050c801448f8ab61f9c41487e322a23f5c369814d218d10e622084338c264372203c14f218d0fee3a587490f2243cc0ca8f8d035a455c1a0827b03b60d6c39c87c9058d0e6602f81cb23090cfe21984d90871095601f901884a314841fe84d50885032e12a859f2245027e12a904a8137026c7b6809b0196027c1e182511ee616340a18f6100d6126410f87f7055a01cc0a4814f1eb23da48f582af057644c42d08f7684a30e1403983c30b3e44c4157814902863d647b0806b093247ac15687f7043e14ac2c386851ee20fac7b5421f80d644fa095c64b0aa50436360848e8143188c8c48687100e1faa04dc0cb0f4201cc2cd9131055e027c1e180030292053c0a1809b01ca028403384472356207a050c0730b3644c415781bb07d60f0c8188fad20463f8480b8383007e11dc3688063209a08f43ba903f092a04342df80a1080e0fec821409b813e0f0c3d080cb00e6166c0a481430136025c0dd822d088e46ac7ed849900ce460c44787f521fa458c2da89888137050c0a78149013e025c06587a100e60fac04d9022821b3cac0798dc31b8236f46df82af0eea04ac24982d7067e0434202840b018e087c81e410d807e11dc1cc8fdf0fd614943b684d3021a1e040b1409b9fc23eb4818859b037644c411683c30006111c12886d108ee00fc03186291e5603cc6e18dbf055e1dd409582d701361d64889876b073246241ce810f081641042aa8273207a1b5431386ff0cd1026e06d809b069e0302314c09d081a18a27d0c36707013dd63d887a88f433ed47d080670006032c04f83c307de01247ba917320361e842c3907d0fee3f0430c901d0aea10ac1db84710286130424c8fda9eeb3edc7d0809f00ce032c223859f00e60f0c0a4814322623ec47f282af09323dd48c14fb7813e0fbc2238fa10196167c033809f0786161c83e87f522c601241c580730292050c0dd822d01b6026c87e89889f6b032c7d9c073209a111a7d5c26705453e86001861d2075299e23b8fb0908313942778444900b161c2ad918c8f431b4c35e90150f42407a25fc65f090903562cb91c88197032c06a814f0da23da206ac0cb013e0f0c06a83eb097e402c804806702863f6424c91830fe61fdc3b582ad029e05248038fa51b8e0bc48f544bf81aa032c032809f0786403482387f30fee444c1568fc1013e0fac1e1814f028605247d588050d66000c420845d097e11d423b8fa91f6a1b042b691db1f6d2016359800314ce20142058841097e111c23b8f9d0ad63eca420c49910823e842cc8fe70b61299e25a84b914ce216487e8486a01b1b440a7902290ab16541c2806502ee03cc01f86b9019e2152065c09f078603541f580cb1eca3db47b5900d0b2a050c7b08499077e1fdc7e0916ea31711dc260516f8292130423b8f589fbf13148858398900b411c402845e8197027c06a83eb0786032c805900900ce050c7ec849923061fdc7e08149098204a623b8fa48197027c06a83c30006032c0948fdea2d70dfc79441298286)) (q (ReplayFast.packedGroup 6 0x70c06d9050813f01dc04f40db81ca019478981c70396431c86d85711f5a3e7406d830d0349036e36d90df1ec23f5c23c86b30112039402a90d1032a1fac7e084c50a52036a0cac0651e2600d436d918921bd03662c486d30f9d02260328f13032a022406c908b029604f486390030ee2435a0cac48f0112014c12a8194859b04bc3d5820084ab022406c908b00ca3c4c0e181c7039641448638fe921b506560ca8f571f3e019478982fd21b6403486c80e704aa0b3217ec1951eae036484580651e263e7c1f28373059a039c85790d90846031c0f8821120a200cc24a82da859b0bf41664373832a3d5c04480530aaa15742ac905121be0a840d38211215d0bf606c908b00ca3c4c7cf805b0e9243cc21990db0b120bf48ab901f06e6431a219c7491f2e06547ab80d92116403486c82551f610bf6174882f01b2422c0328f130b120f948d441958112014c06c908b1f3e0194789819521b6072c2c482fd1636437c2ac83e50d8e40fc7de85a885fb036484580651e26065486d85891f3e072c1e1903f0e9243cc02d915706e60bf4863437381b2422c04482b7027a400a17ec0d9211601947898f9f032a436c2c481cb207e0ba4417901f235106567cf80651e26038c01780d92116016c86b859507a606546e18432832b15bc40d80e4817700c41ee812c81130194789808920864362044c0bb1fae01947898f77218e036484581c700623e7c02d808901c63d5c1b9808f1f6e3eca044cfd7017601947898f77218e036484581c700623e7c02d80890e9e06fc0ca90510d9e434429982fd04e60a0486f87558af60682299c0e50d6614cc86d85711f3914ce0328f13038e00c42c483df0a651b3e2be8055034506563a781bf0e961e440328f130062039413e803d032a0bf486d85690d66165c8ac90d086e71d2c3c880651e2600c41b9905104fa00f40ca90db0ad24034868437386e6434421180c686e71d2c3c8911300ca3c4c01881910aaa15c41b983df21b5064602681a281773f5c0328f131eee431c06c908b038e00c40bb8f9f00b607c485786cf011221d43a587490e9e1d543c881bf032241441088f57013a02ec3988a11020a1cbc17e46cf83e20194789803101c63d5c108905104fa06443c98795037e0ba417e8fb70d9d064613e81909f6f0194789805b1fca023c0718fb71ead410e1f18f77218e036484580651e26071c7eb80311f3e016c07380890e923e5c7d8501f8aaa15742ac905121be01548184feb8afa407a7d8d04721ad3dde1bf90ae9ec301447f44e8f8c5609c2219c0651e26016c1e184328eaf147c38b40d981b242ba1b9c37313124142299cff321ad0dce2aa857d0af60dcc86843bb80a215ec15081a4859b01940008f12859715f402a83b6836f00bc7f940d99f3e0eec07282470b3e06e482180e5048e167c0dd8079001e06e40328f131d1e3a3406c90db03a607448639051059a0b2c7bb40d9a1ae0e1480180651e26016c07281b71f3a0c2486381cd20a23d847ab802f013a038c045874b0e923e5c3ab907d230603642998fea877703942cf8f9f1f62436c8d5807921ae400c0db90dd0e923e5c86b80651e263e7c02d83baa08714e4305851f209506de0328f1307860f2c0db85b29f633e7c0328f1320863ec486ec0651e26016c81f8f5721ba4144019808ea1bb01947898211009a068c2be916921a1410e0328f131f3e016c821504b86de1c5a821c0651e261d247cb90d707aa4672820c24504c140fe017805b232140f60048000a0630a6c0d2501f80aa46c2219d07d21ad0396072843321b540662b4812ca02f44e43c7500d8ade0f9c7ffc04f10493fa62b88fe785320692072c0e5215d3f9603280891e253f862b48f989fbf0f2c83e4f5f8ea6023a07ec56922f503967d680651e2603947ab802f1ebe03f486e90d70b1a468a7ecc58d1fb13f6e1f385b29fb300bc0748ff29eb30464153458f84ce0b92072c0651e26039401680331eb24142072cf5f01fa01947898fd9211603943a48fb7011d039686e858f1ebe3e5c86b80e520f93f667af80fd21ba019478986bb1f3e3edc04787491f2e14ec86b4fb781ca435a7afc0651e26017c02d908b0d763e7a1bccfc7043d03960328f1301ca0f2c02790d0836f15bc86840fda1ba01947898e8f1d1a03f40078fb721b63eb47af8f57009a41440e181cd211642bc863859b06f206da7afd0af1f6e436c016800f1fb2422c0328f13038e3d7a7ecc0651e261aec84e8f9f045a016c04e80e301163ffc3a44fb7801e00440328f130396074484590af20a2015402690d11eae0f7c86b80651e263dcc7cf8fb5848a03821b9d1c521bd03f686e80fd1eae3eb41b94fb3a1b63ec61ea90d69f5b435c03283d31e250dce86b80651e263a3c7468f731f3e0dcc86d81cb03a6074484590c7215e414403b8245226a06ec16582cd0a6e3dde0d281a3052e081419e437380ca3c4c7478e8d215e1aec84581c3038e41448638571034a068c1078205051a0dcc19e4f73805e038c7954f6d8b1a018401780e91ed7370c83e40e580ca3c4c1e183cf07960392795c05b1e5503f60328f1301fa414485781cd1ebf0dfc86340fd80ca3c4c7b090c701fa422c0e58f5e9ec3019478981d31ebf42bc86d8f5984221d6207ece8f1d1a03f485741ef861e16c207ec0fd0422068c33885370a72) (ReplayFast.packedGroup 6 0xf7420782310b2e166c2cc8dd304b237fc70b805f074a11fe6e182dc846333946fd83dd046215ac19b8325065a16cc2d8847f1bfe1704030842501160e9412c912f0c430c241c0442587ba1d2c3a491131f2e46fc16e8e130daa385a118c56b046211842d94231866e0cb42cb859b1c1e374c12c8dff00be0e944918d43013a08c4408440f812237ec1d38ce5002a005c0c9856b1f2a103c21285c101aa11fe2a985e50d66188437b864b1c26159442544259c1e1854701440f89de13942cb8442874f064c0488dfb008e01146b18325066e088468a84dd09d611dc24383a71c063e542068ac117490e9e2b584e509d60fb42d985991bfe385c25083c7092e31da048c1931a2a0cdc19280550092014c1108db119ca358c1d38090874b056c07180e11a8502460248ce5005a0244207859b0b32374c6ff8e17092e0dca048c04919ca15ac1e183a507ce380c6ff8f6d0122383a207c04919ca014c26e84eb081e10848ac847f0bd6195c244440f9c0603a41f180010e9a1ff4701852915762ee405c845e874f07340e18df71ba61fc481c859b2262385c6c782af00ba126c8f582ad0fee0b746ff4193866e0c94113840f1c1634542128dfb009233940c983d31bfd064e0248ce500a6358c02a8db103f200b427284eb032607440e681c3074e381c6fb8dd30fe240e42cd8e17094a363c898849b15322f2c08583011751064e8c68192874f012467280551b62014c26e84eb074e12245a281d1039a070c7038df71ba6166c8b344259a2a382c20784ef09ba13ac1c88411086e10940fc8db100a2358c243847715832b040598a5c884b13742778391086e34547058411081e0c9419b8227084a01446b1839109ba13ac8c7442589ba13bc1c884371a2a382c208840f005a0c9419b8227174a015c0a58ce51b6210442b08df7039a064c3ca842507ba3e625d2cdb1008a358c5d2827d029e37da5d2c32506662e928c8c2731b892e965d2814f0545463e2438477177d46363ca82e901b545ee1f38442a2e745cc02a804919bd45ce67680471b75248e0ad80e0881f0c9419b822709de056426e815b1c1634548b98db103f2103c21a8437071600ac0bf8dd30a8e14fc47981c51fb6381a207cdb103f205640ad8923081e10447018dfb071600ac0bf853f1ba60ecc1f48ce5038623ca8b9c325066e089c492c15902b6068c0be853d0055248e0ac815b1246249401542bf83b61bac10082cd0f56218c3da870f057e08d23f2c50706aa1f92342c4970d0a46ba8b7c29b034145b605c816294af12dc25c8a56a2d3025c5065163871e128a08dc11b0cbe122a3eec5110dd6055427c87dca2af07ac12d513f8ca6198c2a9513b8a8614dc336513989f2434a101c08701e107fe101831503fd031628d80c50899434e1a380b302c543361fe84369e17433478583cb21a5448e34a851d0e2d434628d813309491a9e35390d0a21b0dc489450df8c7a18fc63d50dd8b4206e286dc3512229436603b9134a1af076c2e980b90401434609c82e4a18f1f0414350c18a3a1c62857c4030151422e2bb81a28737150c1cd5051825e1eac0fe504b8cb20a92821cfef047140f628f8718a03f15dc0d050038d2e1c5a7f7c78b0f753fa60d5823282cb1ecc87681649fcb076c1004fd78f821eba7e3c6590e0906ce0d991488fc31cf43f04fbd8b4e3ede15781ab05e641ac7cf90c09f6715d48d84fb1823212220b8c35d0a2e049c33c8171058e3eb63e587869f3f167c0dc4f7780ee096a7abc1c320b53c4e11382211dab15dc0d24ebb88ce128a75bc1ab0589394e11d87b90f9936f613281ab0f521ee411a4b1b830a088243ac32b0445219626684188f27441c145475b868213ec05c810b02c91d3e2cd81b88aab08840f485e48a67047c33982e48a5b15c40d044c5816e034c0b78e53092b1d8c3c4448f891e1254036806b1d6d12562478ed500d23aea247c05d00be01847f7437380be0f4c2ca808f1f8e0efa17ec477007e44341ce40f981f200aa12ac66d0cce099c8d940e581ee09c2065c0770195036e81e808e81471edc11c40898f721ea2032cfad00ca3c4c051905100660394044809f2116017c06d919f21ae3eb41b940a381ca019478980a30786435c1ea90db0b2e10fa051c0a321ad065636388528147019478980a31fae00c40728089013e422c02f80db0eb503d623d886481470bf486d80e5032a01947898089013e422c02f80db00a23fa412a80f506e61d24051808e86e70394044809f1b790bf60328f1301b60bf41b98fd700a20eec14c90df034a15642be90d1006a10ce363885086e70394044809f21160194789805f01b6085217ec0e50112027c84580651e26017c06d90c704aa0dcc0ca80db0112019478983bb01ea437c364855910a2028e01a802f21a23d5c051913c832b022403a90d700ca3c4c0ca90db07aa0954072809f21160bf40328f1307aa036c02f829906e708547eb42fd85fa0194789808921ae065486d83d5001e039404f908b00be036c0d285550afa15ec86883f321be00d45a9808f10a21d2c31f916c85fb0394220808884ab0394044809f2116400c06d8f15218d06560728089013e422c86b80752006003c06d8571034a09cc0ca90c70a5a0adc3ce81bf05f21acc7ce4195801e15c40d280e5061e3e7206dc08901ca0194789809f2116)))) (q (q (q (ReplayFast.packedGroup 6 0x3e34492878e8847013c2114f2d843239ac1ea83c919f6390c0218423884643520b9c1ad1cea08647358d390846390c1e482191cd634e42118e43080a06b473a8337064a1394275815b1fbe33ec02180c10286088c6d084a302e63cb27efc55b0b0e00d45758f989a730cdc192815b0186031c026822295d701843f389259f2e3f7a0d6d019035a1dce69c8cfa835b08647359019201a390c01a91691bd6017c4928e5b079616548238aeb1fe61fec3b981ad045a034c8938d50924b070c7058dcb009a08444925169a33e382a80cce5b032634a40ad919f1bd601b42ca91a7208e1fcc3fd91130ee61d4c80c81ad045a03846a8903f19f602648b480d315d540662db91b719f602642df8149005a011c7218d792032372a8dbc15902b6071c0e18e2b1b961b6c89e8e89237e390a8dac3d319f5469e1e98cfb0b7e0f1c721519f89de139435d91ab0899086627784e5089e086422244078b1a16542c88e851bd63a3412381bc8433382c10c8dcb089e0f8c0378cfb00ee37ac0e18e5b089e382c1f1806f19f608646e5803300ea0dcc6d043e389de13940ad91b701c1086610c8d29089e0f8c1088e0a87c7013427784dd02b60324203842e8003074c0004219889e02ac8da8d5107c6467c6f580770432064a8cfd19f19f6469c0e38e2b06fe382a10cc077209a08621f1d19f07c633ea8d3d19f19f6017c01780e9234e02328cfd1b51aa2113c27780ab09ca01bc8cf8193236f09342214f2d82b2056c79651b5819a113c42051b3a06206948d4c2990911469e3a48f97208e396a8d2c51902dd46866f581cb1ce9467e0ad806f01c1466670383d51bfd46566e681d11cf1439687289fa98ab06ac62a5193879e3f628c8c01d003e165c5a24ba58b82167c19683330ad62e9406a90010d220b92588c69509410dce24c8372957300c40a58d0a8ee31b648ed4525807a0cdc272832d09d634542928d4301c6339403880731b1e095c6ff84a30932053c6e98d8f065a0ccc6fb82e1056e1dae58880d317e1149602c800f09ca13ac037807700ea33946ff8dd31b1e03a401781770b2a380c3b584a307a612643b88ab91bee02b40a5852501e6358a3b5c02f0786165410f84990ee21fcc1b98df70ed6072c0e1814b1c0e36c46b1857107ce069407991911bf5463e8c983db231d464e71c83d11c7d463e1e38e56a31b14f429f802a81fb15d402483e901f9459e27284dd09d605240a1814f090e359c2518d931c36387c23b9159893226aa8a3c09f108144be0ac815b22170e2c024802a943b293c4f980b914393db618780d49e5b05f4023802a97730f0c04c4ba582fe2d162b5833309d6170406a85530db61b643194ac18c961c124c5c6db0b61222e19283330a5a249402882a690df00cc0178d0e8f23223c256888a877f11d448243a787a233c2150c69f0e2d086627784e50885036e03083be815f0a8408e40918b82400201ec1931a2a024470380af1bee1b4c10c8ce5005e074c1f280db0e960ba48898791105e00f41c58dfb1bfe0e662c387ce807b1b4c01e8dfb0ab6462406c87cf168a384c6e985810b06385c2b9862702fe3cb4707403d82b2056c89e803d1b6200ac2ae817f0b5216246e942198122381c0578df70da6064c1cc821902fa05fc6d88dd30aba073c2c485a910520e9c6ff42198122381c0578df703260e6410c86d302b2056c015838b1bf637fc2ad81490286358c6c7849905f908660248047008a37ec6d88d63039e08621ccc3db17723db2057cba50122381c0c98ac11eda05146c7815902b6053c0a58ce51ac6017407980af00560e2c6ff83f502e712644c540af9a2a33940178e07066e0c940be817302fe08846d88dd3038a0e6445388f310de02ba5d2cd150122381c0c98ac11eda05146c7833702b20c94272815b22c600ac0be817302fe08846d88dd300720714034814f029633946b180db114e23cc43780f3015f1d2c05786b8958302447038d15174a374c3f88e17225e363c56083d11bfd2b0624d86bd1582442c0a78ce4a21723e40ac815b03a236c489e80511bf6358c05d910b23152b0647c8ac1168944be0ac84e509d60b3e16784a102753db61e183db07c2370e6fd8e03179715d407e4ba5974a0f941ed8ce5177301246fd4ba5974a162447c8d1523522b06016882b105e444c1748ac101b633925d2c1c5039636c40238ce4968b161435e85a8958301240228dfb0fc6358a47cc55b0aba37ec02a8db0807b01540298db1007a358a408c0611bfd08c60ac815b0a9e451a07ec421076502460ad8159012203f40158231032615ac408484b8db216c241dc061039a023a408c5b1064a0cb41c0844b9bfe0e2c6fd84e509ba13ac36d86d91c26121470b84a108ea125c4d5440f838e023a1d2c6570e0903f66ff80910462064c2b5844b074a339468a817d1b6200e40bf8dd3064a0cdc11080910462064c2b583a70fce103c0e08df7102237ec07e91891c06384c1f69166902308c426e84eb10760fac36d91b1029a1222207c4ef09ba23cc45388f901720fac1f6843111fd0e9e0bf8dd300da16540be8db102b243cc7cb821f235e0efc6c78e17092204ec16982af1bee070482443a59a2a05f46d8817f1ba60c9419b8221038623cc45380b310e508c60ac815b23c902460c98d15066e0cb400b8015005a02446fd83a719ca) (ReplayFast.packedGroup 6 0x71c1bf8e2a815f00e40068047006e0fd42b88e4300a235e423b8cfb00c200b41e1874b0e92444c7cb80f505ba3a2474680af23b5021601c804d09ba13bc01b84371a522a445bb80b5141d00e604283bb001a0f0c01c8e75043239ac72d83ed19f601840428d79006e390c23b80af09d613742438571064a069414d8e2b020e3a343138173a22a199a083c6c10d0902be35986d50d0a0192042c2191cd6003401c8e7507da33ec72d80371c8615c41e1832506663a248df87e71f2e0b747468599010a069442582a6810b003410c8e6b1cb60fb467d83c3006e390c74491bf0fce3e5c16e8e8d0fde1d4c3f58fc108ea018401a8f611c561b2c20784c11bd61264042403982fa00dc721800d02b2139426e84eb02b600e467d8e5b015e3a242428475020e025409f802b1b42458c8ac4107801a00e467d80af006e390c72d85870ab605f41e18159064a0ccc0ad8d79007e04b43f38f97043e3684038802b0a7a06940a382a6815f003401c8cfb1cb6161c01b8e430ab60f0c3998e2b0da60eec6bc800505fa072424b84991bd63a34042c8471b4100e601b807d0b460fd40064037843239ac3c782191cd6003472d83e919f601841f38e750b0e0f0c0ac84e509ba13ac0ad80371b9644f402a857d007235e404291a103a601dc03c8e2b1aa236842519031093218a4744848908f22692042c2191cd600341f48cfb005e396c03083e71cea161c1e191a2807300dc6e58055043239ac00683e919f600bc72d806107ce39d41e181590072023c174882f103a3a2424180ae807315f402a82191cd600341f48cfb07ce39d40e981a5053238aa01bc2191cd600341f48cfb005e00dc6bc8053043239ac00683e919f600bc1f38e7503a2157472d803908663a2201cc0371af20864735800d07d233ec1f38e7503a2157472d81590906047414e8e2b0da6214201bc2191cd600341f48cfb07ce39d40e8855d1cb601842c383c3199e054c8c288510e921b1c36986bd1f2e3a247158e8d01b6087c24883fb0dae37aa006c03902e600346a8806f048900360b98039001a36840388244801b041c7218039001e0864735800d006e33ec019802f1b9634a42be8824806f00341b98173020e390c10c8e6b010a108c67d8d29006e06b21b9c3731cb6047c6f584e5065a0ccc275814f094638ac1708499056e2912006c0390ee633ec72d838506e637ac0bb81071c86016410c8e6b084634a404e814f029238ac6bc8499056e00323c7c4231a511dce1b9811f0072033403e807a86e705cc01c8073048b46d472d417380720dcc03b8d51048a33ec0b981071c86086473584231a52038c5064373848a33ec0b981071c8600e410c8e6b1bd61dcc6a880750846396c6d08d29005e0dca3b9cdeb048a33ec0b981071c8608647358e5b0b2a108c694802f01c63fca122c1730072016427284eb00de01cc0388d511bd6396c6d084a30b2a126410f8b1714a61fec06990e282e7041c721803900b20864735817319f601bc03980711aa237ac72d8da1084605240bb85951a5218a46bc4173820e390c01c82191cd61394196833309d6091473a900d0ade05cc69480e31fb635442cd859900ea37ac72d806505d612ac6d0849d05823132122c1071c8600e400784dd09d607440e98dcb1c5615f40d29031235246c20b9c1071c8600e400782191cd60c94272832d0ade46c47ed85b70b2e1664410824914b21c7c52d41079c16041c01c84e509d605cc67d806f00e601c46a88deb1cb6368425185950932087c52987f310aa06b60a48d7882e7041c1c8803909ca137427581731bd601e472d8da1035a38ac0a584a31af2121c24c847718ed06b60b98deb035a074c0e68e75208a372a0d6c1731bd6041c01c80791b42396c27284eb0932128c5b64173806a041c01c805906fe38ac0e3840f0e961d24174911321e63e5c4178e5b237e423c06c8e891d1a39d42cc86270daa215a083c3c71cb500e60d68e750072390c1ed81731a5206b473a81930072390c08382451aa202742ad803b070613742778437066e0c943b98cfb01c628744f9887f045201440cc8d79146a042c082839d00b645c23b9c1070072390c26e84ef02e610dc6948337064a13ac0228047090e35e41148477156e31c405c8bb6848b0864735815b0882038474282451cb6160c6f583c900da1dcc0e581c519f6011c6e541078072390c0b98193035a39d40ad878f01c2396c1228587079237ac03687730396041a3c7c0391c8606b473a8d510f1e0f2472d478f82e634a40ac815b1102038c083c09919f500e60b98d29035a39d419b8159064a056c1c5913d045200e40158e5b07a2220445980b3124100e60ad8159227a372c024805319f635e43c783ad1cb606b473a81d102e634a401c817503260e142c383d500c21dcc6a8809d01c640fc4f98a510e96041c35c477382b61dca3c7c15b02b244f46e581ad1cea012467d81d1066e05cc1928229032634a472d858707aa018450e80e31aa21dce070822d048a41f48758dea82e7396c0d68e75043239ac2118e430ab6056c0b98f2d0f1e101449280c103e208446e580411fc21fbc3a18f8d03a21dca492cf2d043239ac2118e430ab600b4021804d1f3233ec6e587ef00c207447af478f8b0e086473584231c86156c0ad80c3018e00b4021804d03e233ec6e5806103a2)) (q (ReplayFast.packedGroup 6 0x188c34440f380b6038c04e84391c7e392c1f281950876022a02ec4e509d61294016917319ae334466d8cd51a0a0e0c6e3847701e60274031849b0ed226943984031848a01a41fd803119be33dc0ba806900ba33540b9c07702e5017603482cf19b60174826861319fd0176031800f013633c41d38cd10b0e18a40a58cd68063091403483fb059e15740188423001e01dc2c1805d01c6026c692405d848a01a41fd82cf0aba00c472b849907a63724019805d05ed108e122806907f60b3c2ae80311b9200cc02e87f11d02108c241874901160f4c72b44839f2e0b7472b4423848a01a41fd82cf0aba00c40b9858301c6039c6928e6706e7085c21380c6859f056427284eb00f2211c167403183a201a41fd824506e60f94018800f009e413468791951b7e3dcc0b98d3a806301740e8806907f609141b984231aba00c41c583e502fe13bc0ac84e509ba13ac0ad802b22fa01dc2c38583043e1fec3a9808b01c6026c68744238aea0e2c1f2817f09de056427284dd09d6056c029802b22fa01e42c38d890932087c3fb8fc108463ecc1db842107ed108e238848309821b1c6e7437383a20fec6dd8373029635721b9c3e503a213bc27284dd09d61f8c3f38f9706e637443f881bd00ee091c8be85830a7646521b9c2dd1b7d091603486d706e60914211437399d20dcc67b46d780d20f3401b821300a20134007802d00aa413482086d719fe184c67b46d788661b5c3b98d251c7e0f740718f2b1cad1dce02d83e503a6359c68d8e1b0fc6038c8e343cd879a33dc67081c919d11b5e71781d31cf110ce6a681d31a89103e2198cdf19c20704674409b82b6026a1fdc40f07f633da344c7ed22ed160e6a681d11a7515766ce81d11b11101e10985e6879b0f342034433886607340e38dae886737640e18db68847389c0e88db6848b074c122440f881e379c0e18dc8881f072c0e88dae880f389c0e58dd887f733840e28cde879b074c0e38de686e7073c0e98cde848b33dc0e68dc88433166c8bc417382b63ed204dc217018102062bb821d034501a60a18149010205cc0a7815909ca13ac0ad806906e60fb41f584a3043205fc039802b079a091427584dd090e053c6ac8d9708ee363c192833301350f3627584dd090e053c19283331ade38e423b8dff013702bc04d82a304fa259a122c4eb09ba121c0ad815900e605fc01584991356467c6b184771bf5026e05786bb0135086627284eb0946053c196833305c2091410c82b703820f3424c809507690f3627784e509ba13ac6ff80af22f90ed60ac815b12f225ec015421989d61374243815902b6357c6f082191bb90dce0b9856b09de139404c806f05d3206c22642459b1607046c780af1b1101a61228ff500d23762122cd671b26056427284dd09d6056c1f584871c36128c70f821988ee12644d589a7012a00aa034cd9300d205dc6b384e509d602640378d450946387c24c8595043203f42af8e231a360f3431442199ace137427584871c3611dc1e38c7682e7053c024821902e6364c6b38e1b1bb201a423b809722f216dc70f85990d660f1c3428e34843315ac2cd80970b6505ce27584dd0092121c02183250666053c02382a300fa13bc272832d05c205cc6c48d5d1b5e45cc23b82b7012e312c1e3917c82e713ac26e848702ea07046c58d5f1bba344413e8477183e28e45548b03024a02b421c4081829e05cc0238081032e06b67138dc90382379a0cbc197039e07246d741979b6e07146ec40818086011c024802d0102065c6c98d67001e010c01e82b51c5e160c0248e1b005a0ed41ed87e71f2e087c70f4197808e01f40e78d891aba45cc2ad86d307b60bf424c8dbe81030c9419982a31b3a35d47138dc91a4a03cc13e8e3f0ad235d426e84eb090e371423b808114722aa43ca80b3032d05ce0a78159064a137419984eb02b605cc6ba8e271c0e02bc1518dc9038209f46f3817f00e644bc0158e3f090e11dc4b34173829e05cc0d68dd3039237da0d6c17f00e644bc01e80f503270fbc04c4173829e05640ad80af02e6073c0e28dd902fe01cc8979167005505ce277815909ca1374275815b1b1235746db81c91b5e05fc039912f0056121c6dd916308ee45648be40f5884e4352057c047006d02162b585e8808b05640ad918c807313bc272806f088900de109908a801b0864735800d078600dc72180391b9601042b4808519f60fb473a8e5b0b0e01140e78e2b028e368410f87f3222604b40a68d78808b003410c8e6b010a33ec72d83ed1cea161c01b8e430072372c2b483c3008a1f9c8898f971056087c8a88da10da6051c7154045801a0864735808519f6396c1f68e75006e390c01c8dcb0ad201041e18159073a04b42388d79008a04740a682731c561b4c3ec40859cb600dc72180391b9615a4020800d078602146d08499015e20ec7158e0b080e036c3f991130176052c6bc40af801a01f401b83f51cb6390c01c8dcb0ad201041e1832509ba1d2c3a491131f2e46fc1ce82dd1d1211c4746856d0c4e1b540b94085801a01f401b83f5010a00e46e581c3039a37ac81c8e2a810b396c03080371c8600e46e58569008200341e1813d1af204b434491848073396c01c804719f601840288d79001e01340c98d29005a00dc721800d07861374275847707ea121c04280af0116038c6a886bb1bd6) (ReplayFast.packedGroup 6 0x1346d8804f1bf600b40068001006201840408df700ba374c04e859700a608b405d409d9ba6383c04e88451a8501763f8805c810302043a88794817f1394196912881771654892409d866e0cb412c892280a7005400b856b064a13742e0860b00a6179405f85e6810315a44c4400181020f940408001001a0f0c2af83dd1c7d02067038001010237fa02dc15b00b50206030800d02b6016c018800d02b6020406180f5018210142158e0303e208746fd8f871b621fbc3a182da8103161c018804d1b6202040278dfb11f2161c6e04081818e07c480b82da80b700b401a80331bf636c4215821d01910006018803d0a4a0164000807700ea016c70380811a2237846c5802f0b0e0de4046408b9f2e087a040c05b1c0e02042c4852500623fcc6ff4081805e3452000c0011bfd014e39a84e5065a1c5a000c03d00b214940188e0707aa161c0db858707aa00c4684918700a6000468d405b87a60f9472b4053811a40fc55c4031801a00c4029806919c9014e02991991bfe381c40881d10b0e36c483e80630ff6149468a8753005e022a029c06909de0c9427284dd0ad6014c031803d19ca02742cc80bb010201dc08685c101aa45e436a870500b61792086ce0f00d2014c67280bb010237fc08683c3208904362c6806900a6018c6728d15005e00f402c85251ed502ee04e856b0ee1027604e806900a6018c672803d00f202048c8803d09de139403a844c813b014c034806319ca02742cd80810ad600f4007830b034902760298063007a003c2b581a503de15ac0298063007a003c0d2801f00d233940be8337065a0ccc27582e52392020403b81b904b617042a9864f0c6502066e981c71bed018e026808080a701a4672806900a636c40e68df7013a017419b832d037a3ddc3f8405d865a139404e91291c1e40e46c781750b3605fc2b5833309d6385c02e858b0e1a37fc2558e130c660e1424e86230ace1ad4031409d8b3605fc06a844b1689018e42689c90b76154a02ec59b0ad6262a029cdd31b62070c6724031801a00c4029805d00d20dfc207405d80a615ac01b821300a2068402e809d03de15ac19284dd0a821c142f3405d8ad6084c0d0803701e6013402e85410bce17a432c8f9508c216da02ec56b0426068401b80f3009a45e42d886590bd611847ca405b88c21112029c05b028202ec2b5859b0b62014c33987710daa017401b8213001e222a02dc0bb0282397c034821900c613bc0b984dd09ca13ac6a983c300a60434437805a8283166c8268247003e01e45d281b880b7016c6968e9301c611fa086c56b0b3616c410c83c302e613bc27284dd09d600dc109805101e6003c0d091ab22620c0c6a98e5f1d2635f47238e2f00b611dc08340bb82e613bc27285f10899018e10b809b018e013c21383f080bb373474981cd0ee238ba029c56b00d20ccc275805d02fe05cc10c859b19aa0f0c02987712072262c6828cdb0c66018c05d82af226206e4678801f232208b42c887e90aa633fc3fa85bb0e1a20dc2fd40bb80d215ac02987711a0a01742cd898b1a02188c81c8cdb04320f0c8cf919119e233fc386868a80a70174034805319b601e48cf405380ba166c034817309de139405080530372091c226405380d2043466f811f19d215ac02e859b0b620564192832d09ba0ccc17286d50d2e3404152870504fe02ec08e805319da11d40a940bb80ba086427784e509ba13ac24283e7228e110a050c11f02a1017603480bb00ba0dfc0a8405d80d202ec66d8ce10ad60cdc272832d066613ac086840f0ee212941758d050b260b0424d805d076a464467f824918c617e45f880df04b901764bc897b00d215ac3b88d0502b6003c016805319da017405085b118c2427c14e8113227502ee03480bb0282103c086c051006d028635986db0142340205dc0690ad60c94272832d09ba0ccc2758cd7017603cc2078cdf0ee204341558d01091211e414187170e0a054e61a871f1865043627784e50db616dc06a917a81e7015401b40bb80d2335c2b584dd09d6121c676847700ba02ec079840f006e003c69e8ce919c20564196833305c6341409d82b90b26124408640f380d215ac272832d09d61dc436d8d0501aa33fc1248cf10942125c3868cac817701740348cd708ee00fc1c18ce102ee15ac680856523121f9c3f58849013a1dc46828593213e188c8bb864521e20a0c37b85bb080e337a04ec069064a0ccc20782a7042614b202ec069078e33c2018c00d00d205641228031030a15dc01b821300a245bc007802d00aa0684139805d013a45cc67b8cd71a02156c1ed812d08ee1b1c3f5876d1f8221246e3917719b6188c68282d3226604ea04ec09d017605146ce40bb839605146c5409d813a35d473e8e3f0aca02ea04ec1cb07ca357c6f780f31bb9017600680310aee084c0d08273048a45bc01b805500a2122c016800f009a061403484e5065a13ac16781730fe2413412484a500ba054c04e8d4d1a6a355c6a383e501e703cc8df41539b3a365c6ac8dab032a369a04ec09d09363a047278d850ab602ee05d80f3a22e371a04ec153013a05e40bd892b1172237c4e2834702ce1bac828409d813a36140798d32813b016c24582f71aea36046b58d0b07ca161435e91bf08ea02841c1809d0fde2c9c090874085ef03cc6928d2f1a3e06561f286bd237e))) (q (q (ReplayFast.packedGroup 6 0x259c6658a8d197a12943c487b9062606a4171869702610c4e11d82330c1e0764018833c82632e5413389d506a60b8c17086a5026a04f40a18131054620dc1e6819b0b610ace59d835318ce0d74159838106d60da46658c15124a2152159cb3b18ce0d745ca835304be3054492885519960dac59d8c6706ba305442a8ccb01a605c418d8263062608cc15e87bb0eee1e8c3c5816911ee0acc6638adf0b4e2a443f681d490ab034c2fd85f910aa1e220b8c0d306ba05c466388f70f121ee411d85f1104123de06984a502de32f428688f699cb147c672417186ba0bcc0b88cbd0a3a339638b91290ce617c47298eb699c3139419e4cdf80ea029a66dcf9f21ba1c5266bc0732261333e87e84a2991f437489a8079094d24964928c6698ef047c0b64c638bf2410a630cc130bf62ce2626c16721a62f0a625caf5059e2ca2619d1c10bf5108e21181508ea7197c3a94c1f8f062fc62fd8b3a9797197c08c82a8976f0b3c6584ba58be21c3a213c353084e0a8a5a2c07d02a12c5e2e48702957310743734ab78d2e45543824aa98f5603b430d8fe49523040c08c816109fe32c2529c6030aa528e622a8c94946b0a8c19e818503b207ea50ec1ed0dd9283e0b7850d088505ee22a84fb02f528362f8823a93e719cc12442bd8f06034c15e84cf02dd27161678adc934f304c59c84a5197526964028b4c9107220c39a498b8ce60b124c4cbb3059e316a4bccc030356316a2f9c1e10be608e24b3c6f10dde332a495d11d199524965ca81ab1829248e56e8167193924865a680d315d923e626b84e7086d23de34a871691eb44745cb48df882242c245cc329054522ce37a81e90679222e1a9819b0cba0a9215ec1570f061ed415e812e8bf714642fd488197ba10e4570487f820643da437c06f0131219634b875690af209c57a48558f7208ea426c7fd1541212e54380d3154121163b290f690770524154483786a60cf41518199214520960cd865d0551208628f91288ef31de43c4481795ea10e45434811973e10e455047d98fb22eca402caed094a2e2a3feca87094a2b523fdc36102dd1fd606f917e8fe308cc18d82c8898b13140a947ef9f0a436482947ed830a0a8a252c0d306c212923f4c7b10ef91f6621c8ab28f2b2acc0b38c568f1f050c1fa4773a12a1be484c477180f206ea3acc667054d160e28285828ea70aa4367848a898b1974262475186620c8c152474d84d618ca3a5c2a5054e01440d14743925a24bc2a9448184d6193c24044fd89fa2b32376c4010b8d1b5e134802a857b08cc15e81688d6b217437d455d8d4a1572353c33d03b20802345c2590c4a096a344c04d0eb118a603b87f08c4b01dc898460584d60cf22fdc0d302dd178e5668167191d16be60980d31671164e19e910103d2154a2c6cb7902ce2a4a2c5c0732269160e1d0842e8aff0e84245428d851a0cf22afc6050aa515763508552898b1b9c37085ad02a5129628b816e890711846a4447f88c2024a1e0c04d0781117e1d086828897049c28b816c8877046424544398a06434a1d1c3a30afd10ae2a98425036a0b8a213c33104511096348869b0aa5108e03e80f0880f18d432f86fb09fa32ca1fdc51b08910f861b084c4878b0f1485040f5879203d21e7c3db20fd0f2e1e48804876b0dbc35343a788da434206cc1c901b10e762b78fda825b00fc09641e38dda18920bcc17903c50de61a382da83df0d540f741bd869606f20dbc51f036d0cce0208fe0852b0f748df410d8aee043205dc29501750bde1b587191ede1c5a16dc50122d90b4e1aa81190cca0a9a167c4ff21a5059e28081668557197c244429d82de125407742458cbe3ec20f7c6590e0506f62818162836f180c3498712835f115407641a78ae208a20cac501016a05ee076875d0ebe1e0c3ff886502dd05d62f1870682e717f42a94167816a058a0a9c693235905061588232821b013410e81a681eb00d42ad8587011e21443a5874922263e5c1ce84b101b502ee07b8e8e813714141fe873a81033a8c7c481cb1ef101767b38f7903863a8a01cc363047100b6230866a801b0004006804b013500060008ce5021a003401683c3007200f486a80bb0856020201cc095005b003427284eb007200f42928071094600b47038dff1b1e06bc8c780fd07c2380a016c039007a0034016805c8073043401c8098811b15a40464039821a003407a8038821b003c021803c8177056c10e80c0813b01b405d408d80820272040cdb11bf601040a0405d89de1394037844c80b705640ad88f511ee00aa029c01f210500b62b5881a800300b40008031001a37fc029805d1c06020402d8153007a04340464153801a020402d802d1bfe014c2af8dfb028300c4006815b0186030420281f1043a36c42b4809c821b16642b58325065a16bc36c838080b700bc02d8d14813b3e648888f8c811b385c04680e71a8601dc03a8dd3102e363a046d1b91c2d020602e8e03001a00b46ff805300c200042b5807d00620c9426e83f10716020401e85251a2a00740178fd9011a46e4707874d1c2e17042cb87fd0e6a14a42f2840508bd0206006802d0856435202ec00d005a37fc02980010ad600c402e8dfb01ea00d46ff80610a4a02348dc842523b6385a02ec3e71795014e1e183cb079e370a016c00f007a013c6fd83dd1bfe003c01e804b1ac6) (ReplayFast.packedGroup 6 0x2bec1a982af0356162c82982f316721964812838116420ca416f80b5150d162e0dc8f9f0b16166c774909703a642aa16fc35320a63cdc1798b390cb207bc10e82a480f301e4058835302ea0e041ac836717e631a462b8ab301a617ec0afc0b5018b11543bc407981620d4c1ae8079169a24845cb85fb0f0a1e243b287b90bf208e40ba83150b1901e6157815f016206a40dc8f9f21ba436489a858b0b3601e43b480d3018a304c32c86de82bf057c4f98c1705be33224f9c72306ba304c4ebc1ab10a9057e058835d06a6196481287050e060e0426a84d909e617242ec8329054e040c37086e70ce61664305844d019a057c5708ca10f7711540ca415f86ba14648d287850f121e2c3b287b910da1c3c3a6816102be0c547f48bfe8e9b17e4550415f816a057a087c34b02cd02c60878369021e0dac0584613869643da058c10f06ea02c2098c71f15c102c60878367016206a468f813112ce06e486c858b0b361dbc68280d30ed10496235868f0c9e1d32058cd1f021e0d9c1ac813104e633dc4b386130ede1f4468285f10d6606ac069823b1ef21edc3dd84410eca1e2c82b9059094a17ec0b48385197e275c092812115c202c40de80e91d9d184e098810f06ce33dc68f89670c261dbc68281ab01a63de2309c131021e0d9c4b38cf71a3e0d64066876f1a0a06ac82f871f15c2184c30a860f20b641640ca905d194211846439179010e16644f98d2f1a53050c2534d1f86ee043a689c51d221933fe131824299c31684372410f8616043a66ac4eb09ca128a4dcd11d0fa10f261e48f04821f043c12f89b89633099c170410f8616043a4f9c1ab1d9d276e43086fa821f043c4dcc353070126966738df903a63822062cb4d17e60bcc84d8679018a302a422c3fd089920de276844c8ed33a8c3f781d31f111d467678f7901c63cda31bcdf91baa071c6734433814e449c11342df83560bcc829424f8a36110a087c37f02620d4c087817f0c6e099c3b4824f05ca16840dd801f00ee01cc219869705be20dc39842df8d2e1d4444582de8ea31a5c378826706a622cc19e855d040a1d442bc888b102a021c1fa884491171ca42d748458e52320a40acea11d4a073c753443384ce0d4c21988150b6220de0cd856d05492056219826706a6205436a88b3006234143b786f901a6355a219c26706a610cc45987d1102b099c41b44339a0a1dbc06982df88663352127c6370262043c03c82df213a413412782c88ed3099c0d48353169a248457683610e3e2e5c3788a8d134a1e243dc823b046617c40ec8ce10e3118de087813103723e7c86e859b0e2a0b2637287d0821f043c16481310c6e099c1708353028604f4151819b040a1f443788731079a0cf231bc26705c6222c3f682e106a6050c09e82a705461b540be83cd1166347a164c10f02621c7c5cb87ed1a49043e164810f026233fc3e886371a111cc62d88f9d0b321c5231bc1ab0be61ca4069835b1396273456e834b0bee049c65d851d22521c5c2f8859d0d3e08ec3db876521ee06f44918103015617f42a9819b0bc2109a2fbc51f090117ce3948b38898b01bc04c801101c112061ae81690f121e1c3dc87cb04761fc42f889f28593043c6928130821f04c4696810f0902448c31b9123090217dc2f9912309020d6c16484c501a6049c4dc8ad513760d2c28f8173225220942f88730898b448c24088e511ce2cc428f81730e2e14e441284c502322c642578b288e6308ec08188450f6d19062f8903c85930d6c16480d302d21e243c387b90f9608ec3f885f10ce61c52164c35b09022a1c47288e70a3e05cc38b8673059118de4a8895517e6302c57d8aa106ba049c28b834b1a5205b22fbd123090206ac2f9c97f12fa2c4c62f8ab3094a0d2c694410f8d6609cc6898cf71a0a0d6c0d58d3b023e1c7c4eb89db15c22cf41a5850301a6048409280b102a2040c08c90f719661ddc3be87810f6a0af43b18861047617cc0ef85f70c1e185437d80ef0c8218dc04187e08163140c1a5849100fa052469e80b1015a1d0439888150ed2043c7ad806f01c2130c0088bb8821f01f4248810f098611e422d80ef0eba1d7c3da885d0476183c37d4d3d837a439c0754d3b86b606ac38f8ae1167a0d2c06981690f0a1e243c3885d0f721f2c11d87f10c1e19cc20386e09a6719cc3704d139a2621fe6828cf706b606ac38f8d2f15c232fc59e807d069612943c2876510fe0542697c71f197e2cf4252851701a61e2414e87b90c2a08ea689c143027a341467b811f06a606ac69982a3042208146978d129a6b350469f833c9a2704ec010815901c20cf46718d4101c6344a699ccf7023e09a409d8d2f80ea1c7c1ad8cbf167a129406987890f0e3dfc3dc87cb092e1fc2696c131121e242c549834b12ce120489189a51a531e143b290f7020620940b9c51f036e05cc8944d258e522e4a68fc4251a2b1c7c4ee4d11921e242c2124d0b8e8e1eea684c7291825341638f8c1699ff1ca46324cfb85220cf2164c34b104a222c081826321ee0b243e3877699ef1c7c6344cf18c4e0bda4b3c71f172d23de13582a4906f222c21247ed84ce1a5c17142b38be244a2098c30b06a62cec159826706ce0e0412f8c1506c204c428c85fb10aa17e43c581a910da0b8c3d1c6730e1d04c659d835305660d9c1c0825f182a034c1b08267172a)) (q (ReplayFast.packedGroup 6 0x36bc0c882a29b7731846644db186de400a6d7c2a30af60a9a6d5c11f168935762f88718989b034c6648c4d1fde17ea68fc72317b1318e0698c630bf52aa62f89042857b01e455483551aba347c55482bd06aa1c142848ac500f22a6c05b87030b921f945668aa115c20d8c6d38a869a3f01e468f8aa906aa0af43f287030e0a17242848da1178636ac6ae8bdc9b5702d403c87e5179a0d8c57a8da781a605ea68fc079173e02cc5548355057a1f943818c030b920b3c3be87b103fe061415283291a3d36861a380b303b61da46c7c7e9040135f605981db03f535e606982b28e87147c89485fd0c061d0a554c34d00f22aa46aec36b1a3f09841c04aa9955235e25dbc439176d313666483630bf208e242bc72917b113f63918cc682831bac0a043b586b60d8c63442bd857a0ed427e8857189a2394473871a989b0dac0ed8665069a034c1598c4d117e230c38d4c4d8f561ddc1a380b30ed2080460fc5c90e0d0ace1b087830f6a05bc11c850d0565215e1da84fd0cca19646b78d1f10ae034c0ed83470166307c65984ff059e213c3bb877d0f6a1ec411c86110401307e2fd878517e31d941678723195d215e57088178e462b723b4c347059e178a27ec65912a2255427e871b8ed240f227ecc130e46305a22fc3771e7d0ed633186530cca19641a68079153624bc4968af5173e2f645e680d306c213fc3918bdd06d60ed40b787850f121d943dc851f06d644a417b85f10e0e08e418a8c4c876b14343b49128857b18d403c8d7d15520dac38d81db057a2cec6ae88170fd2215a15ec0790c6a35f40ed8aa901a60d8427e8adf1ad60d1c22f8783057a12946338cbd04ce0ed222fc3470eba1ddc3d580ed059e434c0b38fe5089e116c65884f3193e172422f8c8489fb0d8406981db09fa099c1da8d97109a1ca43c48add0f721fb40d4823289fb0d241b081db0c6a365c55982bd0ba21ca442d8add0df6197c27e471b955201e45ed836b00f224b4497872917b219743278172811f1c6c0474aa980f235bc6c78bf11b3a2b7c6658b3b183e35ac1a380d3155136766c781311b2f076c0598d9388721df43d888269b1f2f6c6c5c71f17b905060a085fa9b131fa40fd41418f0a1e2439c87b90281361609e82a29b03073c82d4d7d982a2a845cf88110a060d2c2e889db8f02276a6bccd05182935d66b78b95168e2a4c5cb8aed186730cc21c4d6f86c20d8c59e4d6b97b602cc56f4d6395c202cc5ee4d5f9da23af40e78ed89abb2bd40598a869ab31b94333477f82aa1dfa6abc7850f121d943b180eb1aa62e540de8a929aa706ac7bd81cd1ec92fc63ae87831aa62fc46654d538ebe1d943ae8783102e17ec4404d5189d2136c2434d4d982a2a845cf88111a9302cc6a3c77d1a8b1ec40ff4d4398ce1f646348b130eee35061b18d3f8f0617ea69dc77d0166076c3d881fa9a5f02cc78b47698bfa1da2696d127001e43fa506ca0d20363d5c7734a0d941a072c0e89004836704d40d94d0b81c63b7a62bc0d30fdd294e1b4838090eb21d41c04a0d9d7e07147674079861601e24f9c3b70596013c110407986a601e43d1c36904be0e02266ccc905e631a2189c65903de172430f84190b4613343d186de85bf1c8c5c941958b3e182a058cd3b18d101e6058835300f20dac3f281750d520654487890b169a24845768b8315262de41b080b5141a05ea0cac0b100f21aa41b582df032a239447384811625065603c836b01620d4c0ba83810d520b7c697873113e61f94377836101a606541338a53035205fc189899709010c4e22a8313016a230c240431381da342c1894a5384ce0d4c1718b190d4204f40a182a3054e0f34102825482bf2b7464e815f134d065605886a906a605d41b5897f12fa315c5598455032a28362e4870321b6194c26a91290e6e294a4f9c95112aa2fcc240c51f22521c5c2fe855c85bf02c403c86a906a60dac1c0848111ca239c57d864105be1cc47de8b3889030abc66d80b10d520d4c0ba84810e6227cc0d58a0d05e6169c8354a0d81a60d7456e8c9d0bee115405a812701da32ec3ae851d0f6a283489449f386a605d44a889551542304c5ff82f30b4e02d47a582170a3e1c0c39b91290ed3180c89f46a986a6198c2ef8702890302c41a98659224627cc382818309aa0b7c4aa89bb01a606ac093848080f301e43b480b11a5e347c058835302ea1da403c83771a5a0d840698d2f1a7e276463489dd19422b841338455016a065407685c90eba1c0c86d878309ba05a425288b3023e32fc89f86a905c934fe069836101620d4c0ba85fb0f0a1e243b287b90e46248c2fc8315007134ee3918c649a5f27cc0c1826712fe0b7a696c0b112a2255460b82df0e46304a3b4c76911ce239403c80b105be347e59e872316711da61ae80b106a605d43b48b4d12422e5c5bc85fb08aa1e243b180ed016a2a4a3b4c2af00f2347c0bf81b921b244d42a2859b0032003c058835302ea1da416f8ae10186305c6508cc9016a034c2d38f189a3f01e468f8c1701620d4c0ba8ca108aa06ac06989dd13b20d7416f8ae119920654179860f20de41a42208f7a9a3f1da403c49f386a619640f7821305491da61ae89d7016225444aa89f305bf0d4c32c81ef0bbe176410982a504d61b9c2a985990dc101e6058835300f22bec59e85f905be3e8458942df95da) (q (ReplayFast.packedGroup 6 0x3d4479481d10d862e4a07ec3130ed21df43d880fd03fd037e03c80c71b9e347c15e836907f60d541c086ef0e06436c26a84d909ba037c7a680b106be068c19e82410c1e3d3a0d1c0791b9e031c68c86eb04c60a4c79481f703ea04bc3bb87231245037e03c8dcf07f61f9418982cd01bd03f60e682de81bf0fec1aa86ef22021c0c1fd86630ca60af406f844d019a03b4227844281bf37ac39189cc801b0fec3f28079057a0d540068bdd13b227746598ae11ac6112416785090e0e175c3be8705227e1d8c30380f101d6113c057c0cd088d00360bd8079001a02963918dd2801b0fec1aa80af0a121c1432987070bba0af41b4817b00f21bbc158800d1d3e346c0a481a322023c7c13480a50e96148406f80dd2215029623080fd0b6e3d147a586cd079d003615883fb06aa02bc28487050ca61c1c2e485dd057a0da41c086ef00f20dcc006818300f20af432780a5049a010c77b86151de10ac603c83fb02f602bc1aa87070a121c1468f86530b92177415e836907021f94377831302aa0d1c2b380cd0d720ac40c182cd01e2113c3a5c3fd0862111c1c58dea859b2fc43af42b18dd6068c66880b1067a090c1af81d91d360ac416641a38292068a35cc07907f61f940bd83130ace033405783550e0e142438286530b92177415e836907021bbc1b9800d0306193e0528447002e37aa2b3c0eb0eba1d7c3c1876518960a461b291a4814b452c0608447004a37aa006c191014a003419e40af857a0da41fd8355070205ec03c80c71b9e347c1488e9f0292068c2b380af0e05159e135826301620d7c03c8dcf018e346437583fb0cc60a4c79485671e9a17a4324c5410d5a3d4c38685c11e9d159e0fb81f50e721d7c30d80f0852301e40bd8dcf1a3e0fec1aa87e506261da43be876301e203ac22780cd05222164382431386262a4a148c3fb0cc601e46e782bd01e203ac22780cd088e18042f4829121b50c4e55982f315b90a4626a84d909e6193c3b180f101d6113c066885882f701e415e836907f60d5432c81ef0e0a1d2c3f2838109aa13642848267015e0c4c0bd8b3d17ba31a46598ca106ba1d9c6e0417b80f20fec1aa86590e0a14246e780c70e9613cc0f785c90fca1acc37b827302f61ae47a88291030a00cc2b382a9022a10a47a283dd231211d43f588490c910a4603c8f2903fe1b3c14887b31e8a3c7c876847b21a62b3235cc3fb00f20d5432c87050a12373c0bd807907f60d5432c87050a12373c3a5826904ce060c27984d909aa07bc2e482bd0c9e1ec40ff8185039a0aa448781150fea1ae20bdc3fb06aa1964382850909b213540f785c90fca01e457a8bcd17860d940bd8767819a1ae655c844c862701e41fd83550cb21c142848dcf018e1f9422483131d3d02be0a480af055111265ee8cb319422b8416790e7080d0c4e03c83fb06aa196438285091b9e0c4c27984d909aa07bc224864f90d61df43c490d315662a1c1af8519234a05b406682bb174a1132224c76301e203ac22780cd15721122189c3fb06aa1964382850909e6136426a81ef0b921f9403c8af5179a2f0c1b2845502f603c4066875d0ebe1d9c22688630ffe210c2f8831289fb141421b84e70919068e0d18047054513be066844c87f71ae415e892b0d7213f435c82bd172a0fec17f834d00f227544e8836d04ce1d2c3278def09d6137427284ef0062172430088388ea7340c37c8cfc8d730af46f383fb05fe0d341b6826700f21ae442b87d10e7e0d2437880b308721df43d8875309ca1c6438b82470bfe2c6409e81a31b5e005c00a855c8ea70bfc1a6836d04ce090c51a813d16311ae615e8de707f60bfc1a6836d04ce01e43a586b9057a0db413380791b161d4c6f785d10e3e00c45cb475386da1c7c4ec89dd0c9d1d2e3a582a50ae21b9a35cc7ed0987091c8a9440788aa02dc07843fb87f60af418584070986331c88e8e12898726e415e4407857a01e43598407139e274c5ed8c6715be2e5459d875300fe020c043835d0eee44743c18ccb234a1464067816d0242049c35c84c2880f0af488e876f1c3633dc1a4807906ba1c7c6b18881172e1ddc3be87810ba21f1c3d88861104e07fc203831b039a070c4c586e08987203c2614e1b80f2362a1fdc2bd223a0fec70bc7d1198e384e3918cca87f70af488e830b00f20fec5ed8c671ad62b7c59d8ccb0ea60d7428c87770efa1e0c3b191a502da03c4066811f024e113c6678cbc87f70af41b4830b069a0af403c871f17ba27644ee8ae11ac622045cb83491a7a1df43c085d1019a1d8c3d888610062101c10080f103b2113c22a845b0c0a328464386e707fa1b842d685ab1bd60fec3584ccf8a36333a6f3c30b1bcd364e56e8dd31b25383e1d091209c1715cc2f34e0783d642ba124c51d0491380e7d682c283470a8c6d781a29bff146414e4dfb8aee179a6fbc6810e1d193e133865d0c9e10aa6f7c6f51ff537ae30086070aa52a462338505074212123a9c34700f22edc54887529bcf0af4529c34d14a5181637986049bbb377412d4de1a296030400c81eb22ae377612b859f2261374e5ec80b315b937461aa8fc6885b1c1421680c69b9f372c54d80b517853736227824e9b9702cc8a042bd86160af26e4c46d09e131366b78c4d1671370e3c187b502d208cc08f81a905c137062e980b702f536fe05b81ae8323) (ReplayFast.packedGroup 6 0x5c61bb8313224630dc09385f6808b18d40228171168e2e542b38a9282e3011431a81711766319c2b38ab282e30034022875502e218d400683690b86099417785ef17b635ac56f818706820a1c7948db71b721f0c3e280c70f6243b40ff81fb176e057430d861703b2040c0019027067a403474780ff224117be31a911d02620f3e2e1834505de09946c58187079e10e22e1c00d18822ab45d58567816617441694171808a05c42af43f3801a06ac5f4826507e5157e0068b59168e2d345ca8b63152609940ed834908720d6c374877e82e301141308170899b061c69d43fb868a1ba413287db063a36f43e590ed1d6e1c3444043f3868a2e7c4088187079f431c3bd434b801a31045568be9160e2eac6218d6f186505c6022800d07020d641b581710472050482981ab17d22e7c550818701664054338845e8473350c5f94141801a0bbc5568be9160e2eac6218155068e034c0ed8140846715b43344171a1ba06e42cd85430a6e1b9433440458f46011206fd1070511011606f83810c6a003402281d902e22d645a68b9515da2d8c549892105620d1413286e902ae0d8415985030f52216c3dc86fb0c1e08e20b8c1d902e2336c11980bb182908ce0f4818103b200341a58233184225fc5598b13068a034c15987770a3e43dc38b912902161ca4313860318b611246324233840e082410281e903ce06040ec835b03560f3c0668ffd01c208cc28f87b70e2e44a43b286270c06110440c8053067e15b46af83f3010e2aec0878c74879f06ac1ad86e9079e0d141778dd70c8236f21e7c1ab001a2c1c06982b31aa63e043ae861b01dd0d2e374800d17d225545508bf315f60d14132815506ba0c7487690f702161ca428f8c031826198432d817282e300341e786e919ee34146b781ab01122c1c5438b3d068a05542fc8dbc81131ba40ab80d3062608cc1a282650111011606f838106960114114857302e2242c48782b10a3e33c438b41718ae61724006803102e21bc4880833d0c563a3c334802902e505c600683cf19ee05c489a8d0503561dbc069831305de376c7bd833d01c200847474313801a0b2638f8c4282e30f3c006801b1d1e0cf427484e31a0a0b2403a84a310fd011631a80ab008a2e54549892105a6157c0de404586960c4c66d8217015600341fd84cd0176449c02240bb801a31046338925167609940b840458626336c378800d008a103c19e80bb1d1e03ec0a8455f8efa1d8c118c61b01d901161898cdb0de202ac31a800d00fa05240218099008a440419e862b1d1e03fc01080290186383c2f7823115662c4c0698d3c846306ac89182311aae34f4426423190960b4c23081730c36185c2d69084808b13ac02290d50462383c33744cd8c6a00345f4895112aa2a8460a8bf3068a0bbc13281bd0ef61f0428f873705121c5c894810b0e52189c2ce8c031826112632d855287f71bc400d8e8f233613ac272840f032e1c5c89481430c4e167425186af0daa06b2189c0ab001a0ac41e7831321b2449c03a806f0036103c747833d10fe13a427184a28627003467b8d0503560b2489a876f01a6354c7bd8d3d05de2ab2164ccf7001a006c747831321ba06e42cd82c8869700340be857b103e004400b8013001e03847479135001a0d2c378833d09ca1c5c31381730cd10d2e158834b079f3054665836305990d2e67b8d05062706ac69a80d30edd037e31a800d06560d641b5837705620af42e482cd19ee037c11080ab02620b4e281834b13b606f206fc063103e011c008800f226a03843a880df03560bbc5f442cd982a2494665885516750af61138223009a207a158c9671729095660a823f81a62cea0fbc51902d907d604c81508347008c00a80c283230e3c1c5848482f705ec6648679197d05ee33b86811975037e79f8d0b1f0902be2ff855e814b170c226400d86160af488e800c80f3009400b80c0801b0af41b483fb06aa1bbc03c800d04ce0b4c06f80a517ba2e5c5708d6319660d1c167877d0f6202bc2e480310d4d02be03c8b9707f60d543838ae117ba32cc167877d0f62358c2248ca10ba63d340e681fe814b01e4006817b015e029403c82bd07f60d541b482670dde0e042e482df0062090c58c811f027a0a8c0c28d1f03fe1eac3c18723167203f628c836502d9037e1338191022a04f4060914905ca056c0f582d6815f0fec006817b057a0d5413382d306d21bbc1c0870321b6194c33184d509b2137412a8241047e1132006c17b00f20fec1aa82bd0fca003406f85090e0e1774382865301fa2cf45ee89d913ba31a45cb8cb315c20d7404382cf190e1ddc1fe8deb08c21e0c0578a0e81fb05ec03c80a500f20fec0bd8355001a037c3838d1f0b92177415e836907021f940d180fd05be07d40ff87b321da1c8c4e28cae83eb070c0e88f3923c63d2a07ec3fb0fca0dcc03180b106be0b7c0fa80e701fa205a0fac0030386074483491e3217103f639180fc834701e41fd817b06aa003406f85090e0a1c1c68f86530bae177415e87e506261c8c4e58b930346021c2308c82834702c41af8723139a03f42a980cd0c0e111a07ecb39195e46948e082ce81bf0fec03c80c71b9e037c5ee8b971992328426685a70ba63d2c7a681a30ad6208a06fc0791b9e031c1fd87e51a3e037c2e480fd0346152432441a38bd2021433185771e96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14640068c4117b6061c066825704b606a42f881b903fe1eac3c1886302da14cc38741b9801a31045ed81870c36174c30b8c9f059a021c0dc8c84859b03c40eb87a50ec10a0e01c82cd04be0a0a1d5c6f10d2e454c38b824109ca0cf413780af0dc215b437242cd807201141b38381069e0a0e141871f223a2b82141d11d001a362c1648239830e174416641b988c242a4296800282d3310c17a8cc882bf0b9c8968673197a145438740bb8e5230fa01cc0bb04c201141b3800d02be31044e889d5182a2b7c59d834301a600e46658a8d197a12943c287890eca1d8c0b383fb193e32c42828169010e32141d083fd090211842f0842e80730d84069800d18820d0c2fc85190bf61c8c42a87850f121e2c66387650f7e1d8c3dc886d02ce0fec01c870f193e32c418d86730dc218d40b481c70b8505a628280eb01de02ac227845b0a420e84642415f808a0d9c0af871f15c2219439f415f808a0d9c05d823904c205a454681b904760a0c0de83fb015617cc0698a8d06ce147c38c87170c0617f43508729139627340af8caf0aa60ff428283ab0bc210da141c7770f061ca44d3423b86ce219211bc23b063208da0dcc8651a1105a60228367017608e468287d104c2140c1a283130896043c0de83fb015635bc38f876f13b2277465f8ca11966034c0b485170a0a1e1442e8283012611fc22781b9190d112e3bb87830e3e1dbc2528cbe850717242ed85e10df6109414143138d3a04e42534239801a0c4c3948865187d04d602681a4817701141b3800d047202ec6208c1515be2f6c59d834302aa08fc0ed80d306c21eac3d88dc30f06098c0b784cf0f5102ee05d8d9d06ce0e04190813510ae076c3948d9281772e7c2e880ba82d3034c25285fb02de05a465f850d023e32cc34e9180884707347b842838c6a1b8209ac69722a60b8c172859f026a06ea11fc1871af908e6022822f86ce44620b8c1390a364602098caad05ea2b72022c13115262e540068b59008a0c7c1a7837d168e157c05985d105a60b34141827f1f863cfc0258de082630114006834f06fa08e4022837d069e00340988aad15662a6c1778187202a1d5480f8772826301141a7823f008a0df418f8323045e0d3c0b8911d069e04c20b8c00d175602cc0b88f3f0ce2378480a800f0086377476f81d10386424c829859b0c490fce32d86e6845f0114006834f06fa08bc11ccc4118ce0bbc1a5422f808a0df4006822f155a2a8455981ab05de212c3f7422f808a0c7c1a7844b06fa108c1178bf317661f6411c8b1303b635e43bb422f8262336c82981ab045e0fca211c00d0845112e006823f05de108e5f48d9717550fee1a184ff021605821a5cc4117b635ac0c38f3f0ce24052163c35d0895022617a8c64808b02245ca804505631c7c47a4045869602245a68b63172a01140a0837705623494576835b001a2d6413291231716201409387870f9634cc163434b81122d345ca8a930a0600345ac834516c601141788b9302820ddc1589123100a1e143b2885d0b1a43dc0de81030502042c05586fb170617242bf84fd0dc21b9c1d586930b6505061c0836b05610226044804506d20e0412f814117b635ac56f8b3b223a332c28c8c6706ba0034620834305de09943918cc70696434c5db815d09e6040c24486e10dce43bc31683cf8b321ac21a5c00d1882061c3bb877d0ef61e0c3b187b10f8205b40ff8285023e186c0818422828302241b4838104be08fc0a0911d02610b360598d47087104c66c581870262362c1e780b308721be46a34141801a05020b8c171047f00346108ab317661f642e881871a9105c600682ef02831c7c88e8c42817700340b88be880cf015403340898112319c0068c4105de05041bb8c67182a0d6c05d82cc8283249460a823f0fdd02260068089028230845d98bf30fb22acc1a284cc82830224022826102810bde3bd87c1050908be37c817082830e041ac836b02820d2c84c8df50df205c40d583fb0fde414c117858a82e32e7c0c38d4c81130114044817106ee2acc281800d18420d145f98b1319ee0bdc2b386430c7a316c63291230dc21b9c62f8693094a1e143b2879521ee040c2bf848b075616ca2b3cbf31626034c0068c21068a3e443948c650a3e448c8948c5f0882129485e87850c361ad217bc36101a62acc281800d18420d1417a8c652246317c25285170f0a1d9442e879521ee040c085828118b61bec2bf861b189e06e6043829c82e30e041b58cf6811301142b381710bde18f413285f706ee02243788cdb03720d6c0d58ce51bb2034c44586f92202147c473906d0cc20bdc2b586e68373304c57d912306ba1b84605867301ef049c28b82c71f5a05b2044cd0503560d6c3e8876f0112076407b90dd0372166c36f40f78df200c43e8800d1bb641b419e8213200e0a0c7dd813d01ee21fc370868f04e117de1c0836b1a0a1dbc0d58c568bdf00345f481ab0bde0ddc2fb45ff802609c22fbc00d17d206ac1ad8b0701a60c4c3788cdb0df23764672906d04c63d8a2f7cbe90fde034c5834567808a05c4006856717d209941a28afb06ba42641bb8d050e52336c60990712246302c09385171ff205b40a187851df21efc2e1c1c3050d159e0d5909920e20ddc86e81b919b6166c36f87d082e3003417782f317d22c1c61f81ab01a605c41c0836b0625) (ReplayFast.packedGroup 6 0x1e0c06385ef8522077409580cd03ae06d4303825c8b1b1bbc022800d01660a0c2e4901f00623ca488080c706e601e40ae812b0006150c30a8deb20550a0e3838703018e1d54794410982121c8c6098bd903b63132084c261001a1c7c0848be917562ab462083510bc617e41b1827b05063082084c71f04c20114375810906a2178c13f82b1062216341778bb315662fcc0518b128b1b0d441c08045001a17bc3838509203e1c1480a8635030e16322f7cdcf018e117a2f1c3510b870d9c310458d95362ecc5e6834b84ca037a084c0450dd6003456f8bdb182a05541a181db0bf20d8c0848dbd06960c1c633458b86a209fa2c2c66f0acf1a3c23584a08abf3b9c1e88ee28463219c3db870f0ce608c22aec1db06821ce22a7c31b04ca2c4c13e8bf28a6b0d5c56044cd93aa1334299c3570679024e220809285f715dc2f240df8686037c1fd42df817a08a20c7c023003a03820a0c5d90bbe1572022c2df223a063c1a7800d008a05d45498b5916f224841a182fa808b01145c9872917290116022818f069e0c440a04045808a2e546928521860e06e2022c37f00890ed65ff836116410eae318846d04e10b7e5cb83b50756063c1ab825f06d20b7c28bc3110701143615e870289fb09bc17144d1992a02d456a44cf955a02d461544cd8a9e00a413844cb8042004c061444b8e4630fa20cc62b05990ed65cb8a93001a2d641a18aed12420a443c287650b1a063c1a7817507571c7c5ca42fb816a0bea1d2c63505150d161a183fb0bc50c8e28a8df685130d5c0ba427f8a0e0e92118c31b04c608c206fc10b01bd09de02180c284eb14dc305422f835208da0c7c18f168d078e0a9815d8a120572084c0b302aa04220eec69b0255063e549827515da063c1b288f4831f09d4117835115da24240068b59121a02cc1a3911d172e0d145bc858d0a02174c22a877d0ef6213c3b187b110021f0406780d1080e08040ff8417083200d418d81dd031e134413b828904fe078a13bc10b064609dc5c1428986a20d1c14486350e0a141c23a8b82868b2bb41a885090e0a0d141678b830cae447416f8b96868b0d4428487050c6a1c1c2e480b3223a2e5c28c800d16b20d1c3bb877d0ef61e0c43187b10f820a440b68201019a0c6c1918289068a2d8c16382bb17161c3c28d85f110890d1688e8b970a321e0c0b6811f052203341a882df0e0e17742eb85090e0a243c485864b025634446f581b522050c8e0858b830cae0b7a150c5c921b509de283870484eb08bc13b8b9f15ea034c1908a9b04ea0a845ee4321801a2eac54d83431b9e2f0c17dc16708aa43a2150c36b06a200345d585090e0e1c142ee82a10f0a1d941fd8bcd0ca21d0a150c36101a612940b78bd30a1a0a843a14275973e0d840068bab068617ec3c2876502ce0fec5e18bcd0a121c8c5ec865706a21c120aec5dd0caa1c02095c5090e0e1c142eb85dd02550426084815c8147034c05981db04ea1d7c051861501d909de117835104ee230c54388bf1542212c0ed827d15c20dac159851f0eba44a438b8dbf0c0617f456285090e6909de0598347045e0d440068277160e2fa406981db04fa310c1b582b304f61eac7f2427d86c2318a13bc2771699078e391851906ca1ddc3c1816d04fa20c40f1877d0e8a1ddc431870f0c3e16141ef85a883c717d438681e30a6909f63eb874102420bea13bc22f04ee0d441b5851f22521c5c2f886030bfa09f4051836111ca239c39a84f30a12213c22a8b2084fb034c47288e70e6a14242838b210ba6368213bc1db016635bc13b875f0f0a09f459e80d3094a36fc05180ed197e32842f8844f07fa093a13ec1db1ade09dc3c280b3068e08bc1a885fb04fa312c28387230e0a195c6dd427d86a21df43d882010b92174c3838b208147076c051827781661d9413a84cb21a50576059834702aa434c0ae84cb04fa09dc7ba81fa82130d0408442db9fca1fa416d42cd8a0e19b215fc5c90ba61c1c56242b1876a2fcc1af8c168507076c059834702aa080415f87b3098e43b4869427b8b92174c3838c2a84eb0d1c0aa87650f5a1ce40ae827b03f5096e31785fe82131ddc3be812f0f620422118c2e3035208d2084c31b04ea07ea082c10502121d02117c1b9172a0c441828b930abe1c7447a41b9807201145ca81b9121e242c1b3822f06fa08c438f8729172e0eac5c9423195da2e545498b4708721ddc5a689211aea076c159422f95262d1c21c877706ce0e0419082b115da2d1c5a6892106c2076c6e141b9801a2d641a28a9306ce08bc12f8b4d0e3e2e5c54688050f0a1d942c690f707f6040c5c18d250d2e454c38b86e50b2e1b8426f865b1c1e16ca0afc571034900e601c804505062cec0dc825f125635ac0af8ade83af08f4763415f801a31045ed818702be08c40ff415f8e46331c1b28519001a31041a187ab0f5e1ecc3c188630f4a43b43a3816d02ba047c0818b4501e2187430a81d70352057a118c723198e0d9428c800d18822f6c0c3860f0c36174c30b8c9f04621c3c339825b010e321423086e10eaa000a12dc3650a3203c4166875d03521e0c63b815e84630d9428c800d18820d0c433886b10da1d943b1878b02ba03c40b681031b5506e601c804506ce0e041908323069e35ac495800d18822f6c0c381b905221e143c487ad0ec608c40ff41b986ca)) (q (ReplayFast.packedGroup 6 0x1d143e080df1f86117c0258bf70779010e07f834f036a05d4391825f00862b7464e8c130686059c1b187770f063182021c0ff04be0d3c0da8175008a09fc18881d700860ac42a780a106860d1412e87770efa1dec3da87450f82020c06fc2ef039a071c0e980e717e5020e0ba827f04ba0afc04140a1808a2a8455989d7150d020e0228343068a037c3bd86350f821c0c142821703861b9c3a78f3880870d3c0ba825f04fe075c188804506ce010c04181cd038e074c0bc827f03ae01f41a1834504ba1ddc3be877b0f061ed43a287c101ce2bec1b28519014205b20ebc26d068a0afc3bb877d0f061d8c0788455076a2ffc2fd8b2081070c4c13f81750dde01140f8800d0206052409e81dd04f6071c04182bf02f32a84543836310a9020e022827f04f6074c0e381cd010e01fc04186eb058a05541a183450eee1df43bd90ed0f061ed43a287c11012039c4a7895317fe300c57d8c0b17f2140423283650a3205b414881230fbe033c39e83f902f20c74131827905ca11f41c8849907ea1b547aa40e78bf20d8c11a82370636039c14581d70c3d09ee1368345057e1ddc3be8e990ec609ec078845517fd010e188825f06260d3c1b3827f02ea1bbc02286eb008609f4141825d158a1d345508acd150e2b543fe82c508aa13ec1b1846502ae146442a87890f1a134c0e587450812187a162cac51542212c06287fc850709fc0ba804505063c7c07480e3057e3f2c7ae874d08823f42141cd6700fa1bbc108919b1f52070c7dd82d502a109f602283670622097c0068103027a077414182bf15422a1c3fe836310aa09f43c281c3062a0c6c3df8284857f0d1405a8777076a2ffc69f8b2085073c8c141875d0eee0d14562884b035d0a0e13d8c0b09323d1a13dc8630f0617e41b185fb166214540fbc49b0e1d077602590d503b9010e189800d03ee010c136825d868a042c12e426d958a2a84543884b08aa0d8c6ff40df868a037c12ec7771806350459441fd86c617ea021ceaf02863e8c0218f1f09a212647e44043842e010c13b8fcf0032186c30b80991f960fb47e641f786261bbc0a4813d19d23ae40ee8e9f09a2126477741dda336012c136811c836b01140ee8e1682131d5480f870281ff003408480ff0896385c1a88045036a02c413282ef0e462b746e98bd90686061c1418caf0a0e436c38285c90c6a07fc7eb8286836b01143918add1ba62f641a18187036a248c64e877d0ba635120dac3430e4627344e5835106d2142438385d70bba1c142e481ff0f561ecc3c190ed02c60b3c2638caf0992194418281b516720d94148816d019a047c6f58c7283af18d458b40ff82120114006871f03ae2eac5568c4106d20d441a380b30dde09fc13d8c3100620b3c3bb877d0f8e1d8c3d88745040207fc0ec831906360cf40fb8c2101fe30ac203845503a2070c30f870d039a0b1207fc00d18422ab45d5835104fe30c416787770f061bbc28487051d1e03fc0068b07058e0ff48ee8c3683ef0da4006871f18821bbc1a88045175609ec0188aad068e02cc13f8c31059e1df43d8820103b20cf40ff876312d625b413781f7039a03c40758407089e0334615815d1bd6111a0fbc307001a1c7c6208bab06a209ec5568347016609fc61882cf0efa1ec4100831903b207fc3a287630eee1e0c02280310dde25ac4b681f7023e0b9c0638c2b080e11540e881c30c3e3ce438682d71ea507de00681f7160d075e08481d703fa0972141c34302160bdc16741fd808a0d4413f81fd15362ecc5e6834304ca0bbc08583fb01be1df43bd86350ec61d143e087030e0a0a142e484d509b214246e78bc30642115406680f103a211342f8861e83fb0d441b486ef008a00340c383410506230c45f82bf156600c413282ef082e372c284812b0e0a18d414387bd0f861e0c3d881fd03b20cf47478a87058e2b5434c83a6882f0bbc1328351057e0d040c383690be607fc80f87af0f820a1c1888635085a3ca2141c341008a061c1a8827f06d2003405985f30b9207fc3d787b30f8243b40b1898909e6099417787050c6a0a1a12ec04503bb0c4401c41d7821214843778045001a0d442f1827f03ae2a6c497892d179a2bd41a1810b07f60d9428c87770efa1dec3c187630e8a1f040b6811f05ce373c0638bc308aa03c40ee81cd038e074c12e85c9203e00c42fa425d86a21bbc86d870309ba18d43aa828b19fe3c920eec3fb0efa20042f18351060e1bbc68d81dd0b92407c20b8f2908ea070c06f8cff1e7107763818f4d0caa192c3078deb1e9d075e1a885e3060e0db40228187050617bc46188bf150e0d9428c85f71b96077409581d7036a1b942cb85ab04ba2aec066808708b60a722fbc51906ca01141a882bf006222fc46185e30dde0db400685f303fe407c3d587b30f5a1e0c3a3883d02da047c17380c7158a101c22a81c703a617d630f8f250e1a08f416b8f3485cf0d4418381dd025606d417345ef808a061c1a8827f0bc60c1c377836d001a02cc2f985c9006207fc88087ab0f661e0c87682cf18960d144d685ee8be70d44377870721b61c0c06384dd0eaa195432591011e62183c2e98f33132e37aa141c3510bc60c1c1b6800d0b1a230c45f8a870506372c38381dd0256407c817870d2056165c372428386a20afc45f88c30bc60c1c1b6800d050607fc80f87ab1e52) (ReplayFast.packedGroup 6 0x17e4182871f14f603ec516851906ca0d0c0aa8a11112222541898a7104fe29a408583fb0eee1dec3b280f70f06218c3e0823103be0784148816d0e1e0a1406b81230cfe19ec0c581890fc1045e7ce8597228504363948a7a81ff00e453e803901f71c8c53c40f786c61bac3bb8765046204ba075ca7d014f1c7c53d407784ca1572034c6d10d9a3e3a02ec2d901f5011640f81a50aee1c0a021c14f141900e6021805d008a01a401c834f06d60e041888175029e0c1400686f1223a147c66d8717141a01dc04085af0b4e3b9c07186c51e8242b4086820b057901de14480211a5a039c292833d014e0834007881f0e050176021836b01d6017407b80430a3e1c640348039069e0dac1c08305008a447466d814f01d601dc04085af0b4e416c394892480ef011422083f700ee021c2af407799061ca4642405d80d2010c1b58039069e0e040a7830501d60114021836b223a147c66d8719141a03fc220807700b903de2b8873081d701a4021836b00720d3c28b40899166096c0d2406986fe01a2010c0210036038203bc88b04a901a607b8039008601a41078213001a0dac0dc90db0e061354283857b221e1c5a034c04306d61d5c021836b007201140dc825f01ee003403b80eb00d21674410406980860dac66d8175069e1bc408b87190be206d40348507011205e42fe85af03ba169c83590c30c7e25e2044c2ef011101a61a790db0bb201a208bc4d50a3a44ac38240eb808600e412f804506d601dc66d80f7069e06e40ba86f7001a1bc40c7851f0e3217c42ce85fd00d213740a081b501d61c0c2ef8209067a133408b40eb8a0e0a241a287771a5a0334022800d0c6a1bf411481d9014e006c007811d01d62c0417782b317e503ae0228cdb001a06a409880ea836b308461f8fbd17d105065508ab31f7a2b72098c34502161ddc1598c0281d72a1c5838b1306962ca203bc04301ee00e41a781b9001a1a840dd80770a72170486d82cd0e0501de021803904be0dac022834f037203dc14481750d4a01dc0dd87110de201a426e910101d61c0c2e4814111ce230c4aa899706c2034c3dd40eb80860dac0228039069e06e437886a501ee097c144817500ee06d40dd871100d2141c279800d03ba04c437e81d7008a00340ea807d02860b841988229015603ac3ae875f0eca058c1a28315160e0acc5f44069a1b601a42e480312201077602186f102f216bc2d3902720d6389c0e1910111063bcc40c8507029242cc0d484771806034c59441bba07a010a0dac6a50d420a241a7836b031e34b428f87190bfa06d411485df0282014c01280e0836b0cc466f82e080d3220c86d8069081d01de022800d03760064007807300ee030c0da81d503af16bc17a8b0701a62fa20eac81503a6108a0dac1b50b5e169c7a580e31de506d67b48f8f03a220520d4cfbb1f9a07147d441799ef63da40e28f8e82d311041f740f786fe00e41a7804306d6003437881b902d205ec07b8213040a069486d8703002613743258271067903de021836b0eae00e41a7804306d601140dc817b04be05a466d800d0de219cc3468179081e440407b81b502e503de0219123001a03dc0b9417980861a3401c834f008a06e40bd800d02d2097c14481a902f206d64b682ef12fd06a6021868d0ce600e41a7836b008a06e40bd82892246003407b817882f7177c32a870282f30d3c1b586f102f205cc0c0910100d208a207bc8e712da25544bf89bb06c203da0bcc1a304ee00940b941698476010a07fc5b723da1cc201cc04306d600e41a8800d008a04240b480ff0702053c1888175141a447466d417586d60d44398856d0ad61c0a07bc26501ed05a6021836b00720d4407f814b860a0e0207fc0ff008503ee07d80e681ff447413040e78c5e09c205dc35d01ed00e6022800d00720c4407380bb1881039e022804306d6039c56f8bdb16760d0c88e8c15047e076c06982b30f55039e02280390622215c188804504721cfa06fc35f0d020c8c4348eb6818b05540ab8a868147141c24240a18cbe3d62021c043167a2e5c0068c4315c20d0c0da835101420a24650845502ce02d43be87630f4e03b406680d3182e079412f836908360e0412b860705da0c4418281a92262332400c800f0b4e030c58d81d48143010c0068b97036a0d440848ae1167a028c0628169014103160218ae1001a06d41a8810901460da46218b9717ba061c6b1827f0be632cc2e48d47059d02860068c43172e2f740c383510212358c57080a11992169c06280c722d63c9a062c18706a20d0c28487070e0a172431a81ff0f561ebc3d987830f4a1f0487681d5050e058c0d48263062e09942638c6902da0c1408f914881430da40068c43172e2f740c3835115c20c442c680a0814700346218b9717ba061c59e8c1704c235bc6d980a28143310c5cb8bdd030e042413f90151966052c0858fa68087003402180ff05921c8c6208c3f051200345838c2b069e133c0508be901630da412f851681430d942fd80d30189020e1af83228097034c14e404381fe0d3c39181b502ea010c0258add193a0d0c0b38455016a1ddc3be878310c61d8c07680cd167216bc1b2851902da0da420d811f070217c4182870f016219cc253817a80970d3c0ba8045001a09fc2f1831107020d641b480a103ae0d0c1a282bf04ba1ddc3be877b0f6a))) (q (q (ReplayFast.packedGroup 6 0x10b4716444388223e62216c6f50dde084c6fd4423884633bc1e98e3a88470f1c1ee8cf2882f0f4471044098d7a1b4c71b440787a20f6c71d43f98286367a1dece2100da376a1dacde500da39521d3c6f50de605f41c5857d0aa50e7e2c385891bc50e462ad85591c99074603981d086cb200c3c0837886c7125c2c8868686bf0dac38b42d78ad20b5a1a5c6ff093214c42608647214a203a1a2c2110d9d0cc61088688864716548394321878e3c12164d09908ea4232143d02d08ea408212bceed08ea3be2019c2870daa1b642d685710ad60b240198257057e0c8453a869515061c9c53d4321896629ea18ec1c11dad0b6e77683c71ddd0a1e36a86d90b5a15c42b582c90066095c22d82db0d2a00e416480870daa15c42b5856f00660afc2598527050e122c142810318762b640b0877d0ec603c405580b51932141486642db863a00e436a86d90b5a15c42b582c90066095c22d8087057e0c8416d8ce91de233ac23184b7096632e404d8cc485b71b642d685710ad600cc36a82c904ae00e418e82bf096e0b6c65c4321857e12dc2598cb9198a0a1434e8c4905de31ba18ec7270071095e15f831d05aa095c5dd8c27030e40541778c530d2e32143938c8c863b0afc52c8673190a2af458e8727191a1a5c34a8c5319020d7409382c70f0a1e243c387650f721f2c89c8bbb04be2fec06981ab0fe10c5e76183c71d890c1e1b080d30a260a7216dc56f0daa05242454257869a095c1c042d985b23b2c77a81c11db50b6616c81cd038e404216cd029038641b2019c6d50db215c42b5856f059200cc164856f0ad615c42d686d90daa0b6c16a825f05ce1cb438f86f905b228b453e8697148e43740d59077078e4202173c72d00710b6e2e8872d0072288a16cc03914a90b5e7cd839e859b115c22e8a4e80671acc01982d710761cb40534033806640dc827872d07ba00d41664033839a00cc85a90c507ba1cb416642d78d663c447808ecb0e5a010416683c71e110b3623a8fae859315c42d682cd05910b561a78874859b0b343968b83050a029a166c2cd0e5a2dba166c71f096e12bc5cb869517150b2636a856b0b5a0afc5b98b9509662e3c34a82c58e4e2e7215fc3510e050ac613383011eb108e627c823905431cbc4fd423989f213d44fa858b04710a5e2d583ee82c30d0c0b041a1833e0684007853722610a4618187ec81eb018407a417b86ae05ea06ec0dd1c0d0a363008a1c83230cdc00085c9064a089a08dc22d1f6d03e632f8191023612fc07c848a851714442898af0850f12cc25b8caa850b0c3c5e5410182220402141cee120aa071c846427d8a22144c2878b3684f7138c22242798af20eda138c0d30ff509b628d84a28283137c0a04269980e12b4607425d966a12b4596425b908e128212bc329063e0a9212ac4a90899083e0be820e837328340dc8e0919ce072c6ea423f89c613b4221423989ee13e44fe423589f2213a118cfeb04220cfa107c1810445082e2e48000820311b408041f79dca071c82c41e383c612d425c8b2683c72cac2568b3283c3078425a84b91959078666184ad196d062626a818883bf1b24428410184d20402008c011001e03820eec3530b25075e46f90ba83ab15d41d741d1808e02620ddc04710dd06e614b828c836f06dc0dd81b9038a07446af41bb836e074c0e48d5e83733b040e59006836f06dc0dc81c1039a357a0dcd06b03863bca0dbd027201e071c76441b5836a414c82d81d31d9d06d60da8ee703923b7a0dac1cb038e424a0c7d1010dae0cf20c5ca5714d612ec528418989b2110a0bcc35b1d6d0506273844c826336bc3ac412387f64704163410d8036003c08e40ff8c9a112207dc0b90ba6351c1bc40eb836e147c07585d70e6d03ae09581e3063e1c5a072c0b90ba60b6a053c0a7223a147c38c85fd0c0600e45088a2d14760dac38b86730e3217c44fc80e5148e0bbc132835b03563adc3e487cd0eca1ee411a81db14460d3c5018265112e224c05d83fb14e229a489180d701d5039601c889711262a346d88a7114f203941a780eb01ae12c453440eb821a29e2072c039142229e42d38a3b04c2288c0c3872914f60d4408481752035037e26e82a10061035e28384c90e09029e01c8a7d147628444fc8a0301ae0bbc17a8a4714f2029c2f180ea814f14641b280391422225c4498a3b01be097c5118187014e0d4413f8a6907f61ddc3be87830f6205b408f82e714c2174c05c81fe814f00e405340df8a320d9401c8261145a0c4c1a785f914e21c7c53d827f14d20fec3bb878310c607dc0b640d7807228ec53e80d701ca291c13280df06d21c7c53d835107020c4407d40df8072291c5088a7d145a03fc2fc81ab01be29c41888c8f20a5039606b803906ce0c141c0835101d5035e01c8a7d140627e45088a3b01ae291c13280e504be288c0c3871f14f603ec1a8834304fe29a408582f707f5039601c8a3b148e29f41b289f9068605543758a11145a17e46de81d90e3e29ec07d86ef007229f45238a11145a28ec13285f901be29c40d58261069e27e4188827f14d2323c085906f1f7637641cd80e501ef0ddc19e40d7807227e45088897112628ec53e80d704be288c0c3871f14f60d4408483050e4629e413f8a6902163ea409e82e714c2031c05c8f2881af0d9c01c8a0313f229f41308a2d069e) (ReplayFast.packedGroup 6 0x15ec1dd839f0e6608ac1b180071ad207246b08d65085a0ad46bd860d1afd0d8e039802500a60eec2bd839f0e6608ac70e84a90392377c6fe82b50c1a3922003c073004a011c02983bb0af60e7c40f827304561f8c3f38f970fd61db46e28007233908ae3598e411aee11dc0a18d9f09321bfc29582fc825b125c6aa810680a7009403984db09d212140298e411cfe03e41fc8e290d96159424c82fd029235da07cc4750aca01cc27186ef09d205346bb812d0fd61db47e081470946367c24c918b1b8e18f4655405380e6161c1c880531c9a08ac10f8da9028e014c07c422b80e61fcc889812d1b06053407cce33039237c470a842d056a3a2c3068e9080a7161c27484db090a01cc27186c701f2014c115811f0932087c25187f71f820d8c21186ef0de237f423a8cad102632aa211c0730b0e087c3fb8fc1093210b40a686171c8a462c6bd436380e6161c27484e3023e128c36386f3065e1bc419a82e10d6216741b181c91c6211246fc43639bbe11d437f422b81f208ac0a1834b9b1a07246ca422b80e608ac0a38d8d00da05346ad84730fc508ae0a38d9880a703e41c880730456014c23a8e511b32051c1a5405381f208ac27184e909421b1c26d8485004a014c1b1849708450d8e0a38dac80a7138c27484a10d8e136c24286e300a632a40e484971be508ae27184e909421b1c2c384db090a00940398499043e1fdc403822b08ea108a115ce511bbe188c160836281f31b1c2c384e909b612140128073045603e410f87f7100e10c423a84791ca235b43118363055e0aec66b8e1d0a6e06ea218c49909c613a425084238dba32a207cc4e309d2136c242822b09421b1c01280f9028e36b424b86dd0dde3304654864308ea11e461c82991ad903e627484db090a08ac01286e3084603e2029c4e309d2128471b80531c3903e607c8e188847009437184e309d2128436384db090a10b415a84230c1a3a547248053892e014a115c58700e616844238431043e364415a822b1b4a14ec69b443189d2138c42384a30d8e01cc37887f71f8210c425584a908ea1272254c4a91c8912ae36385870c1a1bfc23a8e49056a37f2218c8470862364430682b51b49127624c8cad0e4e12f2218cd91085a368a20bcf970dea1bcc47d85530b42411c6ef42d19c8235dc79087e71f2e0b442d090471bd10b4637986f10d561ab424882d1064637a2203cb7316d6190c5a943bf85c6071c7c9434b9bbe387403686be86631bd437882470329096620b8cfc837701447f340359c5a074c67e402584b215c401a81bb004a0e7c07cc4e909b612142718673094237f42038e1480a711d4654402589c613a433984a10ae21bd437984db02fa16ac2a98053004a005c0af80f91bfa125c4d5847708ea35941dd8e14837700d412c81bb0ae201cc37a86f309b605f419885ab0aa6014c012801702be03e46fe82730d6601f470c86d50db20d2c4238e150c6e0efa1a5ce151b22159423a834a866315c401a91db1c3100d62b8842d066216c42cc839f006a108e27484db090a138c2508e8b1c8a101c03240358ae206ec2168f9d0b6216643078034852b2bac14a439f8de61bbc1dd8d510ccd00d60398e491d0e3a5401a856105ba1fcc8899189025a3a441dd8d7e866308b421682590ae21bd437984db02fa16ac2a98053004a005c0af80f906621bbc37889a313de26dc2e78e4508ee11d46bd83bb1d150cc6377871f0e4e275212cc1bb08460cc42b8881b00e60ce419786ef0de216dc822825908620e7c03e86f10bf218dc6ea830918a910c65ba85f91695108e2b8881b1c220cc61168462837706ec1988417885a339a1cfcbfd0e3e2fea198c1bb066233f20ddc57109da138c1f6881b03761132198c57109c6136c2748cef0ac20cc4681839f0b62166424284a11a0e101e23a86b7092e32a21cfcd0319de15c437a86f309b61bbc274817d073e341c2cc8553090a1d4c23a89b2873f340c67780730c460e7c66c8f611a650e7e3598d031e4211ec3f588490ea61912198ccef0ae201cc37986ef077633646a886670d661b54683849705f90bae37a86ef0bc908b627684db085a0cc421b407380e60f0c1168feb08450ba627684db0862018c217422d85d208b4028811902bd0ba611683c30b6e01cc155806708450aae26d84e9055508b6116807319f20f4c72c422d80e60f941e88cf280e7011c039815f00ce08b42038e58845b01cc033804702be0f1c2038e40836310d48194073897601bc271801f0dea13b4379817d036201cc72c8571097e154a039c4bb00e2366c0398de300de352c139832f066a0e7c11682ed03920adc1708a0b15d2034c2d2879883630f440d8422d8786136c2748407082e3fac39991a8836312ec037807100e601641748de91b3e0bac11684af0b2a0adc0d8879d055a05248af8d7685d7367c6f48d4f065e138c37a86f1066a13a4263860b0b3a0c2c1758e83095638a424e82b90ed62912263c4e3106d0ba625d806f078613b4271857105d112fe2cb844c8977011c5dc44af829e38a221ac4ed09b603cc1a28434895310b46fe446585722d921dcc49707710e5e2e68396842b1b1c726405f80be08546bb445f8de61bc435586ad09220abc8b0832288b70134108911e88af3924306842d1c89112e21686171c59027637a86f10c1608b404e44498c1a)) (q (ReplayFast.packedGroup 6 0x1ac72080051c7a1bd427684e30de218447248dfd0b2e0366305824d08890276002823e811713b413d406b800a38f41748dfd00c2186472240618dea1bbc2bb82130bd9014e023803f80de064a005c5e51c89001e002800705d21bd4377800b05f63912005c005000e38f400586191c8100de04f8444801700140038e3d00e618447248dfd0b2e0cc404e8dde800f0014174838500e61bd437986ef0de205f4003803f001615840298571006e102c5b48b7d120223f45bf8f990aa61f9c2c085ab0b2e16645bd86110b963a5433a90f0806f014c2b8800b000e040c00282e900e605f401b8d510de61bbc333866f0d661b5436d82731ce6389423b812c806f040c37a86f309b61bbc274848d1ce200dc23d808b0b9e2e1a029c00b000e040c00282e909b61bbc27480610af6123403586191ce211ec029406b9cd239fc205847b16ed01860058561000e00fc00282e9070a01cc37a86f30dde1bc40be80611cd2102c5be890111fa2dfc7cc85cb0aa61f9c308858121e639ec87890010b3a37a4741867d2091018600586190b0e002c2b0800505d20e1403986f50de61bbc378817d00c20f04691860d082200ec7378b7d120223f45bf87e72226172c2a9882b21e216741cc86751ce501860028e048017001417486f50dde002c17d8e6c8017001c081800500e61bd4379817d1aa201842bd825908ee2dac482800a80c3001c0818d51000a01cc03085a307de11dc5b54061800e040c6a8800505d201cc03580d908f62dac1f7806101b71bd437782fa80d710345bb8a8f08f6042c745823f1cfe2d547b6806a804b400411f400789b613a400383bb090a009206cce8b00c634c2045cb7d12022ddc2a9863b0b562dea01bc6ef0df22dca012c025000e001417480371cda0eec73886ef08ea014e5c385cf16ed00ee01d8442806f01442bb803703760c9c1978380804b001c00282e90dea1bbc029840b081a00942b885e500c315c469583c11c190096206840b077601cc012808b16d60e4c1ca814901b234746988d2719a61b2403083c5073103661dd80631c5a39dc74581df19f9022e00283ee804b0eec00280730dde06ec14c8577004a3a2a035ce3312021bd4379832f066a05f42b885530b3616641718df11d2e0ae45b04053800a0ba43778b7d0de22dfc480807316d21bd4379817d07de15c42a985ab0e3a2dea003c00505d201cc6b9805316d235440038b7707e211d43998d8280a7102c2068d7b00c63432003cd69000a01cc19386ef066a05f46a880070af615c46d78d83004b0fbc20340078dea1bcc27184e9000e12846c384970d82241c5b68b8d00170a5c2a94007801612640038d5b0b2a211c6b0400b9aa21bd437984e309d2002c25188471ac200941918d770ff220bc06c40258dea1bcc2cc855308be241436a84751b05002e4838b6d0aa616641f740078de61bc424884991ab6211c6b0806d20fa45943fc82af105e1ac406c85991aed0016039800700a6161c00583bb04b21acc01287cf000a20a47cb821f1ab601ac6c38847208e3582035c58707710096005857b0de61bbc1dd8d510cde0a6c0298587000e01cc37a84e309d205f46b68e1d004a128c6cc806b0932087c78a89070fee377c2a982ad0b4247ac15d8e50804b002c2bd83bb02fa01cc01280071ada050c1fa8cef00c246143a48f97082e0b74728400b80a6161c003802500e61bcc26d86ef0de213a40be84850722002c10a8e4d0b5220a44168f97037e087c6cc808b08f235b409f83f519de101c16e80db04e60a6472884911c3a105c17c853721f1022e72684e909b612140398327066a2dac1fa813f1ada051c1158e1c801713a426d848500a6161c003802500e603d4005808b16d60fd40a680f9103a1b1c41480051f2e087c0a38d5a81f3161c2da8d82811711d423b8d03029a360a005c053000e03d42c38073001611d423b8e331a06360c369813f0f9e36a404588288017014c1c884e909b612142c38007004a01cc19386ef066a2dac4818b8707ea011c005813f054e06945ab857701f238cc42f8d8281f3161c1c2881d0d8e18e44158829000a43c488983971af5002e2c384e309d2128c5c084991b2a1b4c00583ca80a7001c012807309c6136c2748e4100a6121473f847516d60fd407c8281027e128c6cf849917010a067148e7f064e0cd46bb822b854e0a045ab4053804a39040038073077609646a88d7708ee2dac11583f4800f009403986f30dde001c0298e4119f2018414a82d10af60eec6a88d770cde11dc14d81510d0a38a474181c7108e37a2168c02500a6390400383f500e6136c37784e9090a39fc23a8c7b1c1210b437c8e76852b00940298e41000e0fd403984db0dde13a43598259090a39fc86f86cb08ea1adc6128e291d060a6416842598af60e7a029c00700a633bc0e58ddf1bfa0cc422b405380a6009400386f30dde096414a82b58af60eec14d8d510cdd0a56012800707ea01cc26d84e9090a0a5421686ef0de2385423a8c7b0e3e31f214ac587000e185c745829519f909664d28ceb085a072c01a8ddb0c1a0cc471840538b0e009400383f500e613b426d82ed03a6072436989a519de338c12c842d00a615ec1dd83c11aa2336421b8cd308ee1044638405399de0bb41fa84db09d2121468184750dfe31e466e88470dc5001e012807300a6) (ReplayFast.packedGroup 6 0x1e0c0748035138608ec4c282c711d906c61a181671141064e27c84f5116d05de22882cc829b0f5477e4147861a0e02025c361009504fe3978958826322e41c0412d82da47041fd410786d6448a07cc5091ba103d61aa82a6817709941788679017503ce13382ff06ce0b82074c72d01b700e444b40a38cbe10ea04ec36f0521022e39388a480e719bc373407186d23f1202ac0550786007c00b809880ab0f0c2a2853d071601542d9806d87a60f941ee90ca80d70f1c1e88efe80c7195c031404180820b5a032c0651a2a2752032c7270e5a27ba02ac545078601541e383db1e0e14f42d9406387160e3c05140618a121c1202fc9ad0e4e26da02ac3c30a7a15141c58efb07a216cc77f40358a3e00d201fc0b5134500ee1ef83c8806f0f5c1904035871e2c42017c139107d009629b85410bd1002e85481cf2121001e2e082750bc900160028007001600bc2388024805f002c003802f1c4a00141d38073006a39a42cc859b006d00d60058007005e389400283a700e600d4737859f0b3a00de72a83b5020e39ca01ac00700163814003800b000a03cc3068e6c805f001c005800500ce15f426d84e9053606ec2448025859610d4702400b800a019c2be86f30dde002c1dd829b004a1acc3338037005e00d201bc00500160094033829b07ce00d2012c03b004a00dc002806700160eec1d3857d00aa01cc01f841e80a71a64250403f84e61bbc37884710cbe00fc5c98b9b0e422e6201fc1d3039233646798ce3025a1684683403b804a00dc002806700160a6c02a807309c60cbc26d833509d20fa40e880991fd609140388b711d760b841a58c7f18a2049c5874025800a019c03984db0dde1bc4274803b07d23fac122802480770014033800b05360e9c039803b19e639641f38060807700dc002806700160a6c1dd83a700e61bcc19386ef066a00ec7f5813107ce00fc6708de8807f00fc67c403b806e0014033800b07760e9c139807308e2197c01d83e71aee33e40968e830b4237a401fc1c700bd00ee03986ef0de2009201bc00500ce002c14d83a700e600ec67580371c5216642cd83e700c238dc1de8feb08e21a1201dc00500ce002c14d83a70b02015403983e901323fac710807108e21bfc6ca403780160014033829b089637e201ac6d10d9a38a2012cc8319161c84644400b800a002c2be81bb09b613a42448055083d002e002800b00aa15f420f400b800a019c19383351eb1001e00283a7000e113c2ce823e800f002c01280350b46001403384e309d220d401b8007081212845c64007800e002c01a861b000a0e9c039859f007603cc01f403b9bda072471640378c36001402980f30075002e012800b000a15f426d84e90e6600da01dce5d092e0192012c44f000a15f41c586f50de6009401d40539c02125c70c403b889e08fc002857d074e167422782cb086a00d4039803b00a635940dd803e8077001400583a70b3a113c1658435006a019c139807300761ccc01f4053800a15f4005844f059610d401a85a30de61bbc23c8e150e66356201fce011bf237540298e18807738542ac86c71c02375470c806d0c4646bc8538646806b002c30d8005006a0fac73b80f31c1100d6227800500ce3fac0d8803502320c9c19a82a70cbe16dc7044035800a3fac819800b0afa13a4399803e805f0aac2db400b800a002c30d8e5d01e63802005c61b089e00141d3800b03620d140798cfd1a5600bc716803b1d0e464c01a81c71cee166c6f6403b8b2e0fda017c005089e10d401d82ca8017113c37a800507161bcc2be802519ce01ac30d8005074e160403380731c1a018c68b802f0116002c7f9408b8b2e1854708406b8c3603a470680631a2d014e0e4879e807f06ec270403b800a15f402a84db09d246ca01bc1bb0911002e03e833906760cbc0dc89a4800f113c11f4005800a001c005861b1cb9002e003844f05d2036a003c005000e014c0058e590ae233cc1f6881b006e3982005c053000e002c00280730dea1bcc26d86ef09d205f471d8e59070615842b8806b1ec200ec6b8848d1cc63c8423d87e7011600fc2a9408b8b02165c2cc859b1cc239946f185bd0c4605dc878406b800a0cbc19a8e2100d6022c2cc859b0b5639946f182e30d82071c232408b800a01ac710857100161bd437986ef02fa154c04589130b9e1184480408b82fa1bcc37a85710aa6001471d81c71c02378c11686bb0782352c690841101c62212035c073087e0186710832f066a16642cd8e65077e378a029c617001500ee37986ef056900de02385f109da138c437844c8017001472e842d1c01001e72a8005800a0ba4005800700c23812003c005001600ec7348e6d000e183473740078016001401d8e69000e13b427180371bca072c0e48cf5029e389201dc005047e002c002803a807f1be44d9403b8dea165c27684e30de2182c222824d1c09002e00282e90dea13b427186f1013a002c2b8859705d6182c222824d0c363832005c09d00160014174803f1c12036c73b856100e60cc46f4808b08b600ec693403f813a00fc198800505d2036c00384ed09c618646f681cb19fa014c222403f800a0ba406d809d001601cc045809f007e3f8c3f38f97208e18646f6403f813e345c6ea804d000e00140e5803f19cd00ee8ba803a8017001417486f50dde01ac72085710016)))) (q (q (q (ReplayFast.packedGroup 6 0xdac38f872d13b1009e01e802706d2235446988d706ce236403b88d0804f00f41b4836706d6009c4ba8939130e257c48b807782fe05f40d581872009009e01e8369003a008c070815706ce0d64013807703f20a5c06181fd11321c9444940c384ca1bac3c2855d018501de013803d06d2007401180e106ce005406081f900ee247c43e811d116107e600a80230182247443d88af023b034c69740778dd6055c01e835904ca01dc3c281fd113a21dc2c58295110d01de01e836706b201dc2ae858b03f1009e01e836900460054013891b12b624fc43c82990b16251408e88ab018202cc148429986d2255c392895080ef260c49a807712e10a5e4c0872512f90a56132815706821bac0ed855d025e1e143bb81fd07f621c20fcc03d06d20dac49c891d11a6246c49388a907f61ddc3c181fd10ed030e4988725125900f6061803d0de20a540fc89cb0e3a276214ac03d01861bbc37889eb13be1c944e841f98e561c844f240c38622030a064c7211215030e01e8327070100f600a8181003a060c01180c306a20cf4000803d0b921c1c06440c38186060400e818306f60a6a061c29703f2030c0bf817d053206fc2e48295054e0fac1f6833f0ba2174c4ce42a7802a007404c429b867a0a5401e42998536030a14ac015004603020fcc0c3052a0dec14b801500460a6c0fc80c1054d07e60bf817d03f20a62153c17f02fa3cdc74e81c31e4d0a6e2e88910852b06040c182950679030e000910101860d340bf817d10e60dec0df887b0536005400e817d10ee02640c383ed000614a4449429b90e60dec0be817f0a9a14fc2f382d885333afc80a81c72009030e00080c322010a5e49a872d1259030e2a6853f0bce005401180c102fe05f47a1901d20ba0dec84a81c101850a5600a801d0046030401e420b8302060c1a7820f04160cf20d1c0150046030414481a28523042c78e4281827244b213fc18302fa26048258964818723cc05988a680db13642e3406b8cca1dd201bc0b7016a2a7a00cc06d006e01ac77d400f8032003c061427b8a3600b213ac60908350966098871684a31a8c34f80da8497144c13842498166363c89c421b8c0617f406d420d841a086c19e423f85760adc831422b9fee0ae47f640d98b2e1534115853f0f42060400e8183047e0df419e86f109c613b406c42458072224a11fc3e3108108b628f86608457092c1b5860a843f025c04a802a842b1c1426a84dd0e2e44040a941dd86ae14d40bd91150bb2036a098c59d222a17040984017802e07720c7c017031d035e00b80d681d7005c07540ff802e03fa095c017025502be00b80ae82e7005c0b941ff802e1c6a0efc017090106e600b87f482a7005c0a94091802e02420c9c0170855051e00b84248227005c089413f802e44fa09dc017214504c600b873481b7005c2a9402b802e00aa03cc34d0261018e0028dd51b6a070c673405f86d6092202ac18703fd00fe31384fc80530c043ea401780aa017c0ef801704be00a200bc0db03be005c01f872712c500fe06d81df002e036c031803f0e4e23c201fc0db08ba017c1b080d302de1e243b180ed037201e43938289007d01961b38064806b0dac01a408b86d2097c2dc402980be0d3c2e180290a8a0da40f2868a80f31c9c09f88ce80cb0bfc2c7405f81b604ec06d8079089e01942c5808b0326005c014838d00be1c9c49e88cf109e0334226851b028d022e00b808a837f14bc0df81c11b01019606d801700c9077e06d813b827600a481e413b8e5e04ea0c4c36b0e2901e6014838b031201e412841898a9614f42f480290312036c0dcc1b900c906260c490da81d30ce407441d186fe06da0dfd053038a424a0ddc1871e4d06e600b872d0e5e278a09fc017027d04ee39389e881d3001411140e5868e0392031c5110a2623c201ac351070100a606d838b071e04ec01a802907e203a400b80650286018c13689b7028f12b44e440e9871600d41f785450a7a16c2014c0db0052005c074813f8e5e231a074c05501b600a400b813b006a11840a380b50c1204fc227872f11d203a4289836103631de40b741478e5e266a014c13b006a10f423080650dde036c09d872f13d2246406f835104fe26dc2a2854b0c160da429e838f06220e04256824104be272419e85e90052128c0f7805c82771c9c06d405581b61c9c45280db002e1cbc44d403581b601544c78017006901c612f807081d3036c09f872f11d2034c44d403581b60154397898c80530e3c250401f869a051a00bc01701d2018c01a8790802f06e4188836b01d20d441c08063002e1df43c484ad116e06c446e4017837203a40318017095a237200bc01701d2018c014831108ba1d140dd8659023a1d8c0dc8311006a00a400f823b223a04ec0a8807d01de034c4a18949115a048c4a041b986220dac07483510702018c01a853d0052007c00b89ab117a241c471888f08ba06e408e8969034a0fec085877d0e8a06ec28f903d04760d7c826897b0daa0bbc0d441bb86a21b9c15f87050b46172426a8d5d0c3d06e61a8854b0a7a374432c81ef0a122adc2e489950bd225ec05a825f06ba369c4a641b1a2721294494825f129103a60d8803501d212b44e141b181d200d44e188cb09f20e2c1c789b3014625cc0d89121020623b40b087770f060b1c11d8984836303a44cf81b10eee) (ReplayFast.packedGroup 6 0x32f41a7800906d2097c28b820a80130b0465e81dd04ea2b6427c845d137e303c3938cc506d62cd428980d3049601dc1b0829d0f0a02b400487650e5e33045c780871902055461d816107f604148e141558a3e05cc38b80330bc219740aa4275858232f40ee845d19322cd41688c0f050a1c9c61d8cc515b202d408e877d0ec609d407642d18a26117401e8ad8850b097c1858a5284eb033413a42378e4e2b6a0c4c1ab046e0a142f8867303110b368e0913885830b9c0ee42b5856a02dc05a8a98856b2f040598ac28567117451c42af8e4e2e42156c75d0ebe0acc3b2831502cd03263798b84811f0324047410581920412117c22f01e505e6132817885571c9c5eb42a78e4e331213fc727166d086e3968cc484171cbc66041dd94e209fc10d8a7706d6082c53a81dd02f60a6e28f817283bb288453881dd04ff1cbc53941dd843629dc0ee89f7043629dc1058a7501ca03ac52f425186f2042c132818705de0bda10dc72714e1082e3968a7082e71c5c346817283ff0c3c41241dda23a28aa0cfc19f0eaa0a6a0eac3510a2d05560cd83a281af0d5c14483af03aa15e438140c983ba0dac10d81ff0192055410581810a86152406b81970559087e2fe8196843740f40eec2a702aa086c10540d786a2035a064c20b0e5e082c29485390a6e05540ee84f907060e1c0ff835101ae26bc06482bf0b92177c2ee8933059a2662064c1dd041613e431a80c9056a25ba0ffc20b0e5e0554105872d13c1055613f81ff043e27b437481dd041613e40aa8389070e0c444518251127610e4155877684a3077410584f902aa0e241c3829111de09444b0421f83fe082c13f81dd07120e1c39087dd05a21e143c08311043e44e449b829111d6092c4ae42ab85561f7a0ffc27f03ba082c27c83510b160b043be877b0f02200440482d1136a07fc4d085091ba21c144bb8635055d07fe0ee820b08a207fc45142d183ba082c27c815507120e1c375851109a50b062c5827f04160b0439389b4858309fc0ee820b07f60a9c4bb81ef061a374432c850913420de449d817b0bb212b437082b9138d0aae28988ee854f1c9c105427f820e082c39682a704fe238416081dd0a52223488e80eb129600f44c942a784161cb416081dd0a5212b4168858b054e0aac88e80eb128e00f44c842d1936208b6188836b0a3e08b40b982950e2d0b361b284128583082c2878513020e238215dc6990dc10ae634c868f004d0ade1fe8482856b0abc405878107f50abe0ee83830712042c23e40d98a0a0362122c3fd08c2093a0eec1dd0415088e230858283bb088c46287250e5612e425a88cd119222d40ee88ba84470914464858b116a12b445d810704450ab615689bd097226a2156c4b5095a26ba155c88d095a2222153c8e1095a236a13fc107138109462898f1b0495091639688c084471c9c466421f913e1c8445141ad8a0e06b210dc72f13cd083e28f81ac81eb0c0c07a420b807222520ffc383070e02d4280841481b30ff439d846702b6056406c81371d75036606c8023075a121a0fec34d20cd077e0068a7a807b02d401e827081eb099c07a41dd8a0e068a0dcc5110a262cba060c36b06a21424060412b8256321c3968c8c80a301440af412b8e4e1c7c64240a58b82029200ac0150255030600a80c0835b00540fe41a3802a082a0cbc01504fd064e00a821e8303005410d417f802a0942098c015026105f600a81dc81af005406b40eb802a03aa07fc01501fd02be00a80ae82e700540b94153802a07fa0a3c01503bd04fe00a81b8822700540a940e1802a064a06dc015028d036600a81128193005409f402b802a2062013c01501b5008e0158015802a068c0bf401581b2009c1a78015041e1724018802301c10056064801510e5032606c818102fa009c1a782230b92000401180c882ff03640c0817d239e009a070c2a713b21c7c4e840d9848a036407082a681b303840bf817d06fe0ddc1be8023048a139489482ab081e065c06c81ac85571cb448842a78e5a1c9c4f540e1802a21cc1be86ef01c10a6e36780510915014e233851b00a504ae1a8812a85331424384429780de16fa137c69104de0b9214ac03307e5002e005800282e31a740b8420d800a083201dc3d900750a06184828085230d3c3d140e9864e03a2142c35b0fe1064e1b681928463084c11840a1861e02820efc36f03bd09fe28e82510e2d09663978a94847f1c9c5c4422b8e4e2e6a105c51d03fb0d441b580c083f3119c1364183823e09b2060c2590e31016e14286cf0145008e0c081830de20dac19e401d8dde14ca00ac6ef002a0074011835701824404105824504be0a2406f805b08ba23fc46888a7018702d403b40c186ee068c0614023802a008c06086ef06a2030c1bb82452202037c0fc8727223a245a0fcc2610185055e28983e0823b0d0c0b340e186ee037c8804043808606fa061c18102fa0d44110802680ef092c01ec0d30ef1009e01e802701c20c7c0c1817d061a0a94151813d0cb201dc1b5817f01861b540df80c9922e032448840e180ee009c01e836706d60c7c2a38551030605f435680e106163612070c17f0616030e06180e104563fc2070c2c1047e414a061d09b047e3fda03bc027007a0d9c1b5898704e60c7c03b86b3061a09fc4c1872112f901de1b3836b052e261a013c027007a)) (q (ReplayFast.packedGroup 6 0x456c87a807315220b141e180330572100434e8c8f00a611c428d86b3069e12441278445002243fc174815f01460a5c0444027808e0dfc28d81070d66124402083c30b5a16ac2b38027007e16ec0f4804f08c209ec17f801100b20fc402890f501c60b1423083c30d660d3c248852906ee01d4108806708fe13740a680f700fe3c3423c8eb280ff01fc3fb8fc1038e3efc429908681ef42f423c8fca80eb10140f8849100ea04ec419848f1f2e01fc8c18f0481c70c0c044c529098220347cb807f1dae0c8c782407f80fe460c83c81c7216d01d600182d90ac61cb42ea405184f6456c03a84d708fd013e0238041020e0e1c02783ed07d6014487a8529011211d423b81491fa90226867814908f23f4a028cd29009f041c16283870a16011c02085ad0a36159c2d58027080207a437a837f007e0d3c02783e701121a7487a809304260844376844101ee038c1a7812908ea11dc75a8d0106ee05340284129869e33b4781837709e211e41b1814d1d61038e0e3812908ea3cf40718f8282533df40718f3a81ef095c07b84751f22038c7a840f79e8a038c7c54093812603dc09481c11da611d476e41299d9a11d476140f7839a071c80984752011024e14380930386095a049d07108ea4192044c51b0ace0d3c370915b094e19bc2758089052603da044c13d0112024c09481c11d5611dc76941299d8611dc7544093839a071c09490088113022404981c31dda11dc7574093839e3eea044c0891f510106023837f0a36041c0f8838b00e61b848ad80650ada11ac231881b0b6619bc202859b04e6095400884c500ea46c447c82130256021c04984b7062e07040208ed28127021c16d40738d3200cc2d940658dc2456c2b684e70b66165c127405987d601bc893833e807f323c3b8869d06ce019401f4047808e146c02c837f0dce1b9434c80ff08021bd475d869d191e041c162814307ea0f342374059808e0dfc372869d191e1a648ae805900e60914230827b05fe0fdc03791270126135c04cc14304d901ce1e186e50d324574373851b020e1acc248850b070e01cc0028213040a08442bd82cb004e0fd420086ed03ae05a4857819280e706dc0248099029206a40398089038a073e23b9064813302640e481cf201205241c78fa48133052404c81c1178e41d204cca672069022623b902080e711dc8594049809209e202cc1070589011e1bf86e50d3a323c34c86e70a36041c1a7804708ce197c07f86f503d203642318177058a0e64109821120660eec1bb86ed090e1374044404786fe1b9434e8c8f020e0e5c1ca84c507160e448ae86e50d320bfc02384050d3a323c28d81070d66124419b8845228a182c03981e9067246c404c805906660cec8079011201640240a48557078e0bf47d2433b839240ec81a83c702550cce0e781c120f641d41e39183232e0cca19bd15d0dca1a6417f8047080a1a74647851b020e1acc1a781f106ee05240a181a9108a09b48a2846d00e60cdc1398fff07460cec3cd902720423f7481183db08ee1bfa19dc1c5067642ca1d1d06b0c2e41b2023c20504223fac02388f907fe0e7e170826c872b1b9c1a7839507170c0c25b838a872f0dfc372869d191e041c2318397098a050c667439980060e640e781c121090e6685c81c520d10e5e373834f058a0e560db83cd000a08142bd837700e60e4e149833c80bb159c02e83458b5605f408284d70e061b548ad405d82f61b94373869d0d320ae432c88b306c60174136404f849e0fc400383b70596013c11442c58e5a0b12036c17b0dca457434c82b9020a05f40f4806c844b013c1d48224826f011c04c8137199d0cde1148427066e0d2c1a243918a3619aa1c7c55b05f905660ac8796844b15541124073a2ba01ca1c6cc070e4230221c5cb750e422dca1c4c72d18dd0e1e396872719710e162bd82b8870709bc11380a50bc90dee3938af080eb449c03a84a686df0ae4372403f8d3a00fa137c2270aee088201fc6e10dca15b43378543007e1dc4137408985d24514044860a86cb13a41d5833c86c711ac1d588b3004d0d2e15c80e711650d162c286e28683135c136433b88ee0102035c50700d50ce61a990fa866304140f7432780661b9a190c72716490b8e545824b15490b7e1ab84d708d61c141719114827704cc09b82e102760b7a18fc72714dd0c563938a5a83af05646e4408d80063d240eb808d21610c0e3968b8685ff17842ed802685f711ac41f414d800a33ea01dcf0b0076053486442e98c16001c17442f9827602a217bc5ab0b5a009a176c699094d0bae347810485d307a411442e5828209b2014c13900510b8609b82e085c7177c336405f9f3e437402f42e18266008a168c72d0e5e29fa159c72f14090a9e396872f167d09fe393872d168509f6393872d1505052e1b3814a84eb09d4160911d04ea002414481dd04fa0acc168872f0a26325c01e8c0c84fb1cbc56b427580120d4405881dd00120b8411b827d04fe0a2415982a7007a09d2170c00905af05ec16b42dd841e0b0216bc36b05350b463978b3285831cbc3938cc2854f1c9c64d42758e4e3042105c72f1819036e06d86e082e705ec0894155816e174c10041058bbe17640134009858232f415382c1197a0774004911d08ba2f546078105046a2b62082c0d31669030e1a18162815b114c06140098582) (ReplayFast.packedGroup 6 0xa24003834f00f200ec2db814b054e323c0698080804300840028289000e0914230803b00b20a9c03e80498a2611740254021800a0a240038021058a04ac153803b08b2021c18340218a36001c2db800505121bc41b58a8d2252017c06c807900421314220823103a10086003800505120a9c01d80d30a2601e4546805f0b6e0dfc024807d009601a422c80208093146c1b5912900ca2a341fe834f079a06dc1028211033606740548365073d011609584b700fd001600290c1000e1cbc22e803f0a261c9c60d8ca5007a2b9201fc727168100ee39780a28027004c253400f8dde0d3c1098205001e436c381833d033a066420c40198e5e2d02007c6ef042608140278044800b003c003834f088200140088019098a01bc7fe9127086609bc06a83ef076e050c0fc4019800e003c22080590032001c0078005069e052c065844102ee024402680a48033001c00780050022110428d834f06d60e040a28059061609b475d85b705be0ec400c802f8e5e00863968c88800b003c2208007069e00440108005098a01bc7fe9127005e3e7406a81a6805f146c1f7803b228a0e6c1db846703f200bc250403b8a360dac38b809b00c900160078011013e1104003834f00b205dc2db837f007e45141d9803b00920e641e6812b06ee00141098205034a013e1c98702807f0dfc003800f088201642db81770022027c28d834f03e22a3403290ff007e177c0d680d70d52011401d808916be2dc45a982f10119003e007800701aa045c1a7851b06d61c5c87a8703007d003e1a7800f0296013a048c145094e0bec136404f809e001c1cd883f1a52001c027839b107e003c64780a5036a0514253404f8a36003c003834f06d60e040a2814f0616333c231826d1d760fd416f804e80cb0dac10f402b86ce0322007c007069e024c8a2839b1f3a00ac1088217001e413401f80a5222a1c0c26b85070cda0c2c04c81b68057024c1cd91450056001c1a790af00ca084c01f91150e06135c283866d03320e7a032c007012645147ce839b00560d3c1148091014a0dfc0db80890286019413640938a3600ac003836b0e2e17f40bf80930996026e01f8a8d06d61bc41a781a30d52137488d4093869e026c0ce819b008a024a04dc34f0452177c049c007007d00ae003834f03d2082428d802b0c16167401f911509ae1282015c32b03d2026c1028209040e079c00381970c0600ac354803e8057065c28d802b0e2d00fe153872f0e5a2b8c60c80ad194500ae34f800706fe00ac01f808904da07e416f80650125022623181770111024e0db856f046607e4049807f8e5e01fa01fc14300ae06dc1ce803e8057146c003834f00f206b438182df005609b402bc13d0286015c17040a58e5e08aa051c72d1831026e6478a8d03290256397872d0e4e3332044c5b7073101fe3968cb480f31cbc3968b9880eb000429280738b9234e2036ca8d191d019604a809709ce11b417c819280b30fdc1f8856f1f39013e1658225226e4422024cb710e462dd2009c46b0d59001e1a780b1069e004c18883810656001c144851b0092013c2d5856706620414286404f88c6013a029cabf096e2b4a024c00700260d3c188838106561b94373915d0d32010632c81050579002e02081be800f0d3c009831107020cbc19583290a36001c233805301b202848ad8295008e01941c180a5026a0b52003c51b0016159c1a7801306220e0419585c3020e323c003846100920f9c1f682f700da34b402c822080db029416a8059858a0e1c141847508ee01641dd82c91dd6071c83040599d5a3f0c0e38fb88093002c0038461089e0d3c009831107020d64195810700920334696801104de107c1fa807d01de148c3af829d0eca0c843938b43021e2a2a024c3110dca19cc005800708c2113c1a780130b86323c28d838106b20cac083838301560b140da81bf04ee010410e84030b8e17c40da807d01e21d743af85230f06218c3b2870f05c606f45a1804b1839001e1a780130b860c440058c8f0a36159c1c0832b020e001c13d80490b560bfc02c82c508ba01360fb909080931b941fb8699012a0bfc21940078a36159c02485ad05ee27cc20090e107e2111400380950865012602486e680170d3c009831107020cbc19685c3020e002c22784630136323c026807322b61b84235856d0b6619bc1768143027a01e47f582c50256021c14183c71dc501361a783810656041c372915d0d320bfc11380ab025612dc1c6872700ee2cba005c51b069e004c1888381065e0cac194800b00a60364050804f00ca1b9c07f82bd0b82111a005c34f00260c441c0832b0016013c372915d0d320bfc16a82271fd6013405e868305c20d02005c34f00260c442e1810702ee323c02782c5036a002c262813680cb34b40088f1280a31bcc17f80e8804f1c0c17586e08027009c144834f0a36004c2318567068a009c144801308c60c4428d834f00da1b9409884dd06ee0172024c3ef00920fda009c02706fe146c1a783770626004c027805d0b5613740be404f80e60192009c51b02f61bbc03686e50dce04c415c865909ba07a41a5805d0026006c099815903e9011e15c80ff0dc1010637283850dcd00fe2948003007e3bc40e19068807f073418e4027808e009c233915b21ea01cc136803f07ce04f4245403f820e011c1bf802708ce))) (q (q (ReplayFast.packedGroup 6 0xd0c0b380ef02bf0fec5df415b85de05e20acc72f161101163938044829f1c9c54b414d8e4e30f206ac3430172174c06a414b8e5a1c9c62441458e5e2aba0a1c72f162905063978a88827f1cb45ad413b8e5a2c2a06bc2ef06c2035a09bc72716a104d63938b5c82670d5c064c5070191008e180802281330d1c04c403d88aa00f205ec325017900fe139803e82630dac28b40f5874205840618103015604c42bf857301e904c62bf8e0f08d219a2096c351002a057438385d70b560dba094c5130259049656884ad15b1032e3ad87e90195046e24f90e481eb23e48904033944e114c5e4401b9ba2137426a80f903de196437786e10dce00cc20e8719004a17a42a485c500361ac2077c2cd0949038e5e884ad17ad01d618783550dde008c03a409d81ea038c56b409789860272014c69d005100b628d8097032604fc06e802d018d01be07791308047099c0d9802302b601ba089c29f0fa502060408a5c81ff1cb407f40f38e5e1cb463540ef8b42129a073c371015e0904302409387fa088a048c27b049a0912035c267069a090c07940138026128a026c72f15dd00fe0088067007e0134035851308a2024454c803d03b902460ab81dc80d7019c01f800900d62b0c5e0809103de172406d81dc80d703e428482dc809b0d340ee8009150a004457980e501b6307c58f403f807e019c026800101261c9c228806b004201da049c36b020e000439780e70126039451240e78542055c54e406b8e4e289c07289fe809b00fc033804d02260a9a026c06b0032028c393804d151501ae083800100ba1cbc0728a88807f00fc0358066806f1c9c01b408d8e4e1cbc652406b8002039c035811701de023208bc72714c903be28982710f0a1d9489c8727179102363938ac880d7039c0008107022e01ac04687770f06092c3978a62811b1cbc04640e78002144c08d80e704fa09c402887850eca44e4036c72d00d9039e1a680e901de03e438381db01ce012a08dc51d0182045e083800106c2144c1688027218209c406981db155100fe01f8107022e0c8201fc03f0032147406082a6822f03e4089c10704fd027e3938af880cf019c0898be7013e1cb45f6858b095a2f92089c09f00ce041c3938bee813f019c3978bea80cf019c04f81170e4e044c60e858b014630242568c10822f1bdc0324113822601940f78dd101f2009426a84d9229a045c3938a32822f117427784f90e4e213c5d141138e4e2a9204fc72d00ce044c187809f06d6041c134811903fe0a6a089c06706d6098400f409f8cb2374403e81ef02f6135419485d9013e044c36f85970e25019e033803b00c6144c3f2872f145e30142568c0d00222a340d1811717ea135c3bb835d0f06060c0b64117954644e45d041118e5e1cb462240418e4e0102087c727156103fe3978ae281ef12b400840f5895a12d456740ef8a12374402440e98a120a246e8805881cf172400540a186a60282071c4b509722b2a06dc1db00150286187865f01420ac437386e104d60f3a06cc65d064d035e13281ab058e049c70140d580aa1fa40b140bf817e03540e481d31db5035684481c71e1d02fe85f8ef5039641b205ec4dd09ca02f405f40cb868e435a064c705222a15cc0a340bd82621c5a058c1410a36096c17240a98cb20c2406d40238222045401140a3824a196418782bb0661027e26b85d9020a1bf40b9863281371fa402a408381060b1a04cc0b91b120de2049c0d3016a0ab40d740918e5e325a046ca6319222f141678ac681171c9c4ff404b8e4e012a044d11d0075021e393821a81071e2c4368082810327d41bc8a1e80fb0d4c378865903de05ec2ec821480df07ac03740758cb203d201fc72f1645006601f801880e71c9c1c440518e4e014202cc72700b101c63938a2680df0db4833406d8e4e2b9a01fc70b0e4a00fa034c72f1545019e3978afc80cb1c9c3968c1c80c71cbc3938c1a80bf1cbc616405d8e5e2bda02cc72f17c101461738be2809b039457c404b8e5e2b92022c72f18d901063978c46806f1cb465340278e5a1cbc5ef4021806e27fc05c8a2680370d9c0fe4011800209d2005c347049100162d3811a80030d3c002825f06d20e04142814b0622051400d836904be07941a78011000201cc0c84005804e00140248005004e00840054027820e0014005851d0089002e002800b00da0144024400b80b20014024851b00b200141a7831104fa012c06f804d00ba159c1958377004e15042d5800a804f0104013404d800a013402cc36b0a3a44a403287170d3e16740838005069e0b4408286a905be1c0c2bc90f503161e3c13640518626323a027c3611465013618f84b70629012e3938a1680931cbc3938a80808b06b416840218b1609f2003c7271411001600280070042006e00d8291028a0d3c12f814b094e18a4045911d0121006e148836904be07941a7841b00e2167c1298051050a052c6ee84a70036039c66a833c8043001412f807505220da40f2834f050a052c0a2801186ca09b2002c01100fa001c0028289007601241534011800e0014008824508c20162008c00507fa146c02584c500420a24003834f0b6e01e40a5801121b2018c0da8a0d01b20dd4185814500ce3b54022912904da110426b842e8097001413d804d00fa0014144800700760a9c289804b089e0e42026c021000a) (ReplayFast.packedGroup 6 0xae001872d175d0086001872d147d00760698157046a2a9a005c1270311000e00e80430016012c188829100061c9c54f4003801600ac00e804b06a209cc0218311052204242c58047029e061c0018727003a012c0638ac900423ca417784ad156a0c4c11b400380560d44383801d0016012c00a8043029e061c1398311052204241b485170b16011c01b845d00060dcc21084ad046e037402b82ec801700ac1a88043006e007402683110b160a4400580c700a6027c027827302120074393803b02161df43b180c704e600cc5a48bc9016a038c0788313176a0d7417781291e523c7c08f81c3021a01bc79c4053806e013418882910056162c1a8800b00761dec3e0877d0f621d8c1398109068600740598053021601541bd84b70e4e017202ac18700aa07ec2e4831b074a0afa02ec0b3068613e400e845d109e03c425680d1019e017406a80fb02aa2454157818d06320c4c047812902422d9a02ecb7f1936061c1898f2905de3162029c04d06220a44015858b001613e403180d500a5002e015858b0622007400a800b009e0fec256877705561e0c0968699094e047c04f80fd096e2ef2005c02b06a21c1c2e480150b1600dc00e80b32272002c3bb877d06321e0c3d8805506f60a2c0b6811f00a612b417682ae80a7007411f404d89f200ac1a88037003a0294026808d023a1ddc3c180d500b200441488305008a0b1c00c404d803a1c1c14485c900b202cc04d9138808700dc015801d0086012c2c58047009a1c9c5528a8b1592055c2568011153d0136021872700560074025858b008e0c4402984ad025a08da023c01d0e4e2b4a021c03700560074021858b009a0174023872700ca03dc57c406587f61ddc3c1824b01ee2e8a023c01d0372011c031811d0eee1e0c1388727165d018e00e87271925017600e805d0e4e2bfc0728b2480bb44e43bb878304961c9c27c801d1802035409b404d8056010c2c5831106a20074144870702ba175c026804f095a0aac15c82610702129c1ac811f0252027a027c01d0e4e2f42026c02b06a21c1c2e480430b160c4401b80db008e12b425b801d0e4e2ff40968c10808f00743938c08808700dc0158351003a018c021808d023a1ddc3c1824b0031010e00e87070512172406d8058806f00740248311011608e40218291008e00dc08b872701aa285a01bc01d009200ac1a880070116162c01b83fb0eee1e0c18880150e0e12b40ee812d0d321b9410c8281094e047c09480fd06ba2932021c01d00560124045858b006e010c07b8047803a01c2021c01d00560124003858b006e010c08f8047022e1c9c0658a32808f00ac00e80490b1600dc00a84ad05da0772021c3fb0eee1e0c09480fd009d00de00e831e80570074036834304fa0254188827f0a26010c148805122721ddc3c1804d006e17ac063802b00e60b1c1ae800902da146c08f828d05da011c1c382510589011e0238295230100ae00e809500ba007404a8311008609f41488051009a17ac146803708a644e43be8763016609cc0b88087096604ac162819f030e06ec68780f101323ca41be81d303b200ac17b8f2e809b007413e80950622010c148805122721df43b187770f0602cc13f8513009a01cc163835d001205bc066827b0256116410182c4809b007404a8043009a01761c38313095a021a026c01d04fa0254188829100a244e43be87b1016605c404384b30256024c2e480550589010e00e827f0a2613e413e806504e21e143b2811d2272030c1fd803700a202ac1c3801109660adc095403b823a44e40af402f81da12540b5401d803a00ec16b803b003a0d3c098804d003a097c008802f020e0b9c02184ad045a2e1c62e80d7180d013611d801c8077447400e803b06a20984098403ba23a00bc173801d020e002401d8043845a097201dc107045a04942568c0701de2f3a017c01d005e0d3c08381dd0262097c16b872d003a281c5188a1501ae08ec525402fa23a1cb400e810703ba00bc2c5823b007612b4500403b8b16041c0ee803b095a27d201dc03b143e048c50d403b80760b1c09187850eca03ac040403b945203940758a42805f041c0ee8a0713fa08ec1168a4b024629b200ed11d00ba00ec008802f0512007415981410286013413282ef0e5e2bf4591835b035604743bb87c702b6126c161401d80ba0dac01d8cdb005e05d414480110a1e000405e807700d2147c81e86030e2e1abc313862f057e00741068209008501de39781631492035c509405d80760174182829080bb00ec017800100ba04cc0f1405d805e00ec0088289000201743978133013a143c2568c05007a3242034c72f04b22d3c01e8b7a80bb00ec008802f0e5e04cc2568a6a8077447402e814100ba00ec017872f08ba01a403b820f0a12046a02ed11d007600bc044820f09ae141c284807f00ba1cbc57e8b2b01962c8a03fc4f900fe1cbc08d80c30eee1e0c1258bf5180a0d740c1812881132a3401d802f041e141c28481e300ff01fc15a845d00ee082a03fc51302c212b425a8c0480770a84017820f223a14243978a2f144a0394531402f85a20a9c0448011223a00ec12580ff0f0a1d94168827309f204741fd84b3096a01fc01780f50e5a328a044c2a7004f009c04482d102cf092c06983610f121ee4320914e82c309c48e0816082c728a405d8a2e82c3)) (q (ReplayFast.packedGroup 6 0xa3c002400f80122a340088007007500260038019007e0774003800f004a00543f280090051005600380150031003e0ee80070032003c00ac7290025003e0038019096200a401380bb005e0d44064400d81ca0082003c0150022003c0158027003a001c006801301ca007c0bd85f9000207bc05185d903ba02a4041802e801b005438f8010800f0054008802d000e0da40ea800c80434474016400f801e00560108000801f000400880f9001b1c7c009400b807e0062003c003000e00cc1a886ef0062097c00f801b06fe002c00e8347001e008c012818705ea03ec00680190056162c00a815d0bae0184014854301c218d408583fb04c61e4a007c01b005e0bbc1798025003219646e882a909ae1354007813d094500ce02180068063000400d803900620dfc0058037055200cc32c86630cca00a41a6803b002200240738d1303b900ce1bf800b069a00dc1518263055218d47d5802f0072097c00f80130dd20d24013801d00660d7428182d30df6216c3c1812f058e07cc0ee90290ae6441438f8d13002100de081803d002600741b480270c2600dc38f877700221e0c020403d807a046408a834d06fe097c3818029003a007c3828061085200ac06380b91ea211d47a2403d803a046401484ff069a097c005837f00720114081801b0062007c1b4811303b208f40f6803d017200ac0238e0b01f200ec0a4801102ea06da023c14905b1011619a86ef0dea38b470582a48087004c38f911d00210106891809703ba0b1c017403984be007c2e480390ba2004c1a887068047008c7d5403f8e46004201ec34702ca0802005c37f0006097c0058755092614b480f801b007a02fc12381a1057e004c394871f0032454c008403d803e00e42e8801306a20a62006c707005603ec00e400b80164474008803d0e3e003201ec00b223a004412f801f030a007407d802b01f200ee3918018807300ac2e9801e806f002c00680358e520062000c001014d00ce00080c4805f0004523402d800228b2015c00114c100a60008a68804f00045014025800228ea00fc0011445007600089f8803700045084019800229e2009c00114f500460008a7c801b00040ef400b80020032004c001001a12c453c4007800200e4516400380720006000801d000600243f2800700221c9c2568b2e800f000400e800b01f2000c003845d03de374426c84d50cb20c3400486e7083a1c9c545801f15f1002e00180090031001e0018009000d000e000801d00160c346e881ef0cb203e426c8003050a003c373841d1b9a000400e800b03de03e40098003050a1964186800900ea003c373841d1ba2136426a84d70a261c9c0128a9f156a2b2405b835d003500962898025016a09b4226811f019a00ba012cbc9003f13bc11a401b89de06c2001c001003a002c00480130006019c01f80f90fca12b43938ad3015a324a009c001003a002c1868013050a006c00e800b061a004c000800901160a1407c80c703de009408b8dd109aa135c32c86e722f2021420e8727144e03ec06e826d21c206141f380568027000400e8009007e1f9439384ad14dd003e186801a8017144c004801d0002000c024830b0096002c02c80e90522023401e806680170024024845d0012012400e80030002012c89c87770f06092c03380a501be0d3418583690702144c3778235019a002c160800f008a0d740b6811f0a360b943038012801f04e4035400b8012007400087e509221c9c0f04009800200741a6836b017a0c2c01a800906d60c2c03e81070035002600486a9001e40f40a988f70301002688e801d00020c2c13080348003002c13f801d0012002c04a8001014200ac0084009803a002c13e8513012a0c341a68051004e0da402d801f070e01b416787770f0612dc095803300120404014807306ba05bc0b680cd023e0244016826d02a2031c17284e909d6045406e8247048201ec0c74033803a002c04a805b005712b41c34027803a002c13e8003007e019c077806c8017002c01582a68017007401080270002002400e800305a20c2c14280670496034c03c87890f0e1ee43e5800b01e6099c1a6903d028e17c46d7813d045d009e013802b803a0086186836b0a3e0a6c06c835e803b008400e80030e4e2c32010c02b020e00842c5801d00062c0c2568b0480570074001815880430074001813a803b007400884ad00560084019858b00061c9c61a402b803a008416b8032803b00cc0108351003a0da42c5802b00060c441c0803b021e00dc09a877d0ec61c9c22e8c35176212b425b82350166053461480cd01e204b40638c2f01f6070c0e68f39048e02c201dd11d003b00ac001806704961e143b2801d006f000c08791390e4e2ec200ec02b0006019c12587850eca0084019858b020e00745d491391555007622e8067006e03ac00e4037895a2e9a019c0030082447401580210a26000c03380330512017c01e8144806700ac001806704961e143b2803322720512019c0030e5e2eb2015c02100061c9c520803700061c9c520872f147a00ac16b8a188057000c3938a410e5e28f44f880e501d628da010c00302960444015834f0042097c09840218006052c088813f0042041c00480670496034c3c487870f721f2c005823b000600ca015c003029600dc001814b0056059c0104037a23a019a019c72d1845) (q (ReplayFast.packedGroup 1 0x1474060802b0002003400f4001800e0024007800100160dac28e87170d3e1a8c86085f1002602f4377802f00321aa40828731015e005c00d82bf005a) (ReplayFast.packedGroup 0 0x30002001c01a40018012001c00e80130016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32493 : (runProg 6 (evenMask 217) (s32493,get4 s32493 0) p32493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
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
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h44 h56 h64 h72 h76 h80 h84 h96 h99 h103 h108 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z815 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32493 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R Z7368 u99 99),(R u1 Z3 1)⟩,⟨(R Z1119 u24 24),(R (R Z4777 u72 72) u79 79),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5558,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2829 103),(R (R Z6460 u24 24) u99 99),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z148,(R Z4010 u72 72),(R Z7602 u99 99),Z148⟩,⟨Z1323,(R Z4902 u72 72),Z1323,Z1323⟩,⟨Z2179,Z5777,Z2179,Z2179⟩,⟨Z3018,Z6666,Z3018,Z3018⟩⟩,⟨⟨Z455,(R Z4280 u84 84),Z455,Z455⟩,⟨(R u76 Z1442 76),(R Z5235 u79 79),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2338 45),Z6018,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3205 u128 128),Z6843,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4502,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5397 u84 84),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2575,Z6222,Z2575,Z2575⟩,⟨Z3458,Z7102,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3765,Z7512,(R u65 Z28 65)⟩,⟨Z1142,(R Z4807 u72 72),Z1142,Z1142⟩,⟨Z1962,(R Z5593 u112 112),Z1962,Z1962⟩,⟨Z2893,(R Z6500 u99 99),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z207 1),(R Z4044 u72 72),(R (R Z7654 u24 24) u99 99),(R u1 Z207 1)⟩,⟨Z1353,(R (R Z5110 u78 78) u112 112),Z1353,Z1353⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5810 u112 112),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3038,Z6734,Z3038,Z3038⟩⟩,⟨⟨Z524,Z4330,Z524,Z524⟩,⟨(R u93 Z1485 93),(R (R Z5280 u79 79) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2440 44),(R Z6068 u99 99),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u64 Z3267 64),Z6918,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z931 u84 84),Z4619,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1749,Z5428,Z1749,Z1749⟩,⟨(R u113 Z2616 113),Z6274,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3506,Z7174,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R Z7536 u99 99),(R u1 Z45 1)⟩,⟨Z1178,(R Z4837 u72 72),Z1178,Z1178⟩,⟨(R u103 Z2013 103),(R Z5645 u112 112),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2963,Z6548,Z2963,Z2963⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4171 u78 78) u112 112),Z7719,(R (R Z294 u72 72) u78 78)⟩,⟨Z1380,(R Z5158 u78 78),Z1380,Z1380⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5860,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u44 Z3062 44),Z6795,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u76 Z594 76),Z4372,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1505 29),(R Z5311 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),Z6120,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3327,(R Z6976 u24 24),Z3327,Z3327⟩⟩,⟨⟨Z991,Z4687,Z991,Z991⟩,⟨(R Z1791 u39 39),Z5475,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2708 113),(R Z6367 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3566,Z7221,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R Z7575 u24 24),(R u1 Z92 1)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z4871 u72 72) u112 112),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u103 Z2057 103),Z5695,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2989,(R Z6588 u99 99),Z2989,Z2989⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4231 u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1407,(R (R Z5186 u78 78) u112 112),Z1407,Z1407⟩,⟨(R u109 Z2319 109),Z5978,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6819 u24 24),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4419,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5354 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2528 49),Z6184,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3394,Z7054,Z3394,Z3394⟩⟩,⟨⟨(R u29 Z1057 29),Z4723,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z1835 44),Z5507,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2779,(R Z6414 u99 99),Z2779,Z2779⟩,⟨Z3595,(R Z7311 u99 99),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3710,Z7491,(R u1 Z10 1)⟩,⟨Z1125,(R (R Z4783 u72 72) u79 79),Z1125,Z1125⟩,⟨Z1934,Z5571,Z1934,Z1934⟩,⟨(R u103 Z2833 103),(R Z6472 u24 24),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z162 u12 12),(R Z4023 u72 72),Z7618,(R Z162 u12 12)⟩,⟨Z1330,(R (R Z5070 u78 78) u79 79),Z1330,Z1330⟩,⟨(R Z2185 u108 108),Z5786,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3024,Z6678,Z3024,Z3024⟩⟩,⟨⟨Z476,(R (R Z4293 u84 84) u112 112),Z476,Z476⟩,⟨(R u76 Z1449 76),(R Z5244 u79 79),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2363 109),Z6030,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3209,(R Z6851 u99 99),Z3209,Z3209⟩⟩,⟨⟨Z897,Z4565,Z897,Z897⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5402 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),Z6238,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3464,(R Z7112 u24 24),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,Z7517,(R u65 Z32 65)⟩,⟨Z1146,(R Z4814 u72 72),Z1146,Z1146⟩,⟨Z1967,Z5616,Z1967,Z1967⟩,⟨(R u113 Z2927 113),Z6512,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z244,(R Z4130 u78 78),(R Z7661 u24 24),Z244⟩,⟨Z1357,(R Z5120 u78 78),Z1357,Z1357⟩,⟨(R (R Z2240 u99 99) u108 108),Z5840,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3045,Z6750,Z3045,Z3045⟩⟩,⟨⟨(R Z533 u12 12),Z4344,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1489 93),(R (R Z5293 u79 79) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6082,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨(R u64 (R u56 Z3275 56) 64),Z6948,(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩,⟨⟨Z936,Z4651,Z936,Z936⟩,⟨Z1754,Z5437,Z1754,Z1754⟩,⟨Z2652,Z6284,Z2652,Z2652⟩,⟨Z3524,Z7204,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,Z7542,(R u65 Z65 65)⟩,⟨Z1182,(R Z4846 u72 72),Z1182,Z1182⟩,⟨(R u103 Z2027 103),Z5652,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2972,Z6556,Z2972,Z2972⟩⟩,⟨⟨(R Z298 u78 78),(R Z4183 u78 78),(R Z7733 u99 99),(R Z298 u78 78)⟩,⟨Z1386,(R Z5164 u78 78),Z1386,Z1386⟩,⟨(R u45 Z2299 45),(R Z5867 u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3067,Z6800,Z3067,Z3067⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4396,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1509 29),(R Z5326 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2515 113),(R Z6134 u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3351,Z6984,Z3351,Z3351⟩⟩,⟨⟨Z998,Z4692,Z998,Z998⟩,⟨Z1821,Z5480,Z1821,Z1821⟩,⟨Z2734,Z6378,Z2734,Z2734⟩,⟨Z3574,(R Z7239 u99 99),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,Z7580,(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),(R (R Z4884 u72 72) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),(R Z5701 u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2994,Z6608,Z2994,Z2994⟩⟩,⟨⟨Z366,(R Z4244 u79 79),Z366,Z366⟩,⟨Z1411,(R (R Z5196 u79 79) u84 84),Z1411,Z1411⟩,⟨(R u109 Z2323 109),Z5986,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6825 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z745 u16 16),Z4448,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5373 u84 84),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2532 49),Z6192,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3412,Z7084,Z3412,Z3412⟩⟩,⟨⟨(R u93 Z1077 93),Z4728,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1857,(R Z5516 u112 112),Z1857,Z1857⟩,⟨(R Z2783 u120 120),Z6428,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3633,Z7317,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,Z7496,(R u65 Z20 65)⟩,⟨Z1133,(R (R (R Z4794 u72 72) u84 84) u112 112),Z1133,Z1133⟩,⟨Z1943,Z5576,Z1943,Z1943⟩,⟨(R u56 Z2843 56),(R Z6480 u24 24),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4029 u72 72) u112 112),(R Z7635 u24 24),(R Z166 u12 12)⟩,⟨Z1341,(R (R Z5081 u78 78) u84 84),Z1341,Z1341⟩,⟨Z2189,Z5799,Z2189,Z2189⟩,⟨Z3029,Z6692,Z3029,Z3029⟩⟩,⟨⟨(R u76 Z488 76),(R Z4306 u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u96 (R u76 Z1458 76) 96),(R Z5252 u79 79),(R u96 (R u76 Z1458 76) 96),(R u96 (R u76 Z1458 76) 96)⟩,⟨(R u45 Z2385 45),Z6050,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3254,Z6875,Z3254,Z3254⟩⟩,⟨⟨Z904,Z4595,Z904,Z904⟩,⟨Z1712,(R Z5407 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2589 49),(R Z6248 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3489,Z7125,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R Z7522 u99 99),(R u1 Z37 1)⟩,⟨Z1167,(R Z4824 u72 72),Z1167,Z1167⟩,⟨Z1972,(R Z5633 u112 112),Z1972,Z1972⟩,⟨(R u113 Z2939 113),Z6520,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z258,(R Z4142 u78 78),Z7689,Z258⟩,⟨Z1362,(R Z5126 u78 78),Z1362,Z1362⟩,⟨(R u44 Z2245 44),(R Z5845 u112 112),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3051,Z6754,Z3051,Z3051⟩⟩,⟨⟨(R u76 Z541 76),Z4358,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1493 93),(R (R Z5298 u79 79) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2496 49),Z6092,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3317,Z6954,Z3317,Z3317⟩⟩,⟨⟨Z962,Z4667,Z962,Z962⟩,⟨Z1760,Z5442,Z1760,Z1760⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z6354 u24 24),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3531,Z7209,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3855,Z7559,(R u65 Z69 65)⟩,⟨Z1187,(R Z4861 u72 72),Z1187,Z1187⟩,⟨(R u56 Z2044 56),Z5669,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2978,Z6564,Z2978,Z2978⟩⟩,⟨⟨Z305,(R (R Z4190 u79 79) u84 84),Z7761,Z305⟩,⟨Z1395,(R Z5176 u78 78),Z1395,Z1395⟩,⟨(R u45 Z2306 45),Z5954,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6807,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4402 u112 112),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5339 u84 84),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2519 113),Z6150,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3357,Z6989,Z3357,Z3357⟩⟩,⟨⟨Z1005,(R Z4702 u112 112),Z1005,Z1005⟩,⟨(R u44 Z1826 44),Z5493,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2749 56),Z6394,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3582,Z7244,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3978 u72 72) u78 78),Z7585,(R u65 Z116 65)⟩,⟨Z1304,(R (R Z4889 u72 72) u112 112),Z1304,Z1304⟩,⟨Z2136,Z5754,Z2136,Z2136⟩,⟨Z2998,Z6620,Z2998,Z2998⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4252 u79 79),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1417,(R (R Z5207 u79 79) u84 84),Z1417,Z1417⟩,⟨(R u109 Z2328 109),(R Z5994 u99 99),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6831,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z750,Z4462,Z750,Z750⟩,⟨(R u93 Z1594 93),(R Z5379 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2552 113),(R Z6200 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3422,Z7089,Z3422,Z3422⟩⟩,⟨⟨Z1095,(R (R Z4755 u72 72) u78 78),Z1095,Z1095⟩,⟨(R (R Z1866 u99 99) u108 108),Z5526,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2787,Z6440,Z2787,Z2787⟩,⟨Z3642,(R Z7332 u24 24),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R Z7504 u24 24),(R u65 Z24 65)⟩,⟨Z1138,(R Z4800 u72 72),Z1138,Z1138⟩,⟨Z1948,Z5584,Z1948,Z1948⟩,⟨(R u56 Z2852 56),(R Z6488 u24 24),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4038 u72 72),(R Z7640 u24 24),(R (R Z190 u72 72) u84 84)⟩,⟨Z1347,(R Z5096 u78 78),Z1347,Z1347⟩,⟨(R u44 Z2198 44),Z5805,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3033,Z6715,Z3033,Z3033⟩⟩,⟨⟨(R u76 Z501 76),(R Z4312 u84 84),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1474 29),(R (R Z5272 u79 79) u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2398 45),Z6057,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3261 u128 128),Z6895,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z926,Z4611,Z926,Z926⟩,⟨Z1734,(R Z5415 u84 84),Z1734,Z1734⟩,⟨(R u113 Z2603 113),Z6256,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3498,(R Z7140 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R Z7531 u99 99),(R u1 Z41 1)⟩,⟨(R Z1172 u24 24),(R Z4831 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1976,Z5640,Z1976,Z1976⟩,⟨Z2953,(R Z6534 u99 99),Z2953,Z2953⟩⟩,⟨⟨Z267,(R Z4165 u78 78),Z7706,Z267⟩,⟨Z1369,(R Z5151 u78 78),Z1369,Z1369⟩,⟨(R u44 Z2254 44),Z5852,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u64 Z3057 64),Z6768,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u76 Z548 76),Z4366,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1497 93),(R (R Z5304 u79 79) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),Z6113,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3323,Z6960,Z3323,Z3323⟩⟩,⟨⟨(R Z984 u84 84),(R Z4674 u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1786 u39 39),(R Z5468 u112 112),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2680 u84 84) u120 120),Z6360,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3540,(R Z7215 u24 24),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3868,(R Z7570 u24 24),Z88⟩,⟨Z1196,(R Z4866 u72 72),Z1196,Z1196⟩,⟨Z2048,Z5679,Z2048,Z2048⟩,⟨Z2985,(R Z6580 u99 99),Z2985,Z2985⟩⟩,⟨⟨(R Z322 u39 39),(R Z4206 u79 79),Z7810,(R Z322 u39 39)⟩,⟨Z1402,(R Z5181 u78 78),Z1402,Z1402⟩,⟨(R u109 Z2315 109),Z5964,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3087,Z6812,Z3087,Z3087⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4412,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R (R Z5347 u84 84) u112 112),Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z6170,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3384,Z7039,Z3384,Z3384⟩⟩,⟨⟨Z1042,(R Z4706 u112 112),Z1042,Z1042⟩,⟨Z1830,(R Z5500 u112 112),Z1830,Z1830⟩,⟨Z2769,Z6406,Z2769,Z2769⟩,⟨Z3589,Z7307,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3994 u72 72),(R Z7597 u99 99),(R u65 Z128 65)⟩,⟨Z1311,(R (R Z4895 u72 72) u112 112),Z1311,Z1311⟩,⟨(R u44 Z2152 44),Z5771,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3009,Z6658,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z441 65),(R Z4274 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1437 u12 12),(R Z5221 u79 79),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2333 45),Z6008,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3169 64),Z6836,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4490,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u96 Z1643 96),(R (R Z5385 u84 84) u112 112),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2556 113),Z6214,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3452,(R Z7095 u24 24),Z3452,Z3452⟩⟩,⟨⟨Z1114,(R (R (R Z4763 u72 72) u78 78) u112 112),Z1114,Z1114⟩,⟨(R u45 Z1879 45),(R Z5546 u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2796 56),(R Z6452 u24 24),(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3649,Z7350,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3679,Z7390,(R u1 Z4 1)⟩,⟨(R Z1121 u24 24),(R (R (R Z4779 u72 72) u79 79) u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5567 u112 112),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2830 103),(R Z6462 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z153,(R Z4012 u72 72),(R Z7603 u99 99),Z153⟩,⟨Z1327,(R Z4903 u72 72),Z1327,Z1327⟩,⟨Z2182,(R Z5780 u112 112),Z2182,Z2182⟩,⟨Z3020,Z6668,Z3020,Z3020⟩⟩,⟨⟨Z459,(R Z4285 u84 84),Z459,Z459⟩,⟨Z1443,(R Z5240 u79 79),Z1443,Z1443⟩,⟨(R u45 Z2339 45),Z6020,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3206 u128 128),Z6845,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4506,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5398 u84 84) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),Z6224,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3460,Z7104,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3767,(R Z7513 u99 99),(R u65 Z29 65)⟩,⟨Z1143,(R (R Z4808 u72 72) u112 112),Z1143,Z1143⟩,⟨Z1963,Z5596,Z1963,Z1963⟩,⟨(R u49 Z2895 49),Z6502,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4047 u72 72),(R (R Z7656 u24 24) u99 99),(R u65 Z221 65)⟩,⟨Z1354,(R Z5112 u78 78),Z1354,Z1354⟩,⟨(R (R Z2237 u99 99) u108 108),Z5814,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3042,(R Z6736 u24 24),Z3042,Z3042⟩⟩,⟨⟨Z525,Z4334,Z525,Z525⟩,⟨(R u93 Z1486 93),(R Z5282 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u64 (R u44 Z2441 44) 64),Z6072,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨(R u64 (R u56 Z3269 56) 64),Z6921,(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨(R Z932 u84 84),Z4620,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1750,Z5430,Z1750,Z1750⟩,⟨Z2628,Z6276,Z2628,Z2628⟩,⟨Z3508,Z7177,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3832,(R Z7537 u99 99),(R u65 Z62 65)⟩,⟨Z1179,(R Z4840 u72 72),Z1179,Z1179⟩,⟨(R u103 (R Z2024 u99 99) 103),(R Z5646 u112 112),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2965,Z6550,Z2965,Z2965⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4172 u78 78) u112 112),Z7720,(R (R Z295 u72 72) u78 78)⟩,⟨Z1381,(R Z5159 u78 78),Z1381,Z1381⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5861,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u64 Z3063 64),Z6796,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4376,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1506 29),(R Z5312 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2512 113),(R Z6122 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,(R Z6977 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z992,Z4688,Z992,Z992⟩,⟨Z1818,(R Z5476 u112 112),Z1818,Z1818⟩,⟨(R u113 Z2713 113),(R Z6368 u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3568,(R Z7227 u24 24),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R Z7576 u24 24),(R u1 Z99 1)⟩,⟨Z1254,(R Z4873 u72 72),Z1254,Z1254⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),Z5697,(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨Z2990,(R Z6592 u99 99),Z2990,Z2990⟩⟩,⟨⟨Z354,(R Z4232 u79 79),Z354,Z354⟩,⟨Z1408,(R Z5190 u78 78),Z1408,Z1408⟩,⟨(R u109 Z2320 109),Z5980,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3102 u108 108),(R (R Z6820 u24 24) u99 99),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z695 u16 16),Z4420,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z5358 u84 84) u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2529 49),(R Z6186 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3395,(R Z7059 u99 99),Z3395,Z3395⟩⟩,⟨⟨Z1065,Z4724,Z1065,Z1065⟩,⟨(R u44 Z1836 44),Z5508,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2780,(R Z6416 u99 99),Z2780,Z2780⟩,⟨Z3613,Z7312,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3715,(R Z7492 u99 99),(R u1 Z11 1)⟩,⟨Z1127,(R (R Z4787 u72 72) u84 84),Z1127,Z1127⟩,⟨Z1936,(R Z5572 u112 112),Z1936,Z1936⟩,⟨(R Z2835 u120 120),(R Z6474 u24 24),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z163 u12 12),(R Z4024 u72 72),Z7625,(R Z163 u12 12)⟩,⟨Z1332,(R (R Z5072 u78 78) u79 79),Z1332,Z1332⟩,⟨(R Z2186 u108 108),Z5787,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3025,Z6680,Z3025,Z3025⟩⟩,⟨⟨Z478,(R (R Z4294 u84 84) u112 112),Z478,Z478⟩,⟨(R u96 (R u76 Z1451 76) 96),(R Z5245 u79 79),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6034,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3211,Z6857,Z3211,Z3211⟩⟩,⟨⟨Z898,Z4568,Z898,Z898⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5403 u84 84) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),Z6242,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3465,Z7118,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,Z7518,(R u65 Z34 65)⟩,⟨Z1147,(R Z4820 u72 72),Z1147,Z1147⟩,⟨Z1969,(R Z5620 u112 112),Z1969,Z1969⟩,⟨(R u113 Z2928 113),Z6514,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z247,(R Z4134 u78 78),(R Z7674 u24 24),Z247⟩,⟨Z1358,(R Z5121 u78 78),Z1358,Z1358⟩,⟨(R Z2241 u99 99),Z5841,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3046,Z6751,Z3046,Z3046⟩⟩,⟨⟨(R Z534 u12 12),Z4345,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1490 93),(R Z5295 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2490 49),Z6084,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3276 64),(R Z6950 u99 99),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z941,Z4652,Z941,Z941⟩,⟨Z1755,(R Z5438 u112 112),Z1755,Z1755⟩,⟨Z2662,Z6286,Z2662,Z2662⟩,⟨Z3527,Z7205,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3848,Z7543,(R u65 Z66 65)⟩,⟨Z1183,(R Z4847 u72 72),Z1183,Z1183⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5665,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2973,Z6558,Z2973,Z2973⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4184 u78 78),(R Z7735 u99 99),(R (R Z299 u72 72) u78 78)⟩,⟨Z1388,(R Z5172 u78 78),Z1388,Z1388⟩,⟨(R u45 Z2300 45),(R Z5868 u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u44 Z3068 44),Z6801,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4399,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1510 29),(R Z5330 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2516 113),(R Z6136 u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3352,Z6986,Z3352,Z3352⟩⟩,⟨⟨Z999,(R Z4698 u112 112),Z999,Z999⟩,⟨Z1822,Z5488,Z1822,Z1822⟩,⟨(R u56 Z2736 56),Z6382,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3575,Z7240,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3884,Z7582,(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),(R Z4886 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z5705,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2995,Z6610,Z2995,Z2995⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4247 u79 79),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1412,(R (R Z5198 u79 79) u84 84),Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z5988,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6826 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4450 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5375 u84 84),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 Z2549 113),Z6194,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3413,Z7085,Z3413,Z3413⟩⟩,⟨⟨(R u93 Z1082 93),Z4730,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,Z5518,Z1860,Z1860⟩,⟨(R Z2784 u120 120),Z6430,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3637,Z7318,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3730,Z7498,(R u65 Z21 65)⟩,⟨Z1134,(R (R Z4796 u72 72) u84 84),Z1134,Z1134⟩,⟨Z1945,(R Z5578 u112 112),Z1945,Z1945⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z6482 u24 24),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R Z167 u12 12),(R (R Z4030 u72 72) u112 112),(R Z7637 u24 24),(R Z167 u12 12)⟩,⟨Z1342,(R (R (R Z5083 u78 78) u84 84) u112 112),Z1342,Z1342⟩,⟨(R u44 Z2193 44),Z5801,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3030,Z6694,Z3030,Z3030⟩⟩,⟨⟨(R u76 Z489 76),(R Z4308 u84 84),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1469 29),(R (R Z5253 u79 79) u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2386 45),Z6052,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3258 u128 128),Z6876,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z906,Z4599,Z906,Z906⟩,⟨Z1729,(R (R Z5409 u84 84) u112 112),Z1729,Z1729⟩,⟨(R u49 Z2590 49),Z6250,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3493,(R Z7128 u99 99),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,Z7523,(R u1 Z38 1)⟩,⟨(R Z1169 u24 24),(R Z4825 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1973,Z5636,Z1973,Z1973⟩,⟨Z2942,Z6524,Z2942,Z2942⟩⟩,⟨⟨Z261,(R Z4150 u78 78),Z7691,Z261⟩,⟨Z1363,(R (R Z5133 u78 78) u112 112),Z1363,Z1363⟩,⟨(R u44 Z2247 44),(R Z5846 u112 112),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3052,Z6756,Z3052,Z3052⟩⟩,⟨⟨(R u76 Z542 76),Z4359,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1494 93),(R Z5300 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2498 49),Z6094,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3318,Z6955,Z3318,Z3318⟩⟩,⟨⟨Z979,Z4668,Z979,Z979⟩,⟨Z1761,(R Z5449 u112 112),Z1761,Z1761⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6355 u24 24),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3533,Z7210,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3856,(R Z7567 u24 24),(R u65 Z70 65)⟩,⟨Z1191,(R Z4862 u72 72),Z1191,Z1191⟩,⟨Z2045,Z5670,Z2045,Z2045⟩,⟨Z2979,(R Z6570 u99 99),Z2979,Z2979⟩⟩,⟨⟨Z308,(R Z4194 u79 79),(R Z7770 u99 99),Z308⟩,⟨Z1396,(R Z5177 u78 78),Z1396,Z1396⟩,⟨(R u45 Z2312 45),Z5956,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u44 Z3072 44),Z6808,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z618,(R Z4403 u112 112),Z618,Z618⟩,⟨(R u93 Z1531 93),(R Z5342 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),Z6154,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3359,Z6990,Z3359,Z3359⟩⟩,⟨⟨Z1009,(R Z4703 u112 112),Z1009,Z1009⟩,⟨(R u44 Z1827 44),(R Z5494 u112 112),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2750 56),(R Z6402 u24 24),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3585,Z7249,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3986 u72 72) u84 84),(R Z7588 u99 99),(R u65 Z117 65)⟩,⟨Z1307,(R Z4891 u72 72),Z1307,Z1307⟩,⟨(R u44 Z2140 44),Z5755,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2999,Z6624,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z408 1),(R Z4254 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1422,(R Z5216 u79 79),Z1422,Z1422⟩,⟨Z2329,(R Z5996 u99 99),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6833,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z830,Z4464,Z830,Z830⟩,⟨(R u96 Z1637 96),(R Z5380 u84 84),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u113 Z2553 113),Z6204,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3427,Z7091,Z3427,Z3427⟩⟩,⟨⟨Z1101,(R (R Z4758 u72 72) u78 78),Z1101,Z1101⟩,⟨(R Z1867 u99 99),(R Z5527 u112 112),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u56 Z2791 56),Z6444,(R u56 Z2791 56),(R u56 Z2791 56)⟩,⟨Z3644,(R (R Z7334 u24 24) u99 99),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R Z7506 u24 24),(R u65 Z25 65)⟩,⟨Z1139,(R Z4801 u72 72),Z1139,Z1139⟩,⟨Z1950,Z5585,Z1950,Z1950⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6494,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z194,(R Z4040 u72 72),(R Z7641 u24 24),Z194⟩,⟨Z1348,(R (R Z5097 u78 78) u112 112),Z1348,Z1348⟩,⟨(R u44 Z2199 44),Z5806,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3034,Z6718,Z3034,Z3034⟩⟩,⟨⟨Z505,Z4314,Z505,Z505⟩,⟨(R u29 Z1477 29),(R Z5274 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6058,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3263,Z6903,Z3263,Z3263⟩⟩,⟨⟨Z927,Z4612,Z927,Z927⟩,⟨Z1735,(R Z5416 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2605 113),(R Z6260 u99 99),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3500,(R Z7141 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R Z7533 u99 99),(R u1 Z42 1)⟩,⟨(R Z1173 u24 24),(R (R Z4833 u72 72) u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2007 103),Z5641,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2958,(R Z6536 u99 99),Z2958,Z2958⟩⟩,⟨⟨Z268,(R Z4167 u78 78),Z7707,Z268⟩,⟨Z1370,(R (R Z5152 u78 78) u112 112),Z1370,Z1370⟩,⟨(R u44 Z2259 44),(R Z5854 u112 112),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u64 (R u44 Z3058 44) 64),(R Z6770 u99 99),(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R Z564 u79 79),Z4367,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1498 93),(R (R Z5305 u79 79) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),Z6114,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3324,Z6961,Z3324,Z3324⟩⟩,⟨⟨(R Z985 u84 84),(R Z4676 u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1787 u39 39),Z5471,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2681,Z6362,Z2681,Z2681⟩,⟨Z3542,Z7216,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R Z7572 u24 24),(R u1 Z89 1)⟩,⟨Z1198,(R Z4867 u72 72),Z1198,Z1198⟩,⟨(R u56 Z2049 56),(R Z5688 u112 112),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2986,(R Z6582 u99 99),Z2986,Z2986⟩⟩,⟨⟨(R Z323 u39 39),(R Z4227 u79 79),Z7835,(R Z323 u39 39)⟩,⟨Z1403,(R Z5182 u78 78),Z1403,Z1403⟩,⟨(R u109 Z2316 109),Z5966,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3093,Z6813,Z3093,Z3093⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4414,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),(R Z5350 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),Z6172,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3385,Z7040,Z3385,Z3385⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4707 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1832 44),(R Z5501 u112 112),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2770,Z6408,Z2770,Z2770⟩,⟨Z3591,(R Z7308 u24 24),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z3998 u72 72),(R Z7599 u99 99),(R Z139 u99 99)⟩,⟨Z1315,(R (R Z4896 u72 72) u112 112),Z1315,Z1315⟩,⟨Z2156,Z5772,Z2156,Z2156⟩,⟨Z3011,Z6660,Z3011,Z3011⟩⟩,⟨⟨(R u65 Z446 65),(R Z4276 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1438 u12 12) u32 32),(R (R Z5230 u79 79) u112 112),(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,⟨(R u45 Z2334 45),Z6010,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3183,(R Z6839 u99 99),Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4492,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5387 u84 84),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u113 Z2557 113),Z6216,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3454,Z7096,Z3454,Z3454⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z4765 u72 72) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1894 u39 39),Z5549,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2813 u39 39),(R Z6454 u24 24),(R Z2813 u39 39),(R Z2813 u39 39)⟩,⟨Z3651,(R Z7362 u99 99),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R Z7489 u24 24),(R u1 Z5 1)⟩,⟨Z1122,(R (R Z4781 u72 72) u79 79),Z1122,Z1122⟩,⟨Z1924,Z5569,Z1924,Z1924⟩,⟨Z2831,(R Z6464 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z154,(R Z4016 u72 72),Z7606,Z154⟩,⟨Z1328,(R (R Z5067 u78 78) u79 79),Z1328,Z1328⟩,⟨(R Z2183 u108 108),(R Z5781 u112 112),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3022,Z6674,Z3022,Z3022⟩⟩,⟨⟨Z465,(R Z4288 u84 84),Z465,Z465⟩,⟨(R u96 (R u76 Z1445 76) 96),(R Z5241 u79 79),(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R u109 Z2360 109),Z6022,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3207 u128 128),(R Z6848 u99 99),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z883,Z4508,Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5400 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),Z6226,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3462,(R Z7107 u24 24),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,Z7514,(R u65 Z30 65)⟩,⟨Z1144,(R Z4810 u72 72),Z1144,Z1144⟩,⟨Z1964,Z5610,Z1964,Z1964⟩,⟨Z2916,Z6504,Z2916,Z2916⟩⟩,⟨⟨(R u65 Z226 65),(R Z4048 u72 72),(R (R Z7657 u24 24) u99 99),(R u65 Z226 65)⟩,⟨Z1355,(R Z5114 u78 78),Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z5815,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3043,Z6737,Z3043,Z3043⟩⟩,⟨⟨Z529,Z4336,Z529,Z529⟩,⟨(R u93 Z1487 93),(R Z5284 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2446 44),Z6078,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u64 Z3270 64),Z6946,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z933 u84 84),Z4649,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1751,Z5434,Z1751,Z1751⟩,⟨(R u56 Z2645 56),Z6280,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3510,Z7202,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,Z7540,(R u65 Z63 65)⟩,⟨Z1180,(R Z4843 u72 72),Z1180,Z1180⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5650,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2967,Z6552,Z2967,Z2967⟩⟩,⟨⟨(R Z296 u72 72),(R Z4179 u78 78),Z7724,(R Z296 u72 72)⟩,⟨Z1382,(R (R Z5160 u78 78) u112 112),Z1382,Z1382⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5862,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u64 (R u44 Z3064 44) 64),(R Z6797 u99 99),(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4394,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1507 29),(R Z5317 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2513 113),Z6126,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3335,Z6982,Z3335,Z3335⟩⟩,⟨⟨Z993,Z4689,Z993,Z993⟩,⟨Z1819,Z5478,Z1819,Z1819⟩,⟨(R u113 Z2714 113),Z6370,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3569,(R (R Z7229 u24 24) u99 99),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,Z7578,(R u1 Z100 1)⟩,⟨(R u29 Z1255 29),(R Z4875 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),(R Z5699 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2991,(R Z6596 u99 99),Z2991,Z2991⟩⟩,⟨⟨Z357,(R (R Z4234 u79 79) u112 112),Z357,Z357⟩,⟨Z1409,(R Z5191 u78 78),Z1409,Z1409⟩,⟨(R u109 Z2321 109),(R Z5982 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z6821 u24 24),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z696,Z4422,Z696,Z696⟩,⟨(R u29 Z1569 29),(R Z5360 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2530 49),(R Z6188 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3397,Z7082,Z3397,Z3397⟩⟩,⟨⟨(R u93 Z1070 93),Z4726,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1838 44),Z5514,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2781 u120 120),Z6420,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3620,Z7314,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,Z7493,(R u1 Z18 1)⟩,⟨Z1128,(R (R Z4789 u72 72) u84 84),Z1128,Z1128⟩,⟨Z1937,Z5574,Z1937,Z1937⟩,⟨(R u56 Z2841 56),(R Z6476 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z164,(R Z4027 u72 72),(R Z7633 u24 24),Z164⟩,⟨Z1335,(R (R Z5076 u78 78) u84 84),Z1335,Z1335⟩,⟨Z2187,Z5788,Z2187,Z2187⟩,⟨Z3026,Z6682,Z3026,Z3026⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4295 u84 84) u112 112),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u96 Z1452 96),(R Z5246 u79 79),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2382,Z6036,Z2382,Z2382⟩,⟨(R u64 Z3216 64),Z6860,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z900,Z4580,Z900,Z900⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5405 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),Z6244,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3467,(R Z7119 u99 99),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3797,Z7519,Z35⟩,⟨Z1148,(R (R Z4821 u72 72) u112 112),Z1148,Z1148⟩,⟨Z1970,Z5622,Z1970,Z1970⟩,⟨(R u113 Z2933 113),Z6516,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z249,(R Z4136 u78 78),(R Z7675 u24 24),Z249⟩,⟨Z1359,(R (R Z5122 u78 78) u112 112),Z1359,Z1359⟩,⟨(R u44 Z2243 44),Z5842,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3047,(R Z6752 u24 24),Z3047,Z3047⟩⟩,⟨⟨(R Z536 u12 12),(R Z4350 u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1491 93),(R Z5296 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2492 49),Z6086,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z6951,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨Z959,(R Z4656 u112 112),Z959,Z959⟩,⟨Z1756,Z5440,Z1756,Z1756⟩,⟨Z2668,Z6288,Z2668,Z2668⟩,⟨Z3528,(R Z7206 u99 99),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3852,Z7544,(R u65 Z67 65)⟩,⟨Z1184,(R Z4848 u72 72),Z1184,Z1184⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5666,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2975,Z6560,Z2975,Z2975⟩⟩,⟨⟨Z300,(R Z4187 u78 78),Z7742,Z300⟩,⟨Z1391,(R (R Z5173 u78 78) u112 112),Z1391,Z1391⟩,⟨(R u45 Z2303 45),Z5872,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6803,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R u76 Z605 76),Z4400,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z5335 u84 84) u112 112),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2517 113),Z6146,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3353,Z6987,Z3353,Z3353⟩⟩,⟨⟨Z1003,(R Z4700 u112 112),Z1003,Z1003⟩,⟨(R u44 Z1823 44),(R Z5489 u112 112),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2742,Z6386,Z2742,Z2742⟩,⟨Z3577,Z7242,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,Z7583,(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),(R Z4887 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z5706,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2996,Z6612,Z2996,Z2996⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4248 u79 79),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1413,(R (R (R Z5203 u79 79) u84 84) u112 112),Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z5990,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6829,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4452 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),(R Z5376 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),Z6196,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3417,(R Z7086 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R u93 Z1083 93),Z4731,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1863,Z5519,Z1863,Z1863⟩,⟨Z2785,Z6432,Z2785,Z2785⟩,⟨Z3639,(R Z7320 u24 24),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3732,(R Z7501 u24 24),(R u65 Z22 65)⟩,⟨Z1135,(R (R Z4797 u72 72) u84 84),Z1135,Z1135⟩,⟨Z1946,(R Z5579 u112 112),Z1946,Z1946⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z6484 u24 24),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4031 u72 72) u112 112),(R Z7638 u24 24),(R u76 Z176 76)⟩,⟨Z1343,(R (R Z5085 u78 78) u84 84),Z1343,Z1343⟩,⟨(R u44 Z2196 44),(R Z5802 u112 112),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3031,Z6696,Z3031,Z3031⟩⟩,⟨⟨(R u76 Z499 76),(R Z4309 u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1470 29),(R Z5255 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2394 45),(R Z6054 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3259 u128 128),Z6887,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z907,Z4600,Z907,Z907⟩,⟨Z1730,(R (R Z5410 u84 84) u112 112),Z1730,Z1730⟩,⟨(R u49 Z2591 49),Z6252,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3495,(R Z7137 u99 99),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,Z7525,(R u1 Z39 1)⟩,⟨(R Z1170 u24 24),(R Z4828 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1974,Z5637,Z1974,Z1974⟩,⟨Z2946,Z6526,Z2946,Z2946⟩⟩,⟨⟨Z262,(R Z4163 u78 78),Z7692,Z262⟩,⟨Z1366,(R Z5137 u78 78),Z1366,Z1366⟩,⟨(R u44 Z2248 44),Z5850,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u64 Z3053 64),Z6761,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u76 Z546 76),Z4362,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1495 93),(R Z5301 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2505 49),Z6102,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,Z6957,Z3319,Z3319⟩⟩,⟨⟨Z980,Z4671,Z980,Z980⟩,⟨Z1762,Z5453,Z1762,Z1762⟩,⟨(R Z2678 u84 84),(R Z6356 u24 24),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3536,Z7212,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R Z7568 u24 24),(R u65 Z71 65)⟩,⟨Z1193,(R (R Z4863 u72 72) u112 112),Z1193,Z1193⟩,⟨(R u56 Z2046 56),Z5671,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2983,(R Z6572 u99 99),Z2983,Z2983⟩⟩,⟨⟨Z314,(R Z4198 u79 79),(R Z7772 u99 99),Z314⟩,⟨Z1400,(R (R Z5178 u78 78) u112 112),Z1400,Z1400⟩,⟨(R u109 Z2313 109),Z5958,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3080,(R Z6809 u99 99),Z3080,Z3080⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4404 u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),(R Z5343 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,Z6156,Z2522,Z2522⟩,⟨Z3373,(R Z7006 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R Z1011 u24 24),(R Z4704 u112 112),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1828,Z5497,Z1828,Z1828⟩,⟨Z2759,(R Z6404 u24 24),Z2759,Z2759⟩,⟨Z3586,Z7269,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3987 u72 72) u84 84),Z7591,(R u65 Z125 65)⟩,⟨Z1309,(R Z4892 u72 72),Z1309,Z1309⟩,⟨(R u44 Z2150 44),(R Z5756 u112 112),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3000,Z6654,Z3000,Z3000⟩⟩,⟨⟨(R u65 Z434 65),(R Z4258 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1428,(R (R Z5217 u79 79) u112 112),Z1428,Z1428⟩,⟨(R u45 Z2330 45),Z6000,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6834,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4466,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5381 u84 84),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u113 Z2554 113),Z6210,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3430,Z7092,Z3430,Z3430⟩⟩,⟨⟨Z1102,(R (R Z4761 u72 72) u78 78),Z1102,Z1102⟩,⟨(R (R Z1868 u99 99) u108 108),Z5529,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u56 Z2792 56),(R Z6449 u24 24),(R u56 Z2792 56),(R u56 Z2792 56)⟩,⟨Z3645,(R Z7335 u24 24),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R Z7507 u24 24),(R u65 Z26 65)⟩,⟨Z1140,(R Z4803 u72 72),Z1140,Z1140⟩,⟨Z1957,Z5586,Z1957,Z1957⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6496,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4042 u72 72),(R (R Z7643 u24 24) u99 99),(R u1 Z195 1)⟩,⟨Z1349,(R Z5099 u78 78),Z1349,Z1349⟩,⟨Z2209,(R Z5808 u112 112),Z2209,Z2209⟩,⟨Z3035,(R Z6719 u24 24),Z3035,Z3035⟩⟩,⟨⟨(R Z510 u78 78),Z4318,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1483 29),(R Z5275 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2420 109),Z6060,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3265 64),(R Z6905 u24 24),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z928,Z4614,Z928,Z928⟩,⟨Z1736,(R Z5417 u84 84),Z1736,Z1736⟩,⟨(R u113 Z2612 113),Z6270,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3503,(R Z7143 u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R Z7534 u99 99),(R u1 Z43 1)⟩,⟨Z1175,(R Z4835 u72 72),Z1175,Z1175⟩,⟨(R u103 Z2011 103),Z5642,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2959,Z6540,Z2959,Z2959⟩⟩,⟨⟨Z283,(R Z4168 u78 78),Z7709,Z283⟩,⟨Z1374,(R Z5155 u78 78),Z1374,Z1374⟩,⟨(R u44 Z2263 44),(R Z5855 u112 112),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u44 Z3060 44),Z6793,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4368,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1499 93),(R (R Z5306 u79 79) u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2509 113),Z6115,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3325,Z6968,Z3325,Z3325⟩⟩,⟨⟨(R Z986 u84 84),Z4683,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1788 u39 39),Z5472,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2682 49),(R Z6365 u99 99),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3563,(R Z7218 u99 99),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R Z7573 u24 24),(R u1 Z90 1)⟩,⟨Z1200,(R Z4869 u72 72),Z1200,Z1200⟩,⟨(R u56 Z2050 56),Z5691,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2987,(R Z6584 u99 99),Z2987,Z2987⟩⟩,⟨⟨(R u103 Z342 103),(R Z4228 u79 79),Z7844,(R u103 Z342 103)⟩,⟨Z1404,(R (R Z5184 u78 78) u112 112),Z1404,Z1404⟩,⟨(R u109 Z2317 109),Z5968,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6815,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4415,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5351 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2526 49),Z6178,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3392,Z7042,Z3392,Z3392⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4708 u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u44 Z1833 44),(R Z5502 u112 112),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2777,Z6410,Z2777,Z2777⟩,⟨Z3593,Z7309,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z141,(R Z4002 u72 72),(R Z7600 u99 99),Z141⟩,⟨Z1321,(R (R Z4897 u72 72) u112 112),Z1321,Z1321⟩,⟨Z2161,Z5773,Z2161,Z2161⟩,⟨Z3012,Z6662,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z447 65),(R Z4277 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1439 u12 12) u32 32),(R Z5232 u79 79),(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R u45 Z2335 45),Z6012,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3201,Z6840,Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4494 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5388 u84 84),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u113 Z2558 113),Z6218,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3455,Z7097,Z3455,Z3455⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z4766 u72 72) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5550,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2827 103),(R Z6456 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3661,(R Z7364 u99 99),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3691,Z7490,(R u1 Z9 1)⟩,⟨Z1124,(R (R Z4782 u72 72) u79 79),Z1124,Z1124⟩,⟨Z1925,Z5570,Z1925,Z1925⟩,⟨(R u103 Z2832 103),(R Z6470 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z160,(R Z4022 u72 72),Z7609,Z160⟩,⟨Z1329,(R (R (R Z5068 u78 78) u79 79) u112 112),Z1329,Z1329⟩,⟨(R Z2184 u108 108),(R Z5782 u112 112),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3023,Z6676,Z3023,Z3023⟩⟩,⟨⟨Z466,(R Z4292 u84 84),Z466,Z466⟩,⟨(R u96 Z1446 96),(R (R Z5242 u79 79) u112 112),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u109 Z2361 109),Z6024,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3208 u128 128),(R Z6850 u99 99),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z894,Z4510,Z894,Z894⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5401 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),Z6228,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3463,(R (R Z7109 u24 24) u99 99),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,Z7516,(R u65 Z31 65)⟩,⟨Z1145,(R Z4812 u72 72),Z1145,Z1145⟩,⟨Z1966,Z5615,Z1966,Z1966⟩,⟨(R u113 Z2921 113),Z6510,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4126 u78 78) u84 84),(R (R Z7658 u24 24) u99 99),(R u65 Z232 65)⟩,⟨Z1356,(R Z5118 u78 78),Z1356,Z1356⟩,⟨(R (R Z2239 u99 99) u108 108),Z5816,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3044,Z6742,Z3044,Z3044⟩⟩,⟨⟨Z531,Z4342,Z531,Z531⟩,⟨(R u93 Z1488 93),(R Z5292 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u64 (R u44 Z2447 44) 64),Z6080,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R Z6947 u24 24),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨Z934,Z4650,Z934,Z934⟩,⟨Z1753,Z5436,Z1753,Z1753⟩,⟨(R u56 Z2646 56),Z6282,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3512,(R Z7203 u24 24),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3843,Z7541,(R u65 Z64 65)⟩,⟨Z1181,(R (R Z4844 u72 72) u112 112),Z1181,Z1181⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5651,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2970,Z6554,Z2970,Z2970⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4180 u78 78),Z7725,(R (R Z297 u72 72) u78 78)⟩,⟨Z1383,(R Z5162 u78 78),Z1383,Z1383⟩,⟨(R u45 Z2297 45),(R Z5866 u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u44 Z3066 44),Z6798,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u76 Z599 76),Z4395,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1508 29),(R (R Z5322 u84 84) u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2514 113),Z6130,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3337,(R Z6983 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z997,Z4691,Z997,Z997⟩,⟨(R u44 Z1820 44),Z5479,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2731,Z6372,Z2731,Z2731⟩,⟨Z3572,(R Z7230 u24 24),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,(R Z7579 u99 99),(R u1 Z101 1)⟩,⟨(R u93 Z1281 93),(R Z4883 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),(R Z5700 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2993,Z6606,Z2993,Z2993⟩⟩,⟨⟨Z360,(R (R Z4236 u79 79) u112 112),Z360,Z360⟩,⟨Z1410,(R Z5192 u78 78),Z1410,Z1410⟩,⟨(R u109 Z2322 109),(R Z5984 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z6823 u24 24),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z741,Z4444,Z741,Z741⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5362 u84 84),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u49 Z2531 49),Z6190,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3399,(R Z7083 u24 24),Z3399,Z3399⟩⟩,⟨⟨(R u93 Z1076 93),Z4727,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1856,Z5515,Z1856,Z1856⟩,⟨(R Z2782 u120 120),Z6426,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3632,Z7315,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,Z7495,(R u65 Z19 65)⟩,⟨Z1132,(R (R Z4792 u72 72) u84 84),Z1132,Z1132⟩,⟨Z1940,Z5575,Z1940,Z1940⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z6478 u24 24),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R Z165 u12 12),(R Z4028 u72 72),(R (R Z7634 u24 24) u99 99),(R Z165 u12 12)⟩,⟨Z1337,(R (R Z5079 u78 78) u84 84),Z1337,Z1337⟩,⟨(R Z2188 u108 108),(R Z5797 u112 112),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3028,Z6684,Z3028,Z3028⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4296 u84 84) u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1455 76),(R Z5248 u79 79),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2383 45),Z6046,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3237,Z6869,Z3237,Z3237⟩⟩,⟨⟨Z901,Z4588,Z901,Z901⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5406 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),(R Z6246 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3488,Z7122,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,Z7520,(R u1 Z36 1)⟩,⟨Z1164,(R Z4823 u72 72),Z1164,Z1164⟩,⟨Z1971,Z5624,Z1971,Z1971⟩,⟨(R u113 Z2934 113),Z6518,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z255,(R Z4138 u78 78),(R Z7680 u24 24),Z255⟩,⟨Z1360,(R Z5124 u78 78),Z1360,Z1360⟩,⟨(R u44 Z2244 44),(R Z5844 u112 112),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3049,Z6753,Z3049,Z3049⟩⟩,⟨⟨(R Z537 u12 12),(R Z4352 u112 112),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1492 93),(R Z5297 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2493 49),Z6090,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z6953,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨Z960,Z4663,Z960,Z960⟩,⟨Z1759,Z5441,Z1759,Z1759⟩,⟨(R Z2675 u120 120),Z6350,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3530,Z7207,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,Z7558,(R u65 Z68 65)⟩,⟨Z1186,(R Z4859 u72 72),Z1186,Z1186⟩,⟨Z2030,(R Z5667 u112 112),Z2030,Z2030⟩,⟨Z2976,Z6562,Z2976,Z2976⟩⟩,⟨⟨Z302,(R Z4188 u78 78),Z7745,Z302⟩,⟨Z1394,(R Z5175 u78 78),Z1394,Z1394⟩,⟨(R u45 Z2304 45),Z5935,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3070 64),(R Z6806 u24 24),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4401 u112 112),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R Z5337 u84 84),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2518 113),Z6148,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3355,Z6988,Z3355,Z3355⟩⟩,⟨⟨Z1004,(R Z4701 u112 112),Z1004,Z1004⟩,⟨Z1825,Z5492,Z1825,Z1825⟩,⟨(R u56 Z2748 56),Z6390,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3581,Z7243,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3911 u84 84),Z7584,(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),(R Z4888 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z5707,Z2133,Z2133⟩,⟨Z2997,Z6616,Z2997,Z2997⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4251 u79 79),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1415,(R (R Z5205 u79 79) u84 84),Z1415,Z1415⟩,⟨(R u109 Z2326 109),Z5992,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6830 u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4459,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1592 93),(R (R Z5377 u84 84) u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2551 113),(R Z6198 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3418,Z7087,Z3418,Z3418⟩⟩,⟨⟨Z1091,Z4732,Z1091,Z1091⟩,⟨(R (R Z1865 u99 99) u108 108),Z5520,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R Z2786 u120 120),Z6438,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3641,(R Z7323 u99 99),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R (R Z7503 u24 24) u99 99),(R u65 Z23 65)⟩,⟨Z1137,(R (R Z4798 u72 72) u84 84),Z1137,Z1137⟩,⟨Z1947,(R Z5580 u112 112),Z1947,Z1947⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z6486 u24 24),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4032 u72 72) u112 112),(R Z7639 u24 24),(R u76 Z182 76)⟩,⟨Z1344,(R (R Z5087 u78 78) u84 84),Z1344,Z1344⟩,⟨(R u44 Z2197 44),Z5804,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3032,Z6704,Z3032,Z3032⟩⟩,⟨⟨(R u76 Z500 76),(R Z4310 u84 84),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1473 29),(R Z5271 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2395 45),(R Z6056 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3260 u128 128),(R Z6889 u24 24),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z908,(R Z4604 u112 112),Z908,Z908⟩,⟨Z1733,(R (R Z5411 u84 84) u112 112),Z1733,Z1733⟩,⟨(R u113 Z2602 113),Z6254,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3496,(R Z7139 u99 99),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3821,Z7526,(R u1 Z40 1)⟩,⟨(R Z1171 u24 24),(R Z4829 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1975,(R Z5638 u112 112),Z1975,Z1975⟩,⟨Z2952,Z6528,Z2952,Z2952⟩⟩,⟨⟨Z263,(R Z4164 u78 78),(R Z7697 u99 99),Z263⟩,⟨Z1368,(R Z5150 u78 78),Z1368,Z1368⟩,⟨(R u44 Z2253 44),Z5851,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u44 Z3055 44),Z6766,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u76 Z547 76),Z4363,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1496 93),(R Z5302 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),Z6108,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3320,(R Z6959 u24 24),Z3320,Z3320⟩⟩,⟨⟨(R Z983 u84 84),Z4672,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1763,Z5466,Z1763,Z1763⟩,⟨(R (R Z2679 u84 84) u120 120),Z6358,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3538,Z7213,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z87,Z3866,(R (R Z7569 u24 24) u99 99),Z87⟩,⟨Z1195,(R Z4865 u72 72),Z1195,Z1195⟩,⟨(R u56 Z2047 56),(R Z5675 u112 112),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2984,(R Z6578 u99 99),Z2984,Z2984⟩⟩,⟨⟨Z317,(R Z4202 u79 79),(R Z7789 u99 99),Z317⟩,⟨Z1401,(R Z5180 u78 78),Z1401,Z1401⟩,⟨(R u109 Z2314 109),Z5962,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3082,Z6810,Z3082,Z3082⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4410,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1535 93),(R Z5345 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),Z6158,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3382,Z7029,Z3382,Z3382⟩⟩,⟨⟨(R Z1012 u24 24),(R Z4705 u112 112),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u44 Z1829 44),Z5498,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2768,Z6405,Z2768,Z2768⟩,⟨Z3587,Z7285,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3990 u72 72),Z7594,(R u65 Z126 65)⟩,⟨Z1310,(R Z4893 u72 72),Z1310,Z1310⟩,⟨(R u44 Z2151 44),Z5768,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3006,Z6656,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z440 65),(R Z4260 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1436 u12 12) u32 32),(R Z5219 u79 79),(R (R Z1436 u12 12) u32 32),(R (R Z1436 u12 12) u32 32)⟩,⟨(R u45 Z2332 45),Z6006,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,Z6835,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4467,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5383 u84 84),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u113 Z2555 113),Z6212,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3451,Z7093,Z3451,Z3451⟩⟩,⟨⟨Z1113,(R (R Z4762 u72 72) u78 78),Z1113,Z1113⟩,⟨(R (R Z1869 u99 99) u108 108),Z5545,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u56 Z2794 56),(R Z6450 u24 24),(R u56 Z2794 56),(R u56 Z2794 56)⟩,⟨Z3647,(R Z7341 u24 24),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R Z7510 u24 24),(R u65 Z27 65)⟩,⟨Z1141,(R Z4806 u72 72),Z1141,Z1141⟩,⟨Z1961,Z5591,Z1961,Z1961⟩,⟨(R u56 (R Z2863 u24 24) 56),(R Z6498 u99 99),(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4043 u72 72),(R (R Z7652 u24 24) u99 99),(R u1 Z201 1)⟩,⟨Z1352,(R Z5101 u78 78),Z1352,Z1352⟩,⟨Z2231,(R Z5809 u112 112),Z2231,Z2231⟩,⟨Z3037,Z6720,Z3037,Z3037⟩⟩,⟨⟨Z512,Z4322,Z512,Z512⟩,⟨(R u93 Z1484 93),(R Z5279 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6062,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z6906,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨(R Z930 u84 84),Z4616,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1737,(R Z5426 u112 112),Z1737,Z1737⟩,⟨(R u113 Z2614 113),Z6272,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3505,Z7165,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R Z7535 u99 99),(R u1 Z44 1)⟩,⟨Z1177,(R Z4836 u72 72),Z1177,Z1177⟩,⟨(R u103 Z2012 103),(R Z5644 u112 112),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2962,Z6546,Z2962,Z2962⟩⟩,⟨⟨Z292,(R (R Z4170 u78 78) u112 112),Z7718,Z292⟩,⟨Z1375,(R Z5156 u78 78),Z1375,Z1375⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5856 u112 112),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3061,(R Z6794 u24 24),Z3061,Z3061⟩⟩,⟨⟨(R u76 Z593 76),Z4370,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1500,(R Z5310 u79 79),Z1500,Z1500⟩,⟨(R u113 Z2510 113),Z6118,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3326,(R Z6971 u24 24),Z3326,Z3326⟩⟩,⟨⟨Z988,Z4685,Z988,Z988⟩,⟨Z1789,Z5474,Z1789,Z1789⟩,⟨(R u49 Z2693 49),(R Z6366 u99 99),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3564,Z7219,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R Z7574 u24 24),(R u1 Z91 1)⟩,⟨(R u96 Z1229 96),(R Z4870 u72 72),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2052 u39 39),(R Z5693 u112 112),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2988,(R Z6586 u99 99),Z2988,Z2988⟩⟩,⟨⟨(R u103 Z345 103),(R Z4229 u79 79),Z7846,(R u103 Z345 103)⟩,⟨Z1406,(R (R Z5185 u78 78) u112 112),Z1406,Z1406⟩,⟨(R u109 Z2318 109),Z5974,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3100 u128 128),(R Z6818 u24 24),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4418,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5353 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2527 49),Z6182,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3393,(R Z7044 u99 99),Z3393,Z3393⟩⟩,⟨⟨(R u29 Z1056 29),Z4722,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1834,Z5506,Z1834,Z1834⟩,⟨Z2778,Z6412,Z2778,Z2778⟩,⟨Z3594,Z7310,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z147,(R Z4009 u72 72),(R Z7601 u99 99),Z147⟩,⟨Z1322,(R Z4901 u72 72),Z1322,Z1322⟩,⟨Z2170,Z5776,Z2170,Z2170⟩,⟨Z3016,Z6664,Z3016,Z3016⟩⟩,⟨⟨(R u65 Z452 65),(R Z4278 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1440 96),(R Z5234 u79 79),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2336 45),Z6014,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3202,Z6842,Z3202,Z3202⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4496 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5389 u84 84),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2574,Z6220,Z2574,Z2574⟩,⟨Z3456,(R Z7098 u99 99),Z3456,Z3456⟩⟩,⟨⟨(R Z1118 u24 24),(R (R Z4767 u72 72) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z1906 109),(R Z5554 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2828,(R (R Z6458 u24 24) u99 99),Z2828,Z2828⟩,⟨Z3672,(R Z7366 u99 99),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32493 ok32493)
