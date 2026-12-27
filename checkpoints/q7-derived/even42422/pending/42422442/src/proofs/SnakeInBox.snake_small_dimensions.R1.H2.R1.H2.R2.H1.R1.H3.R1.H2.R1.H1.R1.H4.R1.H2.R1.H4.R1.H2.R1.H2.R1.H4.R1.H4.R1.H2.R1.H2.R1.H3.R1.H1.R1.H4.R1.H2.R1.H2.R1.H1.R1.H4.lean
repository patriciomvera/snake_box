import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s36812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112155286855710) (lf 140750776483888) (lf 57349)) (node (lf 96218744414351) (lf 117659958689822) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510288983) (lf 1130480481410842632) (lf 6510288983) (lf 6510288983)) (node (lf 1103514964915290292) (lf 140751985139800) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 11342520453) (lf 12215287971) (lf 1108015258624950352) (lf 11342520453)) (node (lf 1466523) (lf 1135017068535447624) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348696) (lf 1130494775464869902) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9408965512754617893054) (lf 8781541966586139164680) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5838659591) (lf 1144046259834699888) (lf 5838659591) (lf 5838659591)) (node (lf 57730333745223) (lf 9372026947921477763116) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584161893) (lf 1130537656955863062) (lf 7584161893) (lf 7584161893)) (node (lf 3277107) (lf 1044913185855406094) (lf 3277107) (lf 3277107))) (node (node (lf 1324083581831888902) (lf 1144024264971190300) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 62127843418185) (lf 1135024765922148438) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735143) (lf 134150821412912) (lf 8523735143) (lf 8523735143)) (node (lf 3244397) (lf 8781623039076013375510) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1597579) (lf 109964250382408) (lf 108857020432452) (lf 1597579)) (node (lf 1466419) (lf 116554675683358) (lf 1466419) (lf 1466419)) (node (lf 761931) (lf 137997836746760) (lf 761931) (lf 761931)) (node (lf 1144050111280365750) (lf 140753327317100) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 42334217805837) (lf 139650057355299) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564735) (lf 138549740404832) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 1130537656418992142) (lf 1892547) (lf 1892547)) (node (lf 3482023) (lf 738667310071709708) (lf 3482023) (lf 3482023))) (node (node (lf 5972860937) (lf 12080971804) (lf 5972860937) (lf 5972860937)) (node (lf 128107668906183) (lf 1135007173333450798) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925227) (lf 972867689868099620) (lf 1925227) (lf 1925227)) (node (lf 3457353) (lf 8707538824106122330132) (lf 3457353) (lf 3457353))) (node (node (lf 8486285992611741450374) (lf 139646433230876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327135158293) (lf 1135019268498227276) (lf 64327135158293) (lf 64327135158293)) (node (lf 1974385) (lf 130852286480452) (lf 1974385) (lf 1974385)) (node (lf 3416479) (lf 972867685371641892) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 783720904101576748) (lf 1062968266563715140) (lf 10000343173)) (node (lf 1098977826827436180) (lf 900814494748966956) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1663131) (lf 698139315498287116) (lf 1663131) (lf 1663131)) (node (lf 2056315) (lf 5534689829625983565832) (lf 2056315) (lf 2056315))) (node (node (lf 11745222795) (lf 963880284506996808) (lf 11745222795) (lf 11745222795)) (node (lf 614467) (lf 954862088592457772) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 85222083919892) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 8707836057283482812428) (lf 3375389) (lf 3375389))) (node (node (lf 10551960982613777399830) (lf 1080958476085461020) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1679437) (lf 8855401021365870575662) (lf 1679437) (lf 1679437)) (node (lf 68726792429645) (lf 891803996086911014) (lf 68726792429645) (lf 68726792429645)) (node (lf 3391829) (lf 1071938082557263892) (lf 3391829) (lf 3391829))) (node (node (lf 11745468587) (lf 783720896249823262) (lf 11745468587) (lf 11745468587)) (node (lf 1098999269653364884) (lf 8855355999663247949896) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419363565) (lf 1130533262130511942) (lf 141303419363565) (lf 141303419363565)) (node (lf 94568939094044) (lf 140748494864420) (lf 94568939094044) (lf 94568939094044)))) (node (node (node (lf 4765048839) (lf 1135014320024813612) (lf 8707908146763358076998) (lf 4765048839)) (node (lf 1007677) (lf 116560313516116) (lf 1007677) (lf 1007677)) (node (lf 138553297895628) (lf 1130522263121756172) (lf 138553297895628) (lf 138553297895628)) (node (lf 141304224719069) (lf 74771354484744) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946329107) (lf 1144026468625399884) (lf 1946329107) (lf 1946329107)) (node (lf 127008023060679) (lf 9371846803936382615596) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 747682760361295894) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 7305649321597894688782) (lf 3162407) (lf 3162407))) (node (node (lf 99517413531813) (lf 12080381980) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436432455) (lf 109963243159624) (lf 5436432455) (lf 5436432455)) (node (lf 132507057627309) (lf 140748629696550) (lf 132507057627309) (lf 132507057627309)) (node (lf 3408225) (lf 1044917583901753366) (lf 3408225) (lf 3408225))) (node (node (lf 130304812884133) (lf 95663954444318) (lf 130304812884133) (lf 130304812884133)) (node (lf 122610110881943) (lf 963886874932985940) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056519836713138) (lf 129752774836304) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 13087014940) (lf 1044926379995037734) (lf 13087014940) (lf 13087014940))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087014942) (lf 130849266335792) (lf 77978150488493595035746308)) (node (lf 855780147877691534) (lf 139650191573022) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510288981) (lf 698140414741495816) (lf 6510288981) (lf 6510288981)) (node (lf 8523800679) (lf 1130533264412213352) (lf 8523800679) (lf 8523800679))) (node (node (lf 900812293645844612) (lf 116560312827939) (lf 140753461166160) (lf 900812293645844612)) (node (lf 2056347) (lf 112161461108812) (lf 2056347) (lf 2056347)) (node (lf 843877) (lf 137998239301646) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 1044909887320621064) (lf 17249050865) (lf 17249050865))) (node (node (lf 100065692762246) (lf 95660598870044) (lf 100065692762246) (lf 100065692762246)) (node (lf 57729796874309) (lf 954862088726675502) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404841) (lf 140754333909014) (lf 132506789404841) (lf 132506789404841)) (node (lf 3350935) (lf 8560181040999756775438) (lf 3350935) (lf 3350935))) (node (node (lf 100617059377319) (lf 1144026463994478620) (lf 100617059377319) (lf 100617059377319)) (node (lf 5839167571) (lf 139650057355360) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 17181138992) (lf 132507192090799) (lf 132507192090799)) (node (lf 3375473) (lf 9003056025554968707094) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1089541) (lf 116561320149076) (lf 1071965570347876420) (lf 1089541)) (node (lf 16308936883) (lf 1080981565829988382) (lf 16308936883) (lf 16308936883)) (node (lf 1810643) (lf 1130531058946473992) (lf 1810643) (lf 1810643)) (node (lf 9372058511608756486326) (lf 1108016360619688046) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 11610988677) (lf 109964250497096) (lf 11610988677) (lf 11610988677)) (node (lf 1564855) (lf 810743601981407276) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 140754333843470) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 891789696731480076) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 117659019165724) (lf 1269787) (lf 1269787)) (node (lf 127557845983430) (lf 8855337970971087274030) (lf 127557845983430) (lf 127557845983430)) (node (lf 15906726059) (lf 1062939682415673380) (lf 15906726059) (lf 15906726059)) (node (lf 3359055) (lf 738671708118220820) (lf 3359055) (lf 3359055))) (node (node (lf 128104447402149) (lf 94569274638366) (lf 128104447402149) (lf 128104447402149)) (node (lf 64327135043605) (lf 1135023666544738388) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 138005219033156) (lf 62129856913489) (lf 62129856913489)) (node (lf 3539325) (lf 8560181053094384680996) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074183301) (lf 107214464712748) (lf 140753326932036) (lf 11074183301)) (node (lf 135801968418983) (lf 1080958479844114476) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321741) (lf 1130493675819008012) (lf 6510321741) (lf 6510321741)) (node (lf 1007723) (lf 9002677715489687502856) (lf 1007723) (lf 1007723))) (node (node (lf 1171597) (lf 1080973874818842696) (lf 1171597) (lf 1171597)) (node (lf 1728707) (lf 1135006073687605292) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1044920335634071572) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 666610815545278478) (lf 3522845) (lf 3522845))) (node (node (lf 319523) (lf 100067235446812) (lf 319523) (lf 319523)) (node (lf 44535388872717) (lf 1135002771931267118) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 972868789379727398) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3408215) (lf 1153040261795479572) (lf 3408215) (lf 3408215))) (node (node (lf 15772016811) (lf 918828887084204062) (lf 15772016811) (lf 15772016811)) (node (lf 48934106488855) (lf 9372026963314640552008) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507124990184) (lf 1130537660177088582) (lf 132507124990184) (lf 132507124990184)) (node (lf 12079882268) (lf 9076861023945032040484) (lf 12079882268) (lf 12079882268)))) (node (node (node (lf 13355786375) (lf 100067235446819) (lf 1044953867785797712) (lf 13355786375)) (node (lf 417835) (lf 109963377967176) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 1130533258238197772) (lf 8523620447) (lf 8523620447)) (node (lf 9335178535360133824700) (lf 1044909887320358920) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 117110136283283) (lf 1135023667417153620) (lf 117110136283283) (lf 117110136283283)) (node (lf 963880284776317062) (lf 9298077842039919706156) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927463) (lf 137998776172566) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 8707601871202370748430) (lf 3309863) (lf 3309863))) (node (node (lf 125906229469349) (lf 109963377180700) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449747471) (lf 963882482523619404) (lf 7449747471) (lf 7449747471)) (node (lf 139104127393965) (lf 108862053597232) (lf 139104127393965) (lf 139104127393965)) (node (lf 3514795) (lf 140747555078166) (lf 3514795) (lf 3514795))) (node (node (lf 1062944631225090188) (lf 12215287838) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804116066455) (lf 1144031961552781398) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566565) (lf 134150821412944) (lf 8389566565) (lf 8389566565)) (node (lf 138551552344092) (lf 8781623047872106397734) (lf 138551552344092) (lf 138551552344092))))) (node (node (node (node (lf 1335429) (lf 139646432993310) (lf 1108004263508508720) (lf 1335429)) (node (lf 1071961176664227982) (lf 1144024264971190302) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 729161) (lf 1130494775062216712) (lf 729161) (lf 729161)) (node (lf 140204310421719) (lf 1108013062084804712) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 13624254603) (lf 12080381987) (lf 9076861052532334362712) (lf 13624254603)) (node (lf 8389107757) (lf 116559507619924) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 137998239399950) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 1107960283043332104) (lf 3195139) (lf 3195139))) (node (node (lf 117659959222406) (lf 116553869934620) (lf 117659959222406) (lf 117659959222406)) (node (lf 57729259970569) (lf 1135006073821823022) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 90170355908644) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227973) (lf 1071934784022380558) (lf 3227973) (lf 3227973))) (node (node (lf 127005875314855) (lf 1135023662652096540) (lf 127005875314855) (lf 127005875314855)) (node (lf 16309199059) (lf 963880283634581576) (lf 16309199059) (lf 16309199059)) (node (lf 140203773485231) (lf 10402529348) (lf 140203773485231) (lf 140203773485231)) (node (lf 3252619) (lf 7305658340891777351716) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 13087604832) (lf 118753162035268) (lf 4630585349)) (node (lf 99517816152213) (lf 138546787385374) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827027) (lf 1130534357481406472) (lf 1827027) (lf 1827027)) (node (lf 7986815065) (lf 140753864188020) (lf 7986815065) (lf 7986815065))) (node (node (lf 918828891447050372) (lf 13087719520) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 17114325175) (lf 7895990184446622285868) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 747682760227078164) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 891789697402585100) (lf 3326217) (lf 3326217))) (node (node (lf 1269899) (lf 139649252048924) (lf 1269899) (lf 1269899)) (node (lf 1044953874296258696) (lf 918829987938271278) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9224444023324234301610) (lf 1098968479434702884) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178833) (lf 1098959680723877908) (lf 3178833) (lf 3178833))) (node (node (lf 127554691580068) (lf 109962437656606) (lf 127554691580068) (lf 127554691580068)) (node (lf 134704738771155) (lf 1135024766056366166) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129722695729) (lf 17181925444) (lf 62129722695729) (lf 62129722695729)) (node (lf 3473791) (lf 9076689887159191650340) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1543577607) (lf 954870334929666092) (lf 1062958370958999622) (lf 1543577607)) (node (lf 135801968320663) (lf 900815594260594734) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369941) (lf 137998104920076) (lf 8389369941) (lf 8389369941)) (node (lf 2056427) (lf 7969669054559328321544) (lf 2056427) (lf 2056427))) (node (node (lf 1204243) (lf 1144024269602144328) (lf 1204243) (lf 1204243)) (node (lf 97926681079912863791333380) (lf 963870387358842924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 1071941933398343700) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 6124994650483552600078) (lf 3473695) (lf 3473695))) (node (node (lf 1368227) (lf 963865983540641820) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947084) (lf 9372080992216517935150) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 1062940781927301158) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359067) (lf 738672807629848598) (lf 3359067) (lf 3359067))) (node (node (lf 59926403964941) (lf 1080958476085461022) (lf 59926403964941) (lf 59926403964941)) (node (lf 65426780905495) (lf 8855401037858544992332) (lf 65426780905495) (lf 65426780905495)) (node (lf 1990771) (lf 140750776918086) (lf 1990771) (lf 1990771)) (node (lf 13087719452) (lf 140748628820006) (lf 13087719452) (lf 13087719452)))) (node (node (node (lf 11208417415) (lf 918829992434565166) (lf 1108004263508508752) (lf 11208417415)) (node (lf 1548459) (lf 12215189600) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 1107970729880502284) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902398014) (lf 1044909887320522760) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 116560313360530) (lf 131952334995552) (lf 116560313360530) (lf 116560313360530)) (node (lf 1646665) (lf 9371900847131911159852) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 137998776270870) (lf 16577847527) (lf 16577847527)) (node (lf 3391789) (lf 1153011674090078222) (lf 3391789) (lf 3391789))) (node (node (lf 125905692565637) (lf 12214599708) (lf 125905692565637) (lf 125905692565637)) (node (lf 12322920488879407054862) (lf 1144026467618766924) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 9298240007368015970476) (lf 118757658394672) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3309923) (lf 7969885235038023893014) (lf 3309923) (lf 3309923))) (node (node (lf 1433647) (lf 117659824472094) (lf 1433647) (lf 1433647)) (node (lf 9076770979996205891734) (lf 1135039055815114848) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134706483601589) (lf 17181139024) (lf 134706483601589) (lf 134706483601589)) (node (lf 13087604766) (lf 5369266224) (lf 13087604766) (lf 13087604766))))) (node (node (node (node (lf 1335431) (lf 95668787241006) (lf 1071986461069115440) (lf 1335431)) (node (lf 1369155862660497452) (lf 1080976068271767582) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14564376776) (lf 137997836648456) (lf 14564376776) (lf 14564376776)) (node (lf 140204310323383) (lf 1130534364192292972) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 24740957888523) (lf 131953475846179) (lf 9076897092324469669996) (lf 24740957888523)) (node (lf 2072765) (lf 1080981569588297814) (lf 2072765) (lf 2072765)) (node (lf 1876163) (lf 1130531059349127182) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 6051171644292049518604) (lf 3326211) (lf 3326211))) (node (node (lf 188425) (lf 138546786844700) (lf 188425) (lf 188425)) (node (lf 57730333745161) (lf 954863188238303278) (lf 57730333745161) (lf 57730333745161)) (node (lf 8855486620552901755048) (lf 90165322481691) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211591) (lf 1153052356020912142) (lf 3211591) (lf 3211591))) (node (node (lf 127005338427527) (lf 1135024762163740700) (lf 127005338427527) (lf 127005338427527)) (node (lf 16309182611) (lf 954875283403079756) (lf 16309182611) (lf 16309182611)) (node (lf 1080995317913796782) (lf 127553751547972) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3187075) (lf 90165322580004) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 138549740724348) (lf 134148203872324) (lf 2483200005)) (node (lf 134702322458773) (lf 1144052852273938462) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728715) (lf 1130538755527983112) (lf 1728715) (lf 1728715)) (node (lf 958569) (lf 630578719991365640) (lf 958569) (lf 958569))) (node (node (lf 25840603750407) (lf 139651064447102) (lf 25840603750407) (lf 25840603750407)) (node (lf 17181425852) (lf 9371729710346070769708) (lf 17181425852) (lf 17181425852)) (node (lf 7047258149) (lf 85222083821588) (lf 7047258149) (lf 7047258149)) (node (lf 3293453) (lf 972854491232206860) (lf 3293453) (lf 3293453))) (node (node (lf 10478164998020038606860) (lf 918828887084204060) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15772262603) (lf 954858784957300782) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478765) (lf 91269867372582) (lf 68726792478765) (lf 68726792478765)) (node (lf 3277139) (lf 9002902902068126203924) (lf 3277139) (lf 3277139))) (node (node (lf 127554691563656) (lf 11275075614) (lf 127554691563656) (lf 127554691563656)) (node (lf 134704738771093) (lf 139650191573088) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488510795824) (lf 1130522267014070342) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 4496539676) (lf 1062939679261327396) (lf 4496539676) (lf 4496539676)))) (node (node (node (lf 2617368583) (lf 94564442988588) (lf 140750776565830) (lf 2617368583)) (node (lf 1107986125593821334) (lf 1144009974139043886) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8389369885) (lf 1130512367516958732) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675216444) (lf 1153003977105915912) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14161191059) (lf 112156629106755) (lf 14161191059) (lf 14161191059)) (node (lf 5839069255) (lf 1144014372453990444) (lf 5839069255) (lf 5839069255)) (node (lf 7047274567) (lf 140747891441684) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 8781325797102559870990) (lf 3195173) (lf 3195173))) (node (node (lf 1315075282931302404) (lf 1144009971319816220) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 129756131049612) (lf 131953610621040) (lf 129756131049612) (lf 129756131049612)) (node (lf 132507057823949) (lf 1098969578946330662) (lf 132507057823949) (lf 132507057823949)) (node (lf 3490139) (lf 8781397859094644441110) (lf 3490139) (lf 3490139))) (node (node (lf 59926403915789) (lf 100067235446814) (lf 59926403915789) (lf 59926403915789)) (node (lf 103367511432038939215052822) (lf 1135019264605683788) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896691) (lf 118755510911056) (lf 16577896691) (lf 16577896691)) (node (lf 116561319460892) (lf 7969885243834116915238) (lf 116561319460892) (lf 116561319460892)))) (node (node (node (lf 1122313) (lf 1080971124630487086) (lf 1108013059601662032) (lf 1122313)) (node (lf 1564843) (lf 954873083440300104) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 1130485979371716622) (lf 17114587351) (lf 17114587351)) (node (lf 141304358887647) (lf 891787498379329544) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1237015) (lf 138551552344160) (lf 1237015) (lf 1237015)) (node (lf 40136939708425) (lf 1080958476085887020) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1062934734277804054) (lf 16577781927) (lf 16577781927)) (node (lf 3522863) (lf 78070694674446) (lf 3522863) (lf 3522863))) (node (node (lf 8412490009117514285188) (lf 918844280247222300) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6510223433) (lf 1135023666410520660) (lf 6510223433) (lf 6510223433)) (node (lf 8523751535) (lf 129752774836272) (lf 8523751535) (lf 8523751535)) (node (lf 3309929) (lf 1071939182068891670) (lf 3309929) (lf 3309929))) (node (node (lf 61026049777679) (lf 139650057355294) (lf 61026049777679) (lf 61026049777679)) (node (lf 53332287348821) (lf 129752774959212) (lf 53332287348821) (lf 53332287348821)) (node (lf 134705544077493) (lf 1071975468972752984) (lf 134705544077493) (lf 134705544077493)) (node (lf 13087703070) (lf 108857020432432) (lf 13087703070) (lf 13087703070)))))) (node (node (node (node (node (lf 90119) (lf 112163272884254) (lf 118753162035248) (lf 90119)) (node (lf 131403384971431) (lf 12214599710) (lf 131403384971431) (lf 131403384971431)) (node (lf 729175) (lf 698136016694919176) (lf 729175) (lf 729175)) (node (lf 1135041811574325428) (lf 140751984877656) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 13490004101) (lf 109963243708488) (lf 140753326932048) (lf 13490004101)) (node (lf 2056371) (lf 1144024267790205000) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 85221681004558) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304359002353) (lf 9002902895471056437256) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10256777031044682629126) (lf 1144052856904466556) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 48933166964745) (lf 9372080991117006307372) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584161865) (lf 1107970730551590934) (lf 7584161865) (lf 7584161865)) (node (lf 3326259) (lf 140747018371086) (lf 3326259) (lf 3326259))) (node (node (lf 1324114368627269666) (lf 963882476215304220) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 62128917192781) (lf 1144031965176905814) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735087) (lf 138005084799024) (lf 8523735087) (lf 8523735087)) (node (lf 3309933) (lf 9076770944255903072278) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1335443) (lf 112161460944931) (lf 972886377069330500) (lf 1335443)) (node (lf 1378164161560985618) (lf 1080980466318344222) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 778315) (lf 972862740790706184) (lf 778315) (lf 778315)) (node (lf 1144050111280234678) (lf 140754334613612) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 9887797121270128132100) (lf 139650057658494) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4228243487) (lf 139649252048992) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 1107970730014720014) (lf 1892515) (lf 1892515)) (node (lf 3514795) (lf 1153011673955860492) (lf 3514795) (lf 3514795))) (node (node (lf 729109) (lf 12215189532) (lf 729109) (lf 729109)) (node (lf 119310502125705) (lf 1144014372588208174) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449976939) (lf 1130522264732368932) (lf 7449976939) (lf 7449976939)) (node (lf 3391821) (lf 8781325800401094754324) (lf 3391821) (lf 3391821))) (node (node (lf 8486322021408760414342) (lf 1135039055815114780) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327403610181) (lf 1144026467752984652) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946281) (lf 138004682096708) (lf 62129856946281) (lf 62129856946281)) (node (lf 3441021) (lf 1044925280483311652) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074084997) (lf 878297596391964716) (lf 1071975465952673860) (lf 11074084997)) (node (lf 9002857884217955877012) (lf 918828893258481708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956932425629850) (lf 1130484879725854732) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 666607517010395144) (lf 1024123) (lf 1024123))) (node (node (lf 11745222791) (lf 109962102308936) (lf 11745222791) (lf 11745222791)) (node (lf 680003) (lf 963869287847215148) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 137998642053140) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 9076861010750892507148) (lf 3391773) (lf 3391773))) (node (node (lf 10551960982613777399822) (lf 1135001672419213340) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 42336231399437) (lf 9298122879135705120814) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792429613) (lf 1130512369261789222) (lf 68726792429613) (lf 68726792429613)) (node (lf 3424597) (lf 1098959680724140052) (lf 3424597) (lf 3424597))) (node (node (lf 11611234443) (lf 98967589584926) (lf 11611234443) (lf 11611234443)) (node (lf 1098999269854716052) (lf 954873078608461896) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 141303419363561) (lf 1071965573368102982) (lf 141303419363561) (lf 141303419363561)) (node (lf 107213926793244) (lf 8560262117887677497380) (lf 107213926793244) (lf 107213926793244)))) (node (node (node (lf 9597689991) (lf 1144021519279570988) (lf 8781695123058330501190) (lf 9597689991)) (node (lf 516147) (lf 12080971872) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 1044920335097200652) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 891787497708060680) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 46731190509587) (lf 116554675683395) (lf 46731190509587) (lf 46731190509587)) (node (lf 118210990497927) (lf 7896125292435443646508) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 1130494776001740822) (lf 7986798663) (lf 7986798663)) (node (lf 3211559) (lf 738668409583337486) (lf 3211559) (lf 3211559))) (node (node (lf 95119098552453) (lf 131953475846172) (lf 95119098552453) (lf 95119098552453)) (node (lf 6376005703) (lf 1135017069340753992) (lf 6376005703) (lf 6376005703)) (node (lf 139104127590605) (lf 140754334040102) (lf 139104127590605) (lf 139104127590605)) (node (lf 3440993) (lf 1071939182068629526) (lf 3440993) (lf 3440993))) (node (node (lf 130303739076749) (lf 1080959575597105182) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804250415303) (lf 1080980466318442580) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 138004547862608) (lf 2007157) (lf 2007157)) (node (lf 131948912074780) (lf 1062940778772955174) (lf 131948912074780) (lf 131948912074780))))) (node (node (node (node (lf 1106053) (lf 131954482479134) (lf 134148203872304) (lf 1106053)) (node (lf 1071961176664260774) (lf 109957605818398) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 729173) (lf 738675560167014408) (lf 729173) (lf 729173)) (node (lf 8523800663) (lf 1071984265065775208) (lf 8523800663) (lf 8523800663))) (node (node (lf 1006739467) (lf 116561320247380) (lf 140753863868496) (lf 1006739467)) (node (lf 9224227824150015983770) (lf 1080976072030158924) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827459) (lf 891797947900542990) (lf 827459) (lf 827459)) (node (lf 141304291885296) (lf 1062924286098538504) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 117657878806662) (lf 12079841308) (lf 117657878806662) (lf 117657878806662)) (node (lf 44535120437257) (lf 963869287981432878) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608430249) (lf 747687708499165220) (lf 128108608430249) (lf 128108608430249)) (node (lf 3547567) (lf 1153030365788028942) (lf 3547567) (lf 3547567))) (node (node (lf 96218610196615) (lf 963886874261880860) (lf 96218610196615) (lf 96218610196615)) (node (lf 7718232147) (lf 1135039059573309552) (lf 7718232147) (lf 7718232147)) (node (lf 140203907735783) (lf 17181925424) (lf 140203907735783) (lf 140203907735783)) (node (lf 3408241) (lf 9076843001849941131286) (lf 3408241) (lf 3408241)))) (node (node (node (lf 872488965) (lf 117660831776854) (lf 1098987168514752580) (lf 872488965)) (node (lf 12282388627) (lf 1135024762163740702) (lf 12282388627) (lf 12282388627)) (node (lf 1810635) (lf 1062934733338279944) (lf 1810635) (lf 1810635)) (node (lf 7986913385) (lf 1130538762373087342) (lf 7986913385) (lf 7986913385))) (node (node (lf 13758472325) (lf 112162400469027) (lf 13758472325) (lf 13758472325)) (node (lf 1564847) (lf 819750801236148268) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 698140415546802196) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 76971183210508) (lf 3211529) (lf 3211529))) (node (node (lf 237595) (lf 11275075612) (lf 237595) (lf 237595)) (node (lf 118760746303624) (lf 9298059828740921819182) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040943819) (lf 1130533259848810532) (lf 16040943819) (lf 16040943819)) (node (lf 3408207) (lf 9002749779680795328532) (lf 3408207) (lf 3408207))) (node (node (lf 128104447402121) (lf 95668786282526) (lf 128104447402121) (lf 128104447402121)) (node (lf 102762089264516544363790356) (lf 1144030865799495764) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 17180426267) (lf 62129856913457) (lf 62129856913457)) (node (lf 3359103) (lf 8707755005684329529380) (lf 3359103) (lf 3359103)))) (node (node (node (lf 738671712145571973) (lf 900827139401121836) (lf 140753461166148) (lf 738671712145571973)) (node (lf 135801968418967) (lf 1135001675372658732) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389402717) (lf 747682759690207244) (lf 8389402717) (lf 8389402717)) (node (lf 2072827) (lf 1153002877594271752) (lf 2072827) (lf 2072827))) (node (node (lf 1171593) (lf 1135017068199903304) (lf 1171593) (lf 1171593)) (node (lf 46734412161093) (lf 1144013272942362668) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 1130531059751780372) (lf 15638241445) (lf 15638241445)) (node (lf 3359007) (lf 8781316789903305113614) (lf 3359007) (lf 3359007))) (node (node (lf 352291) (lf 900815587817930780) (lf 352291) (lf 352291)) (node (lf 59928820162573) (lf 1144009971320225838) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 1130522264866586662) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424599) (lf 9003056024455457079316) (lf 3424599) (lf 3424599))) (node (node (lf 15771984011) (lf 954857684640038942) (lf 15771984011) (lf 15771984011)) (node (lf 65426915254295) (lf 954875277631717452) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753663541484) (lf 1107994370387132486) (lf 140753663541484) (lf 140753663541484)) (node (lf 12080930844) (lf 9076870031144286797860) (lf 12080930844) (lf 12080930844)))) (node (node (node (lf 10134610055) (lf 107214598946862) (lf 1062968266563715152) (lf 10134610055)) (node (lf 94905178124558540946620442) (lf 112162401222732) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338079) (lf 1071941932861472780) (lf 6510338079) (lf 6510338079)) (node (lf 2089087) (lf 891787497708224520) (lf 2089087) (lf 2089087))) (node (node (lf 117110136283269) (lf 117654187327555) (lf 117110136283269) (lf 117110136283269)) (node (lf 1035937878814244998) (lf 9371864818334892130348) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 891797948437413910) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 8781388847497343172622) (lf 3326247) (lf 3326247))) (node (node (lf 125905424130181) (lf 112162400469020) (lf 125905424130181) (lf 125905424130181)) (node (lf 7449698319) (lf 112162266415180) (lf 7449698319) (lf 7449698319)) (node (lf 9298240007368016167116) (lf 138001997414448) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3162467) (lf 891795194289618966) (lf 3162467) (lf 3162467))) (node (node (lf 1062952877763674252) (lf 109963242962974) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9076798002144061571270) (lf 9298239994716249522262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566549) (lf 138005084799056) (lf 8389566549) (lf 8389566549)) (node (lf 139646432993308) (lf 9076861025044543668262) (lf 139646432993308) (lf 139646432993308))))) (node (node (node (node (lf 1597573) (lf 139651063988254) (lf 140751984590896) (lf 1597573)) (node (lf 8781505959233624260750) (lf 954875276826345502) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441764553) (lf 85221278351368) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310421687) (lf 1130538761970434152) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11476787339) (lf 12080930912) (lf 8781713156148537688168) (lf 11476787339)) (node (lf 8389107741) (lf 1080980470076670036) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 972862741193359374) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 140746615816200) (lf 3219847) (lf 3219847))) (node (node (lf 963870385950048390) (lf 117653515780124) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57730333810761) (lf 1144013273076580398) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789159081) (lf 137999715696676) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293509) (lf 140747018469390) (lf 3293509) (lf 3293509))) (node (node (lf 127004935774343) (lf 1144030862041055260) (lf 127004935774343) (lf 127004935774343)) (node (lf 14295916691) (lf 109963377377352) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 16844980292) (lf 140203773452463) (lf 140203773452463)) (node (lf 3408249) (lf 747687703466000420) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409392645) (lf 131952670539811) (lf 127550328799300) (lf 1409392645)) (node (lf 134702322573477) (lf 139646433230878) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827019) (lf 1098963530357309448) (lf 1827019) (lf 1827019)) (node (lf 974953) (lf 140754334679156) (lf 974953) (lf 974953))) (node (node (lf 1171471) (lf 138550679928867) (lf 1171471) (lf 1171471)) (node (lf 17114325167) (lf 783720899605282860) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 1130494775867523092) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 7969885229540465754124) (lf 3178765) (lf 3178765))) (node (node (lf 10478020865789331144716) (lf 783720896249823260) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 127557845983368) (lf 8855355985369596788782) (lf 127557845983368) (lf 127557845983368)) (node (lf 1941613) (lf 1107975678689460260) (lf 1941613) (lf 1941613)) (node (lf 3211601) (lf 81369229721620) (lf 3211601) (lf 3211601))) (node (node (lf 1044928033423917192) (lf 112161460944926) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119311307530389) (lf 1144031965311123542) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129722499121) (lf 108862053679174) (lf 62129722499121) (lf 62129722499121)) (node (lf 3506559) (lf 1153030367264423972) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2617319431) (lf 963864884028997667) (lf 1071965570347958342) (lf 2617319431)) (node (lf 855784546461073558) (lf 918829992770109486) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6241820701) (lf 85221546950668) (lf 6241820701) (lf 6241820701)) (node (lf 2072701) (lf 8707538817509052563464) (lf 2072701) (lf 2072701))) (node (node (lf 1543675923) (lf 954875284275494988) (lf 1543675923) (lf 1543675923)) (node (lf 97926681115941660810297348) (lf 100067101638700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1130534358286712852) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 675618012652552206) (lf 3490079) (lf 3490079))) (node (node (lf 1400995) (lf 95663954444316) (lf 1400995) (lf 1400995)) (node (lf 130305886871693) (lf 112162401321036) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639725) (lf 1130533259983028262) (lf 139104127639725) (lf 139104127639725)) (node (lf 3391835) (lf 9076536757075279380502) (lf 3391835) (lf 3391835))) (node (node (lf 26941055082509) (lf 1135001672419213342) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151174) (lf 9298122895628379537484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913395) (lf 140754334302278) (lf 7986913395) (lf 7986913395)) (node (lf 109964249595932) (lf 891803990382641190) (lf 109964249595932) (lf 109964249595932)))) (node (node (node (lf 13355901063) (lf 918841538044854318) (lf 140751984590928) (lf 13355901063)) (node (lf 1548443) (lf 138550680289404) (lf 1548443) (lf 1548443)) (node (lf 1040479) (lf 140747891376140) (lf 1040479) (lf 1040479)) (node (lf 14093884496544365527102) (lf 1071931485487398920) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 954862087049461892) (lf 131948912312387) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 44535120453701) (lf 8855401020266358947884) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 1130522263792844822) (lf 16040911047) (lf 16040911047)) (node (lf 3457325) (lf 747675608838094862) (lf 3457325) (lf 3457325))) (node (node (lf 125906229436549) (lf 131953610063900) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436448841) (lf 963886880570130516) (lf 5436448841) (lf 5436448841)) (node (lf 9298226494919463764140) (lf 138003205521456) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3342691) (lf 972859988790345750) (lf 3342691) (lf 3342691))) (node (node (lf 26941189316623) (lf 12080381982) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798002144061472918) (lf 1144046255204073568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664461525) (lf 17181925456) (lf 139104664461525) (lf 139104664461525)) (node (lf 107213926793246) (lf 118753161936944) (lf 107213926793246) (lf 107213926793246))))) (node (node (node (node (lf 1597575) (lf 12080971939) (lf 1108015258624950320) (lf 1597575)) (node (lf 1369155862660497452) (lf 1135019264605519902) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14564360392) (lf 891797947497889800) (lf 14564360392) (lf 14564360392)) (node (lf 140204310192311) (lf 1130537662727225452) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 42333143932939) (lf 131954483036272) (lf 42333143932939) (lf 42333143932939)) (node (lf 12685058221) (lf 1135024765116842070) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 1062934733740933134) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 666609715228344332) (lf 3350935) (lf 3350935))) (node (node (lf 5972877321) (lf 139646432690204) (lf 5972877321) (lf 5972877321)) (node (lf 99135754527527676485877828) (lf 963870387493060654) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1049465172316979368) (lf 90170356006948) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293511) (lf 675621311187435540) (lf 3293511) (lf 3293511))) (node (node (lf 127005875298439) (lf 1144031961552699420) (lf 127005875298439) (lf 127005875298439)) (node (lf 1744981) (lf 963882482657837132) (lf 1744981) (lf 1744981)) (node (lf 1144046262788374702) (lf 138004279394372) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3219847) (lf 140748494602276) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 138551552704636) (lf 135247849717828) (lf 4630683653)) (node (lf 846776247694688404) (lf 783720904437121068) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056403) (lf 140747891343368) (lf 2056403) (lf 2056403)) (node (lf 958553) (lf 7305550239107557474312) (lf 958553) (lf 958553))) (node (node (lf 2080497671) (lf 918844280247222307) (lf 2080497671) (lf 2080497671)) (node (lf 1597507) (lf 100067639132204) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 137998641954836) (lf 7852630117) (lf 7852630117)) (node (lf 3244303) (lf 1044912086343876620) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663780156267462668) (lf 954857684640038940) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13758980235) (lf 8855392014166615818286) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 137999849750566) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293523) (lf 1153030366190682132) (lf 3293523) (lf 3293523))) (node (node (lf 1400875) (lf 131952670539806) (lf 1400875) (lf 1400875)) (node (lf 1098999269854716114) (lf 1135039059707527280) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13577312605488242360368) (lf 1044943975603830854) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 13086474268) (lf 1071946878650286116) (lf 13086474268) (lf 13086474268)))) (node (node (node (lf 4764852231) (lf 107213927219244) (lf 8560262136579375169606) (lf 4764852231)) (node (lf 1107989974220062870) (lf 12215287976) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832804045) (lf 85221547048972) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050138345532) (lf 7305649318299359805448) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12013723795) (lf 112163273048140) (lf 12013723795) (lf 12013723795)) (node (lf 6912925767) (lf 7527172396562072010796) (lf 6912925767) (lf 6912925767)) (node (lf 7047274535) (lf 140747421474836) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 6125057700878335901710) (lf 3227941) (lf 3227941))) (node (node (lf 1315106069726666786) (lf 12215287836) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1062970472097464460) (lf 138550680387708) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057823917) (lf 1130537658029604902) (lf 132507057823917) (lf 132507057823917)) (node (lf 3539291) (lf 891795194289455126) (lf 3539291) (lf 3539291))) (node (node (lf 90673421238059478307651620) (lf 918829986595848222) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 103367511432038389123694614) (lf 9298239989218691383372) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880275) (lf 138003205521488) (lf 16577880275) (lf 16577880275)) (node (lf 117653516083228) (lf 8560181054193896308774) (lf 117653516083228) (lf 117653516083228)))) (node (node (node (lf 1188989884648439812) (lf 1135002771930857507) (lf 140753058463824) (lf 1188989884648439812)) (node (lf 1564827) (lf 963880282695057480) (lf 1564827) (lf 1564827)) (node (lf 17047478486) (lf 738675560569667598) (lf 17047478486) (lf 17047478486)) (node (lf 9445881521099734106302) (lf 7969885227341442498568) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2080563219) (lf 139646433230915) (lf 2080563219) (lf 2080563219)) (node (lf 48933703852103) (lf 1135001672419639340) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 1130533258909286422) (lf 15503777959) (lf 15503777959)) (node (lf 3178801) (lf 140747018207246) (lf 3178801) (lf 3178801))) (node (node (lf 8412526037914533249156) (lf 954873077803057180) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7583965257) (lf 1144030865665278036) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574767) (lf 138004547862576) (lf 69826572574767) (lf 69826572574767)) (node (lf 3342697) (lf 140747555340310) (lf 3342697) (lf 3342697))) (node (node (lf 91277957943850287122169894) (lf 109963377180702) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5973401685) (lf 130852286586990) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513980628) (lf 1130534362850115672) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 12214099998) (lf 972886377069330480) (lf 12214099998) (lf 12214099998)))))) (node (node (node (node (node (lf 548871) (lf 116553870237726) (lf 127550328799280) (lf 548871)) (node (lf 131403384971407) (lf 131953610063902) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287332425) (lf 1130481580922486792) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 140754334449752) (lf 2023543) (lf 2023543))) (node (node (lf 110512261111941) (lf 109964250480712) (lf 1099009158747635792) (lf 110512261111941)) (node (lf 1400987) (lf 954875282463555660) (lf 1400987) (lf 1400987)) (node (lf 1585320401457315920) (lf 137998239137806) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249067261) (lf 1153030365385375752) (lf 17249067261) (lf 17249067261))) (node (node (lf 118209782145171) (lf 11274534940) (lf 118209782145171) (lf 118209782145171)) (node (lf 57729259986953) (lf 100067639148590) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 1130538756467507222) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359035) (lf 891790796914212878) (lf 3359035) (lf 3359035))) (node (node (lf 10847144907794593103878) (lf 1080976068271767580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62128917192777) (lf 131953475846240) (lf 62128917192777) (lf 62128917192777)) (node (lf 110621361578709332567834670) (lf 135250333057072) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3285391) (lf 1153040261929697302) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 112161461657676) (lf 1044943972181000260) (lf 1597587)) (node (lf 12282405043) (lf 1135023662652096542) (lf 12282405043) (lf 12282405043)) (node (lf 104576584825608356753915930) (lf 1130522262853320712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1112522164304265398) (lf 1099009161364930670) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11610988683) (lf 139651064430718) (lf 11610988683) (lf 11610988683)) (node (lf 8523341871) (lf 1135039058768003184) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 1130538755930636302) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 76971183046668) (lf 3547567) (lf 3547567))) (node (node (lf 729097) (lf 109962437656604) (lf 729097) (lf 729097)) (node (lf 128106595147913) (lf 7527172397661583638574) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 1044925283906158628) (lf 16040960235) (lf 16040960235)) (node (lf 3457357) (lf 1153003977911222292) (lf 3457357) (lf 3457357))) (node (node (lf 8486322024707295297670) (lf 1144046255204073500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933972254741) (lf 116560447144020) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946257) (lf 134150821412932) (lf 62129856946257) (lf 62129856946257)) (node (lf 3473789) (lf 891802891542118436) (lf 3473789) (lf 3473789)))) (node (node (node (lf 10000375941) (lf 98967589584931) (lf 140751984590916) (lf 10000375941)) (node (lf 1098981675319459988) (lf 954857690277511212) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810525) (lf 698140415009931276) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 7969660047360073564168) (lf 1040507) (lf 1040507))) (node (node (lf 95667109314694) (lf 109957605818435) (lf 95667109314694) (lf 95667109314694)) (node (lf 1630403) (lf 98967590010924) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 972862741596012564) (lf 6778560549) (lf 6778560549)) (node (lf 3473693) (lf 1153051256375050252) (lf 3473693) (lf 3473693))) (node (node (lf 86441664369572064459407374) (lf 1144008871808172060) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 59928551710733) (lf 9371909855430677545006) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 91269867634726) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539285) (lf 140747421122580) (lf 3539285) (lf 3539285))) (node (node (lf 15772000427) (lf 100067101212702) (lf 15772000427) (lf 15772000427)) (node (lf 1761367) (lf 963880277863219272) (lf 1761367) (lf 1761367)) (node (lf 141303419347177) (lf 1130534361642156102) (lf 141303419347177) (lf 141303419347177)) (node (lf 95668450738204) (lf 8781623046772594769956) (lf 95668450738204) (lf 95668450738204)))) (node (node (node (lf 10134560903) (lf 98967723819043) (lf 1153049061244076102) (lf 10134560903)) (node (lf 516123) (lf 138550546071676) (lf 516123) (lf 516123)) (node (lf 6510338135) (lf 1130531059214909452) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345000124) (lf 74772159791112) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1946329093) (lf 116561319559252) (lf 1946329093) (lf 1946329093)) (node (lf 127008023044231) (lf 918828888426643500) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798631) (lf 85222217875478) (lf 7986798631) (lf 7986798631)) (node (lf 3227943) (lf 7969732108252646506510) (lf 3227943) (lf 3227943))) (node (node (lf 125905692598437) (lf 138550545711132) (lf 125905692598437) (lf 125905692598437)) (node (lf 7449747527) (lf 1144024268595511368) (lf 7449747527) (lf 7449747527)) (node (lf 139104127590573) (lf 10402431024) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473761) (lf 1098960780235505686) (lf 3473761) (lf 3473761))) (node (node (lf 846771849111306380) (lf 1135002771930857502) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311441649815) (lf 1144030862041153620) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566579) (lf 130852286480464) (lf 8389566579) (lf 8389566579)) (node (lf 131954482479132) (lf 1071947978161913894) (lf 131954482479132) (lf 131954482479132))))) (node (node (node (node (lf 1138821) (lf 138546787147806) (lf 17180524592) (lf 1138821)) (node (lf 1071952929991475342) (lf 1080973869248479262) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510288969) (lf 1130493675550572552) (lf 6510288969) (lf 6510288969)) (node (lf 7986798679) (lf 1130534363923857512) (lf 7986798679) (lf 7986798679))) (node (node (lf 9597722763) (lf 117659824472099) (lf 8781695132953935151192) (lf 9597722763)) (node (lf 1548349) (lf 1135019267558703180) (lf 1548349) (lf 1548349)) (node (lf 827427) (lf 1130512367651176462) (lf 827427) (lf 827427)) (node (lf 3162371) (lf 1071931485487497224) (lf 3162371) (lf 3162371))) (node (node (lf 117659959222418) (lf 12214059036) (lf 117659959222418) (lf 117659959222418)) (node (lf 57730333745221) (lf 98967724228654) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789388489) (lf 90170355744804) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178821) (lf 972855590743834638) (lf 3178821) (lf 3178821))) (node (node (lf 127005338443943) (lf 116554675683356) (lf 127005338443943) (lf 127005338443943)) (node (lf 102158438002440724053245970) (lf 1144046258828066928) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192058031) (lf 108862053597252) (lf 132507192058031) (lf 132507192058031)) (node (lf 3457393) (lf 9076861016248450646038) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1409359877) (lf 11275075619) (lf 1107994367903711300) (lf 1409359877)) (node (lf 16308953267) (lf 1144031961552699422) (lf 16308953267) (lf 16308953267)) (node (lf 2056413) (lf 1130533257969762312) (lf 2056413) (lf 2056413)) (node (lf 7986913369) (lf 140754334629998) (lf 7986913369) (lf 7986913369))) (node (node (lf 13758734477) (lf 117660831891542) (lf 13758734477) (lf 13758734477)) (node (lf 2089151) (lf 7527055302971760164908) (lf 2089151) (lf 2089151)) (node (lf 1990819) (lf 1130485979774369812) (lf 1990819) (lf 1990819)) (node (lf 3227913) (lf 972854491232108556) (lf 3227913) (lf 3227913))) (node (node (lf 253979) (lf 131952670539804) (lf 253979) (lf 253979)) (node (lf 127556839325832) (lf 9371846805035894243374) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943787) (lf 1071946881670430756) (lf 16040943787) (lf 16040943787)) (node (lf 3457359) (lf 747678907372978196) (lf 3457359) (lf 3457359))) (node (node (lf 128104447385737) (lf 12080971806) (lf 128104447385737) (lf 128104447385737)) (node (lf 102762974726248130400632852) (lf 117659958771798) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 17181139012) (lf 62129856716849) (lf 62129856716849)) (node (lf 3383707) (lf 8781541981979301953572) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 918828892922937388) (lf 972886377069412422) (lf 1105927)) (node (lf 105015642742935) (lf 1144008874627416108) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321693) (lf 1130494775330652172) (lf 6510321693) (lf 6510321693)) (node (lf 2089211) (lf 675614714117668872) (lf 2089211) (lf 2089211))) (node (node (lf 1155209) (lf 1135017070347386952) (lf 1155209) (lf 1155209)) (node (lf 97926681115943860034904130) (lf 918834391085056044) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443613413) (lf 1062934734143586324) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 1153002877996924942) (lf 3408159) (lf 3408159))) (node (node (lf 417827) (lf 918829986595848220) (lf 417827) (lf 417827)) (node (lf 59928551661581) (lf 9298239972726016966702) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 1044926383417786406) (lf 132507057873101) (lf 132507057873101)) (node (lf 3490135) (lf 9076861015148939018260) (lf 3490135) (lf 3490135))) (node (node (lf 8633859947400709554314) (lf 963864884028997662) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 65426781003847) (lf 8855392030659290234956) (lf 65426781003847) (lf 65426781003847)) (node (lf 140753663541480) (lf 1130538759688732742) (lf 140753663541480) (lf 140753663541480)) (node (lf 13087703068) (lf 91264834207782) (lf 13087703068) (lf 13087703068)))) (node (node (node (lf 11208351879) (lf 900815593925050414) (lf 1071975465952673872) (lf 11208351879)) (node (lf 1564861) (lf 116560447733844) (lf 1564861) (lf 1564861)) (node (lf 778327) (lf 1130534357749841932) (lf 778327) (lf 778327)) (node (lf 14093884496544902529118) (lf 74772159954952) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 98966046916740) (lf 117660831187030) (lf 98966046916740) (lf 98966046916740)) (node (lf 8486466154191170060422) (lf 954857685445673004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 1130512368188047382) (lf 15638257863) (lf 15638257863)) (node (lf 3244331) (lf 9002749776382260445198) (lf 3244331) (lf 3244331))) (node (node (lf 99517413499013) (lf 116560447045660) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449665551) (lf 1080976072835465292) (lf 7449665551) (lf 7449665551)) (node (lf 9298240007368016167084) (lf 10402529328) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3195235) (lf 82468741349398) (lf 3195235) (lf 3195235))) (node (node (lf 8707709974640019669132) (lf 112162266251294) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8191327264458147414166) (lf 9372026971011221946454) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664576213) (lf 135250333057104) (lf 139104664576213) (lf 139104664576213)) (node (lf 139651063988252) (lf 1153052357631524902) (lf 139651063988252) (lf 139651063988252))))) (node (node (node (node (lf 1138823) (lf 94569275613228) (lf 1062977062656868400) (lf 1138823)) (node (lf 62125695688749) (lf 963882476215304222) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311374647496) (lf 137997836484616) (lf 119311374647496) (lf 119311374647496)) (node (lf 135805995245751) (lf 140754334580840) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7453250302387237781643) (lf 12080382019) (lf 9076861061328427384936) (lf 7453250302387237781643)) (node (lf 1548469) (lf 1135023665605214292) (lf 1548469) (lf 1548469)) (node (lf 1925349) (lf 1130522263255973902) (lf 1925349) (lf 1925349)) (node (lf 3260675) (lf 8560262102494514708488) (lf 3260675) (lf 3260675))) (node (node (lf 1543675913) (lf 6442696732) (lf 1543675913) (lf 1543675913)) (node (lf 48933703852041) (lf 900819992709759022) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992019110461640) (lf 891802896575283236) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342661) (lf 8560262105793049591822) (lf 3342661) (lf 3342661))) (node (node (lf 100617059360903) (lf 117654187327516) (lf 100617059360903) (lf 100617059360903)) (node (lf 16309215443) (lf 1080973873946427464) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788374758) (lf 118757658394692) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3424633) (lf 8781397866791225835556) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483134469) (lf 131952670957680) (lf 129749620490308) (lf 2483134469)) (node (lf 134702322573461) (lf 1135039055815114782) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056415) (lf 1130537656016338952) (lf 2056415) (lf 2056415)) (node (lf 974937) (lf 140754334695542) (lf 974937) (lf 974937))) (node (node (lf 25840603750411) (lf 138550680248444) (lf 25840603750411) (lf 25840603750411)) (node (lf 2105535) (lf 8855220876281263800364) (lf 2105535) (lf 2105535)) (node (lf 7852597349) (lf 85222083657748) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 8560181039900245147660) (lf 3195149) (lf 3195149))) (node (node (lf 10478164980977407000588) (lf 98967589584924) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663051) (lf 9298077843139431333934) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 140748495478820) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162451) (lf 1098959680724041748) (lf 3162451) (lf 3162451))) (node (node (lf 1044928033423917192) (lf 116559507521566) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 134705007239381) (lf 131953610063968) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129454063665) (lf 138001997496390) (lf 62129454063665) (lf 62129454063665)) (node (lf 13087604771) (lf 972867685371740196) (lf 13087604771) (lf 13087604771)))) (node (node (node (lf 4764803079) (lf 94564442800163) (lf 1098987168514834502) (lf 4764803079)) (node (lf 1107989974220161190) (lf 95668786692142) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389369933) (lf 137998105083916) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 8781325793804024987656) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5570207763) (lf 963882483530252364) (lf 5570207763) (lf 5570207763)) (node (lf 97926681115943859833552900) (lf 1080963977670688812) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 1130538756333289492) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 675618014800035854) (lf 3522847) (lf 3522847))) (node (node (lf 1466531) (lf 1080959575597105180) (lf 1466531) (lf 1466531)) (node (lf 129757137707210) (lf 117659959459926) (lf 129757137707210) (lf 129757137707210)) (node (lf 130307900154029) (lf 1071947981182058534) (lf 130307900154029) (lf 130307900154029)) (node (lf 3440987) (lf 747680004737122326) (lf 3440987) (lf 3440987))) (node (node (lf 59926672416805) (lf 1144008871808172062) (lf 59926672416805) (lf 59926672416805)) (node (lf 103366625961301253300994070) (lf 9371909871923351961676) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852679251) (lf 118753162035227) (lf 7852679251) (lf 7852679251)) (node (lf 112155286855708) (lf 91264834371622) (lf 112155286855708) (lf 112155286855708)))) (node (node (node (lf 13356032135) (lf 95663954616366) (lf 1062977062656868432) (lf 13356032135)) (node (lf 2056381) (lf 139650191917182) (lf 2056381) (lf 2056381)) (node (lf 778271) (lf 698139315632504846) (lf 778271) (lf 778271)) (node (lf 141304358953199) (lf 1098953083654275080) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 954862087049461892) (lf 131954482479200) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 48933166964805) (lf 9298122878036193493036) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 1044920335768289302) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 8781397854696597929998) (lf 3359023) (lf 3359023))) (node (node (lf 6641602578041397330052) (lf 138550679928860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6510223437) (lf 116560312926292) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007367613317292) (lf 127553751547952) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3178857) (lf 1044917583902015510) (lf 3178857) (lf 3178857))) (node (node (lf 61026184060967) (lf 131953475846174) (lf 61026184060967) (lf 61026184060967)) (node (lf 9076798001593970114710) (lf 1144052852273938528) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 1130531064315183192) (lf 139104664461493) (lf 139104664461493)) (node (lf 107214061027358) (lf 127550328700976) (lf 107214061027358) (lf 107214061027358))))) (node (node (node (node (lf 1204363) (lf 13087719592) (lf 140753326932016) (lf 1204363)) (node (lf 167133284016174) (lf 1144026463994478622) (lf 167133284016174) (lf 167133284016174)) (node (lf 778333) (lf 1130512367248523272) (lf 778333) (lf 778333)) (node (lf 135805189939383) (lf 1108015261108060268) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 24740957888517) (lf 138550546030716) (lf 24740957888517) (lf 24740957888517)) (node (lf 16980091061) (lf 1144031964371599446) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 1071941932995690510) (lf 1925351) (lf 1925351)) (node (lf 3416479) (lf 1153002877862707212) (lf 3416479) (lf 3416479))) (node (node (lf 729111) (lf 94569274638364) (lf 729111) (lf 729111)) (node (lf 99135164195684672269221896) (lf 100067235856430) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1080992019110232232) (lf 90168208523300) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3342663) (lf 675621313334919188) (lf 3342663) (lf 3342663))) (node (node (lf 6715398561535624495238) (lf 131948912312348) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 64327135158341) (lf 112162400632908) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144046262788341934) (lf 129752774836292) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3375485) (lf 891802890871013412) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630814725) (lf 139649252352126) (lf 17180524612) (lf 4630814725)) (node (lf 1098981675319574692) (lf 98967590600748) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728667) (lf 140754333794312) (lf 1728667) (lf 1728667)) (node (lf 860249) (lf 639585919246123016) (lf 860249) (lf 860249))) (node (node (lf 3154370575) (lf 918844288233209928) (lf 3154370575) (lf 3154370575)) (node (lf 565315) (lf 900818893063913516) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 891797948303196180) (lf 7315693637) (lf 7315693637)) (node (lf 3277079) (lf 1062926485121794060) (lf 3277079) (lf 3277079))) (node (node (lf 10551816850382935736334) (lf 963864884028997660) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 15772246155) (lf 9371900848231422787630) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930605) (lf 91269867536422) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342675) (lf 972858889278717972) (lf 3342675) (lf 3342675))) (node (node (lf 3154485291) (lf 138549740404766) (lf 3154485291) (lf 3154485291)) (node (lf 990910679573217428) (lf 1144052856032051324) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13577312604388730732592) (lf 1130531063107223622) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 11275624476) (lf 1098968476817162276) (lf 11275624476) (lf 11275624476)))) (node (node (node (lf 2617434119) (lf 1080971124496269356) (lf 8707836089169320017990) (lf 2617434119)) (node (lf 9076653868811560468630) (lf 109963243749448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353237) (lf 137998105182220) (lf 16980353237) (lf 16980353237)) (node (lf 114852565098911132447113276) (lf 738665111048454152) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7748434236364146507923) (lf 1080976073842098252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5839052807) (lf 900814489917128748) (lf 5839052807) (lf 5839052807)) (node (lf 7986864231) (lf 140754333892628) (lf 7986864231) (lf 7986864231)) (node (lf 3309861) (lf 738668407435853838) (lf 3309861) (lf 3309861))) (node (node (lf 10773348923200854310916) (lf 112162266251292) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1062970472097464460) (lf 139650192015486) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091597) (lf 1107976778201088038) (lf 139104396091597) (lf 139104396091597)) (node (lf 3318163) (lf 82468741185558) (lf 3318163) (lf 3318163))) (node (node (lf 130303739125925) (lf 954858784151683102) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311441748119) (lf 9372026965513663807564) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880243) (lf 127553751547984) (lf 16577880243) (lf 16577880243)) (node (lf 117660831105052) (lf 1153030367398641702) (lf 117660831105052) (lf 117660831105052)))) (node (node (node (lf 11342520455) (lf 1135014320159031342) (lf 1071986461069115472) (lf 11342520455)) (node (lf 2056383) (lf 109962437853256) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 1130493675953225742) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099733975230) (lf 8560181037701221892104) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2080563207) (lf 139651063988320) (lf 2080563207) (lf 2080563207)) (node (lf 57729796874311) (lf 1144008871808598060) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 1071941933532561430) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211569) (lf 891790796243107854) (lf 3211569) (lf 3211569))) (node (node (lf 8412526040113556504708) (lf 109957605818396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7584096337) (lf 117659824554070) (lf 7584096337) (lf 7584096337)) (node (lf 7584210991) (lf 130852286480432) (lf 7584210991) (lf 7584210991)) (node (lf 3178861) (lf 8560262110191096102934) (lf 3178861) (lf 3178861))) (node (node (lf 91277957943850287122169870) (lf 112162400469022) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5973401685) (lf 138005084799003) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513980596) (lf 1130537661385048152) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 13087719454) (lf 1044943972181000240) (lf 13087719454) (lf 13087719454)))))) (node (node (node (node (node (lf 155659) (lf 6442999838) (lf 129749620490288) (lf 155659)) (node (lf 131403384938639) (lf 138550679928862) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510288981) (lf 698139315229851656) (lf 6510288981) (lf 6510288981)) (node (lf 8523800691) (lf 1062977065811017832) (lf 8523800691) (lf 8523800691))) (node (node (lf 13490266249) (lf 112163273736268) (lf 1108016358136594512) (lf 13490266249)) (node (lf 2056363) (lf 963882481718313036) (lf 2056363) (lf 2056363)) (node (lf 1585320401323098192) (lf 85221681168398) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17249067249) (lf 972852292208951304) (lf 17249067249) (lf 17249067249))) (node (node (lf 118209782145159) (lf 94560953024540) (lf 118209782145159) (lf 118209782145159)) (node (lf 48933703852101) (lf 918833291707645998) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789404873) (lf 140747891458070) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391803) (lf 7969885230639977381902) (lf 3391803) (lf 3391803))) (node (node (lf 1324114368157466630) (lf 1135019264605519900) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12396716473473078755400) (lf 138550545711200) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203907735787) (lf 138005219033136) (lf 140203907735787) (lf 140203907735787)) (node (lf 3342703) (lf 8781695096670051434518) (lf 3342703) (lf 3342703)))) (node (node (node (lf 7158066364012550996100) (lf 112163273637964) (lf 1062958370958917700) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 1144030862041055262) (lf 12148170899) (lf 12148170899)) (node (lf 1827037) (lf 1044920334828765192) (lf 1827037) (lf 1827037)) (node (lf 1144050110474928310) (lf 1130537662861443182) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 13758472331) (lf 109963377926216) (lf 13758472331) (lf 13758472331)) (node (lf 8523341855) (lf 1144046258022760560) (lf 8523341855) (lf 8523341855)) (node (lf 1925315) (lf 140747891392526) (lf 1925315) (lf 1925315)) (node (lf 3383707) (lf 140746883989516) (lf 3383707) (lf 3383707))) (node (node (lf 1261056275651919880) (lf 112161460944924) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 128107668906121) (lf 900815589428756526) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 1130531060825522212) (lf 15906726091) (lf 15906726091)) (node (lf 3490125) (lf 7305649324896429572116) (lf 3490125) (lf 3490125))) (node (node (lf 92919941079177) (lf 1144052852273938460) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132995510293) (lf 1080980471016194132) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856946225) (lf 138005084799044) (lf 62129856946225) (lf 62129856946225)) (node (lf 3506557) (lf 7969885242734605287460) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11074117765) (lf 98967590559788) (lf 1108015258624950340) (lf 11074117765)) (node (lf 100617327796375) (lf 94569275064364) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 738675560435449868) (lf 6510321749) (lf 6510321749)) (node (lf 1007731) (lf 8707529810309797806088) (lf 1007731) (lf 1007731))) (node (node (lf 9597722761) (lf 109964249792584) (lf 9597722761) (lf 9597722761)) (node (lf 1663171) (lf 1080962878159061036) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1130522263658627092) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 6051198666989325418510) (lf 3490077) (lf 3490077))) (node (node (lf 303139) (lf 98967723819036) (lf 303139) (lf 303139)) (node (lf 59928820162629) (lf 1080959575597514798) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630630988) (lf 137999850012710) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3359063) (lf 9002983966861419020308) (lf 3359063) (lf 3359063))) (node (node (lf 11745452171) (lf 900814488306286622) (lf 11745452171) (lf 11745452171)) (node (lf 65426915254343) (lf 1135017065582428232) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153054011731837160) (lf 1098987171132375110) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 107214061027356) (lf 8781695104366632828964) (lf 107214061027356) (lf 107214061027356)))) (node (node (node (lf 11208302727) (lf 107214464729134) (lf 9076861042636729712710) (lf 11208302727)) (node (lf 1007679) (lf 139650057699454) (lf 1007679) (lf 1007679)) (node (lf 794719) (lf 1062934733606715404) (lf 794719) (lf 794719)) (node (lf 9445872513899808129212) (lf 972852292208689160) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5704491029) (lf 1080980471888609364) (lf 5704491029) (lf 5704491029)) (node (lf 1035945575462789314) (lf 8855355984270085161004) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6912794663) (lf 85222218039318) (lf 6912794663) (lf 6912794663)) (node (lf 3260711) (lf 8560027918612425900046) (lf 3260711) (lf 3260711))) (node (node (lf 99517145063557) (lf 139650057355292) (lf 99517145063557) (lf 99517145063557)) (node (lf 5436399631) (lf 954875283268862028) (lf 5436399631) (lf 5436399631)) (node (lf 130307497500845) (lf 16844881968) (lf 130307497500845) (lf 130307497500845)) (node (lf 3490145) (lf 1107967979624464406) (lf 3490145) (lf 3490145))) (node (node (lf 1062952877763674276) (lf 1144009971319816222) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 135804250415255) (lf 9372081013107238862932) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415253) (lf 138004682096720) (lf 68727329415253) (lf 68727329415253)) (node (lf 138546787147804) (lf 140748629082150) (lf 138546787147804) (lf 138546787147804))))) (node (node (node (node (lf 1204357) (lf 138551552344094) (lf 1071975465952673840) (lf 1204357)) (node (lf 1071961176664260750) (lf 1135017065582231582) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 794713) (lf 747682759421771784) (lf 794713) (lf 794713)) (node (lf 69826975260759) (lf 1130537662458789992) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 11476770955) (lf 117660831875158) (lf 8781713147352444665944) (lf 11476770955)) (node (lf 4094009373) (lf 1144026466813460556) (lf 4094009373) (lf 4094009373)) (node (lf 876647) (lf 85221681266702) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 1098953083654373384) (lf 3187075) (lf 3187075))) (node (node (lf 963870385950048390) (lf 112155286552604) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 48933166948361) (lf 1080962878293278766) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789388457) (lf 137999715532836) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195205) (lf 1062927584633421838) (lf 3195205) (lf 3195205))) (node (node (lf 100616656707719) (lf 1080980466318344220) (lf 100616656707719) (lf 100616656707719)) (node (lf 14430150867) (lf 1144052855897833596) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735727) (lf 138001997414468) (lf 140203907735727) (lf 140203907735727)) (node (lf 3482023) (lf 1153052356557783062) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 11275624544) (lf 140750776483908) (lf 2483101701)) (node (lf 8929043885775664726162) (lf 131948912312350) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810587) (lf 1071941932593037320) (lf 1810587) (lf 1810587)) (node (lf 974965) (lf 1130538762775740532) (lf 974965) (lf 974965))) (node (node (lf 112711552835717) (lf 12214599747) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819292335) (lf 7822203208151649861676) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 738675560972320788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 140746884153356) (lf 3293449) (lf 3293449))) (node (node (lf 1269907) (lf 138549740404764) (lf 1269907) (lf 1269907)) (node (lf 1044953874296258696) (lf 7896125293534955274286) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15772246187) (lf 1130534359360454692) (lf 15772246187) (lf 15772246187)) (node (lf 3539279) (lf 81369229557780) (lf 3539279) (lf 3539279))) (node (node (lf 92919873962120) (lf 12215189534) (lf 92919873962120) (lf 92919873962120)) (node (lf 102762974726248130400518164) (lf 1080981570527821910) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129722695761) (lf 17180876868) (lf 62129722695761) (lf 62129722695761)) (node (lf 3408255) (lf 9002902910864219226148) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1006706695) (lf 918841537910636588) (lf 1044943972181082182) (lf 1006706695)) (node (lf 135802505322663) (lf 100067236446254) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241820749) (lf 85221546786828) (lf 6241820749) (lf 6241820749)) (node (lf 2056435) (lf 675614716265152520) (lf 2056435) (lf 2056435))) (node (node (lf 9530605704) (lf 1144024267454660680) (lf 9530605704) (lf 9530605704)) (node (lf 97926090784102505085681668) (lf 954863188104085548) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 1130533258775068692) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 6051207674188580175886) (lf 3440927) (lf 3440927))) (node (node (lf 1351843) (lf 954858784151683100) (lf 1351843) (lf 1351843)) (node (lf 100344827939109294114947140) (lf 9372026949020989390894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873069) (lf 1130531060959739942) (lf 132507057873069) (lf 132507057873069)) (node (lf 3539287) (lf 7305649325995941199894) (lf 3539287) (lf 3539287))) (node (node (lf 1417261) (lf 94564442800158) (lf 1417261) (lf 1417261)) (node (lf 65426781003799) (lf 9371900864724097204300) (lf 65426781003799) (lf 65426781003799)) (node (lf 140753663525096) (lf 140750777180230) (lf 140753663525096) (lf 140753663525096)) (node (lf 12215148572) (lf 972868784883105830) (lf 12215148572) (lf 12215148572)))) (node (node (node (lf 13355835527) (lf 900827139535339566) (lf 1098997064119550032) (lf 13355835527)) (node (lf 1548467) (lf 117659959361622) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 1130537656284774412) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902529086) (lf 972852292208853000) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 116558232961156) (lf 1135024766928781398) (lf 116558232961156) (lf 116558232961156)) (node (lf 1035945575395639430) (lf 9298113870836938735660) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 85222218137622) (lf 15638257831) (lf 15638257831)) (node (lf 3375405) (lf 9076536752677232869390) (lf 3375405) (lf 3375405))) (node (node (lf 125906229502117) (lf 117659958689820) (lf 125906229502117) (lf 125906229502117)) (node (lf 12322920488879407054918) (lf 1135019268364009548) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8855504637150434525356) (lf 16844980272) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3260771) (lf 140747555242006) (lf 3260771) (lf 3260771))) (node (node (lf 1062952877763625100) (lf 116560312827934) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9076798002144061571222) (lf 9372081014206750490710) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664576181) (lf 138005219033168) (lf 139104664576181) (lf 139104664576181)) (node (lf 11275624478) (lf 108856349327408) (lf 11275624478) (lf 11275624478))))) (node (node (node (node (lf 1204359) (lf 107213927809068) (lf 1071984262045827120) (lf 1204359)) (node (lf 167129056133164) (lf 112156629106718) (lf 167129056133164) (lf 167129056133164)) (node (lf 14564376788) (lf 85221278515208) (lf 14564376788) (lf 14564376788)) (node (lf 140204310323415) (lf 1071986464089030764) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1155085) (lf 13087703136) (lf 9076870070726705397868) (lf 1155085)) (node (lf 1548461) (lf 117659019247702) (lf 1548461) (lf 1548461)) (node (lf 1990885) (lf 1044920335231418382) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 9076861008551869251592) (lf 3293443) (lf 3293443))) (node (node (lf 188437) (lf 131948911771676) (lf 188437) (lf 188437)) (node (lf 57729796874249) (lf 918834391219273774) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461608) (lf 1130512369127571492) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162439) (lf 9076861011850404134926) (lf 3162439) (lf 3162439))) (node (node (lf 127005875364007) (lf 1080981565829988380) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430134419) (lf 1144024268729729096) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017710) (lf 138003205521476) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3449251) (lf 891802890870849572) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 131954482937968) (lf 130849266335812) (lf 4630618117)) (node (lf 103915996881045) (lf 1144046255204073502) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826971) (lf 1107970729612066824) (lf 1826971) (lf 1826971)) (node (lf 7852597337) (lf 7305541231908302716936) (lf 7852597337) (lf 7852597337))) (node (node (lf 2080497675) (lf 138551552819324) (lf 2080497675) (lf 2080497675)) (node (lf 2105533) (lf 9297942734051098345516) (lf 2105533) (lf 2105533)) (node (lf 7047258181) (lf 137998641790996) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 1153030365653811212) (lf 3244301) (lf 3244301))) (node (node (lf 10478164998020038606868) (lf 100067101212700) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 630859) (lf 9371864819434403758126) (lf 630859) (lf 630859)) (node (lf 68726792478797) (lf 140754334023716) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227987) (lf 140747421024276) (lf 3227987) (lf 3227987))) (node (node (lf 127554691580040) (lf 117659019165726) (lf 127554691580040) (lf 127554691580040)) (node (lf 121510599237781) (lf 138550679928928) (lf 121510599237781) (lf 121510599237781)) (node (lf 13577312605488510992464) (lf 972886381565771846) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 112163272884259) (lf 1044925280483409956) (lf 112163272884259) (lf 112163272884259)))) (node (node (node (lf 1543626759) (lf 94568939520044) (lf 1107994367903793222) (lf 1543626759)) (node (lf 1107989974220161174) (lf 1135002774884286510) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241755165) (lf 891797947766325260) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675347516) (lf 9076473698983914684424) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10134659219) (lf 112161125564492) (lf 10134659219) (lf 10134659219)) (node (lf 1630279) (lf 1135007173199233068) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 140747420688404) (lf 7986815079) (lf 7986815079)) (node (lf 3178789) (lf 7969669057857863204878) (lf 3178789) (lf 3178789))) (node (node (lf 1351717) (lf 1135002771930857500) (lf 1351717) (lf 1351717)) (node (lf 120960038027404) (lf 12215287904) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104396091621) (lf 1130534359494672422) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473755) (lf 747680006884605974) (lf 3473755) (lf 3473755))) (node (node (lf 59926672416781) (lf 98967723819038) (lf 59926672416781) (lf 59926672416781)) (node (lf 103367511432038939215151126) (lf 1080976068271931468) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896979) (lf 118757658394704) (lf 7986896979) (lf 7986896979)) (node (lf 112163272884252) (lf 891803991053746214) (lf 112163272884252) (lf 112163272884252)))) (node (node (node (lf 7305658333200028598407) (lf 107214061436974) (lf 1071984262045827152) (lf 7305658333200028598407)) (node (lf 1564851) (lf 918844286421270600) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 698140415144149006) (lf 8523603999) (lf 8523603999)) (node (lf 141304358953183) (lf 140746615717896) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 116560313360516) (lf 138546787385411) (lf 116560313360516) (lf 116560313360516)) (node (lf 57729259987013) (lf 9371909854331165917228) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 1130531059885998102) (lf 16577781959) (lf 16577781959)) (node (lf 3506479) (lf 1153012773601722382) (lf 3506479) (lf 3506479))) (node (node (lf 8412526040113757855906) (lf 139650191573020) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7583965261) (lf 1080980470881976404) (lf 7583965261) (lf 7583965261)) (node (lf 1957999) (lf 138004279394352) (lf 1957999) (lf 1957999)) (node (lf 3211625) (lf 1062931982679932950) (lf 3211625) (lf 3211625))) (node (node (lf 61026184060943) (lf 138550545711134) (lf 61026184060943) (lf 61026184060943)) (node (lf 1777753) (lf 90170356359204) (lf 1777753) (lf 1777753)) (node (lf 139104664330421) (lf 1130533263338471512) (lf 139104664330421) (lf 139104664330421)) (node (lf 12080930846) (lf 17180426288) (lf 12080930846) (lf 12080930846))))) (node (node (node (node (lf 1335435) (lf 109962437656611) (lf 140753461166128) (lf 1335435)) (node (lf 167133284016172) (lf 963886874261880862) (lf 167133284016172) (lf 167133284016172)) (node (lf 761939) (lf 85221278613512) (lf 761939) (lf 761939)) (node (lf 1144050111280365782) (lf 1130538762238869612) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 42333143932933) (lf 138551552802940) (lf 42333143932933) (lf 42333143932933)) (node (lf 16980091053) (lf 131952670539872) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 1130534357884059662) (lf 1990887) (lf 1990887)) (node (lf 3449251) (lf 7305649320498383061004) (lf 3449251) (lf 3449251))) (node (node (lf 172041) (lf 95668786282524) (lf 172041) (lf 172041)) (node (lf 99135754527527676485861384) (lf 1080963977804906542) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992018976014504) (lf 137999715794980) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3424585) (lf 7969669061156398088212) (lf 3424585) (lf 3424585))) (node (node (lf 8486322024707362447522) (lf 138546787385372) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 46734814781461) (lf 1080976072969683020) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144045712696983726) (lf 138004547862596) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3391869) (lf 90165322743844) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9463472261) (lf 139651064332414) (lf 1044953867785797700) (lf 9463472261)) (node (lf 1098981675319574676) (lf 100067102228524) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056395) (lf 698136016963354636) (lf 2056395) (lf 2056395)) (node (lf 1693418338862825560) (lf 8781289765007005958152) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 9961448981879698046982) (lf 954873085252239432) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 581699) (lf 918833291573428268) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1130512368053829652) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 140746884251660) (lf 3424537) (lf 3424537))) (node (node (lf 10551960965571011592206) (lf 94564442800156) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1053954476615417994) (lf 963865984212058158) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129722466349) (lf 137999849914406) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375445) (lf 1044916484390387732) (lf 3375445) (lf 3375445))) (node (node (lf 90068884478223274941366282) (lf 139649252048926) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098997070630109332) (lf 7822338331533634011208) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507192107241) (lf 1062958374113345606) (lf 132507192107241) (lf 132507192107241)) (node (lf 13087604764) (lf 1107975676206120996) (lf 13087604764) (lf 13087604764)))) (node (node (node (lf 4764917767) (lf 1135001675037114412) (lf 1153040265150922822) (lf 4764917767)) (node (lf 516157) (lf 112162267005004) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 972862741059141644) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719085) (lf 7305658325498614562824) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1220629) (lf 1135019269370642508) (lf 1220629) (lf 1220629)) (node (lf 98531217821732469624815622) (lf 9298059827641410191404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 738675561106538518) (lf 7449927751) (lf 7449927751)) (node (lf 3326245) (lf 738668408778031118) (lf 3326245) (lf 3326245))) (node (node (lf 1315106069256880132) (lf 117659824472092) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129757137707148) (lf 918844287226576968) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104396091565) (lf 1130538757541249062) (lf 139104396091565) (lf 139104396091565)) (node (lf 3375457) (lf 972859988790083606) (lf 3375457) (lf 3375457))) (node (node (lf 130303739125901) (lf 963865983540641822) (lf 130303739125901) (lf 130303739125901)) (node (lf 135804653084887) (lf 9372081008709192351820) (lf 135804653084887) (lf 135804653084887)) (node (lf 16309182643) (lf 138004279394384) (lf 16309182643) (lf 16309182643)) (node (lf 6442999836) (lf 972868784883367974) (lf 6442999836) (lf 6442999836)))) (node (node (node (lf 13490004103) (lf 1144021519413788718) (lf 1099008059235991632) (lf 13490004103)) (node (lf 1466539) (lf 1080973873006903368) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 747682759824424974) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099197104318) (lf 8707754990291166740488) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 5838725143) (lf 1135039060579942512) (lf 5838725143) (lf 5838725143)) (node (lf 44535120453641) (lf 9298239971626505338924) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 1130534358420930582) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 78070694838286) (lf 3244337) (lf 3244337))) (node (node (lf 1368103) (lf 1135017065582231580) (lf 1368103) (lf 1368103)) (node (lf 53331750395977) (lf 1080981570393604182) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735147) (lf 138004682096688) (lf 8523735147) (lf 8523735147)) (node (lf 3195245) (lf 8707836062781040951318) (lf 3195245) (lf 3195245))) (node (node (lf 91277957943849737030778894) (lf 116560447045662) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6510288983) (lf 698134917183275016) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513849524) (lf 1130538760896692312) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 109962102112286) (lf 1107994367903711280) (lf 109962102112286) (lf 109962102112286)))))))
set_option maxRecDepth 524288 in
private def p36812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47be15e803105a547b62928598a3cf16fc2748598834b3edc0d291e71f4947ae2df8598a3cf01548e5807b0d5e1d7437491e723d3470c7c951e780aa04947da91cb00f61aac3cd870f23960afc26391e11f3e0b4c168839b0682479c7df862f1f7a3f0432f91a9a35215aa8f3d1e50232047c7a88f2907ce043a8f2c251236d478e2ec865f0bf547862e28fc0834b3edc8d381a4a3bf07d47cc51dd8d861b328edc1c9051545be8b7870ea34f473c8d351d98292475e2728186a39f13b4162832105d506967dc8fb71f4a469c02a91cb00f61ac4384871d057e06947df84e305be0f1402a91cb00f61aac3cd870f057e105c3c3c39b05a63e7a0d2c055239601ec35887090f0e473c7c981a5236d16163d0876108fd0696277815104a20f9c0d2862303e219ac7cc8fc10cea3eec29185a709be16128ead1cb23a701ec8e8c6af0eba1ba48e151cf89ce052402a81870dc21e6435491cd80f6472e0188f9ea3933eec8e3c5c31f8147160f98184a38705242738186a38307c406251bf808a451a8dec2bf09c60f1c16f51bba1da1c628dcc073236f04647a851b58eba1ba28d9c43306a946c62788675230212942cb43dd87c20f7422151afa2b21dd28d6c1f5030946ae2b691a9894a17ea8d3c1251f690fce33a8fc087e30fc421883f2a34b01d488951a3805e00ac75051a189c60f4416f519f8eba1aba8cec0650111096e27b806905d9096612c827704b5466e264851aa297051c8a550eb8bf608a42ba46bb829243aa05fc14903e6061405f86e50f221aea8ccc3e505d9465e007800b02114656005810aa1d7136c02e818685cf0b14173424580de0baa120c24504de0902301c07521d504461f182e6821b044400b810c82eb053c02381748bff035c07645758c06125c2ff45718aea12542b851938f4a1bce3c786f2a32317642fe518f855e094a8c6c0d70215462e384877aa313136426d8fd682bb051c01a81d902b9189e06b80f28c47188c24f8626a30f401c80485a3200946160a884f90349460e1559108a30313c433a8620a2ff188430f825107d945f61c885e0a2f7054c0e18026a2f300642575177857e018416f5175844a0a2a8b9c15109ea12ba8b8c59d0d51457e17f915e8db301ec36c916f8f361aaa37fc7910dfd45b6282818522d716743ba51698f321bea8afd15f00f61e643545167862e0bf460e5165838208228b1c5eb14c11d0e3cb8742a153190c8545161895e193c2ed8442a2bf052437081868f3f13a428b469d8f3e1a743cac76109011a7e34f8794a2bb112c32a515b857a0b4274dc035007a3a6a8acc7990e2d455e217844106ad45560a3815c8caf190c32b5153841216628a8c4e90a29453e15e84b706120b428a6d0f50db5452e25c803902bd45262fb8664a28f035c077514588b60d5a8a1c64d08f2186c33e5141825a0a8c05e8142a27f1914305866ca27b0a442a2865aa2770ab433f513987ae438c367466788be199a07bc64b0cca199c2ec84cd095d03c6078800f01ed1a4e00486930d210bbe03982eea26f120c33991358f561d7a35fc7970d7d0bbe16283e909ee0bba899c2b30d0144c625c815ca25f0ac433d512d8772105a895c3e305d944a6116828aa24f116c1ad5125844a095283cd12520d218d483c51258c7a18cc8385123803a042a087c0d7021d1a063268680a2430e3c2214c9d993e327422147138eba1c4a88fc79b0db144762ec8624a1cb13b488d46df81ae012411c80f28d371a6c36f409582620252365d0e50d950ba616282e8a2370b141755113858a444a88cc459089a2bea885d10b0d9542b62bb820e8da31a8436846a78d4e1b2a32ac6430ca91cb6856872ca22f14942ca51158c9a069427a84f90d01444e27d82eaa22313e40d1510f82a2069206dc0db0211443606b81088e531ca4885c7ad0ebd44260e0820ea20f116c1de5105858a0bba881d0e70905440616284fb05dd43fe0a884fb034943f62b08358a1f707042af81eaa1f30e3c1e050f78e2243d63c886b6a1e71eb439447818f221e02878c5d90bf543be3258666a1db1e6c38750eb89f6068a002c005000212f42a482d10f021e4438847478f5a1d1a874c6c30ec11a86350872c8de31e8437846a78d4e1d7c24150e7a14e1d82872c7ad0f391d363b4874ca1c71a7c3a550e18e261d7436e50df88be0d7286ec297217d19ee326867aa1b71c3c3cd8776a1b314942b650d789e2434431050d58382082a869c4eb0a29147e24986208a3b1474249851ea1a3127c2528594a19f124c24a8594a19b1a8c3d350cb812e14cc85f50c9854e27ea863c0eb07851e36350878ca16b0a3c85a50c58f561e72861c64508e615e433650c182a6055414550bf838207aa85ec271041542ee325829f0ad219a23b5c6430ed51b0e3d086c2a173058414d81e4a16f0b1c1648442875b0fec1c483ac8f171e2c2de50b588b214f432d50b3844a42c60e0829b051542be0958459026d1dae22c86588df31b5c2cec7990dc1166e2cd849d0b391a9635286f88d1f1a3c3b58490a15b1e3c3d846f58f5a1bd2855c0d7004d42a62dc865b0f171e2c853c7a10f3d42963d686caa1471ecc369c7690da51eae3d687aaa143025c0f5509f8536079a363c4910eea1e643b546a38d461b1a84ec37d08ce120a243c33906a91216243841d0909426e29882850885) (ReplayFast.packedGroup 6 0x1bae38486ea8ef71d2c00384d9057e18e43198fbd1f7e3f041dc85d91cba3ee48e486eb0e121c743bd82df0a0a0f142d183a71f751c6600384d9057e0b7c1e28718a2db18cc7df84f907ce09448d6474b800e12dc7cf470f81960f721d3c4f1238d0e7e0a481f50b5645b2169d16b0a090b4601d82bf0dc61bac3cd87090e1e1c7416882d305be0e9c1cf846d066e10943a583d6a2230544128911097230f445c851e18666446a088c4f702211d063d0874087bb0f747cc51d5829207e40c251cb857a0b4a0c3c149030d47260a484db030d471e33a861ea35b001c31c86250bb23ef272ec4cd23c50f7672e812507b9347e0a491ac87bb0f747da8e5d1a3e0f7472e8119023e3d447948073231946e61e991b7884a1d2e3a587970ea9468e26d91c49a3f0f948db4719800e18e48968fbc8e2f01bc8824585896e13542d5850487bb0f747da43e18b0a1d021eec3dd1f2639747d28055000e0c1426c82bf02323d441f083e7078a3efc8fb82de87c3001c27f832d08310f760a88fa51cba0154003830509b20afc1f083c505be1c5c3cc8119023e1aa47a88f2900e20f7420991bf234601ea1f0cfa5000e397418283e109fe0cb438c4d1b8a4a19d42ca471982a2001c27f8d1f1a36208431c86331f7a3efc7e085d909f2187c33b86751f7616ac53f85c9099a105425783b1076a149c22143e1800e13fc0dc43dd81ae0f8402a8d1f1a36472c1ee90b70e3200a48d18091004d46663bc86af8eba1abc03d478780ea440238cc00709b20afc1828419078a0b7c38c879b0e1e1e1c20d518b8d62462c2825137a3161ac27dbc5b10a093a8637584910e121dca1f9c07323310ece1d9844285d713b41628ea0834b0b1403983e905d9001e0038fb709da069417882c507e601a41754ea185e20baa1f9ce5d000e46e400381a505e243947db410388d244da003cfa5000e3a8472e80631dc63edc08183f2a2d304747a843f3800e3a8472e8fa500c63b8c7db916907e63efc1b68fbb241606941788fb7238e14528b4c1a505e23edc8b4851c87e7001c7d28ea11cba018c7718fb72392143c1b68fbb07e6433a8e4c0071d4239747d280631dc606941788fb70a2a45a61b691c88eff1e6c3bf4ea1a3aa3e92373c1d7097a0d348f246e1a2d2086235ec0c503e20862245c14923f5001e0038fa483470104044400783463e4c273806102920afc7db8f9923aa397400392090932126c2498495098e3e7c7dc91f11dc607cc0c286e30dc21e6c3cc870f0df6478435e848b1e52035c020802706da44347dd90cf0b320ac40e3820889173e7c258848b00760b5235ec34d23fd040e274836d1f75001e0d191d51cba3e4c7cc84e700c206947db8f5123861b8c373879b0f0a1ad435e9209098e3e7c7dc80cb1dc63a8405f800705b2040a750c0cd1d4202dc01b81d7069a028a904c1a31f2601847cc91c30dc21e6437d91d51cba06941788fb701963b8c0f9836d23c245447dd51e18b423edc8f082191f72075c8ff51f1a3aa032c72e51d5a3aa06920d1cfb72412068c7df91f1241713243178fbca4133d447db81a505e2046472e81ab241202228f8cfb709de069417891f10a351c163d6870504d5068e7db84ef02a2069412881a323e306ac72e91d585f23e7a8e6c2f1011106967db81a523aa01bc77180691cba01cc7a880751f26013400d91f11f320c8427691cd0d5e1d7437491c509ca04447df51d5834a47547db51ff819a3a828e2c149238947f62ec861e891713242458f9ea3ab47540328f5123fa019c032832700fa47fa902c3c92409475672e8fa5009a46dc03891d51f2547d626385250b7e15ba3c3d1f50f0d481615f84e7240948260208691822e3ca20d2c1a51cba3edc3489207858a13b419282ea8c07054430143c38772106a1dfc3bf08520f0a8dec061237947f608e8fb48d6f0a5c0f24691834a39747db8fa523fa1adc1938fb5023a3d440668ea101963e64771869102a213bc0d182510c6a3efa35bc089008200fc7948ea1022e3d440658f991dc61adc348c6911f251ade27786b70962146a8fec1ab1f2647f47cc5205a38644ac16f51fda40a3d4406691fd1d4148162738061057e470c37580cd01961c247508ee30e3a022c05f80ff05bd480e24a8598a40310e421983eaa3fb47f4348c4e700c2052415f81f30116061437186eb0f361c24348871d05be0f148c6810b1e5203440198008a3ff3e4c0658f991dc607cc5348a51231e0abc13f82088d6f3e7c01b84ef057e146c2638fb9069a0b4438887910d6e3e640eb80a3011647f60658ee2a3f7061410e9169a2d21b828fcc271041147d61dc91f4a37b46f48fbd12b23b147962918548a3bf0cac28e519989da0b148cc51cb876e106a8ccc321233146d625084a3004d469e15f91a1238644ae8da871a89170ea47de424f858a13ac190912a834b3edc0d291a709150926124824f0515122e24684891f4a015424584ef09d23e4c7dd91cb00f61abc3ae86e923be0612245cfa523ca3efc02a848b239601ec35887090e3a46847a8848905be0f1408f918d1e5147968f28fa4a3d316fc8f651e580aa122c24491cb00f61ac435787090eba1c7437482df078a47a48f291f59f7a13047cf51e58bb24794312476d8f361db424851f382a2068a8f8c11b1f6906967db91a70349475e0a4805323ad)) (q (ReplayFast.packedGroup 6 0x456a3d0c007017e01fc76387a11f3a0c9c7d3805902920bc40668f27023a3d3a793ce9f069200dc04582bd231a3c9c1d282cf0e1a426c3464a9988022a623d0cf9705e23ea43d091f7227a16743ba913124223e82763c323064a3b1c8b65217877603ca90ad0cf0f3d484e27484c70b7e145a8b6cfa700d245b2763c0691d8d484631e8fa89f970d1c8a74fa19f420c8c7ce4ec786d23b1c882863109ee13cc7e5520f874a0b3a906c2b10515482e032918ca41313cc882516d86d244142798fc4a1771ce4360509b81a2042a7e3c087017d3e8e89e85b521753bb677691fd1de13e561b4910509e63e52763c369220a13cc7e340bf800e426c7d180bf00ce45b4767920901120104763520980ce1e6c77081ab1dce3b7426c91f18b6a47c43bb90ed019a3a648888edea3e344c476f516d800e426c05f916d00ce1e6c1b391f0a3ff03a406e5111806e44428fec5d9074d45b6033879b23f902fe7d1909b017e47fc8d08ee11db6139c767805d1f4a1ba438d82df079245b28ffc00706ce47fa902c4c1239547fe84d80bf23423d3c8f8c41923e102fe7d1909b017e3b3c0d891faa347436c1664a7b830e44ac16f40bf9f46426c00391a3036247f406683671f523e447cb8e9f09b6022c53d80ff017d47f61b38f4ea3f729ec07f89b09d8f045c7634fa388323e8a85ad0b5000d47de26d84e71f513e8e7d18006a3e304747d351e38b8614528e4c4eb23f9471e1d48bbea38712248ad51bba3760b7a8d7c45b235b0ef48d5c43906ad3e8e3d680690f323e8c7d083091f85469e2da8a7e9f5b0da41b38faca34701a417451a180d21e628bfc33b0129345e68a8d17088545f634b86e8a2db1064772516b8692456a8b4c0650215457e8768edd0eee16d489851498b3a3e928a1ca7d14ee0e0c53f5141a1b644c285dd16b226142d685d90b49f470c4c1838fa2a27f44c425b803b0eee43b48e5513d80b2468a89dc4db030944c625b850485db13cc17651158b6a16b47e3509b8832426a863d12b1f49426e0038065218e0d9c7728123231a426a863c2e9231a431a888c349229d43fe7d4863d1f4d431e7d381231e4d42ee17e82f31f4542d67d483091f39426e1b38ec69f83434430f4fbfa19e45427ded0d1074d3eee1b383651dd51bae37581849f6f13d40d047ad8f5a3e9c1798fa08f5b0c1c17d8f9c8f433e5c2da8fa88f3713ec176479989da0bb2272c4e522bd1e5e27c917e817f016405f439f89b60e7a3c8c4b31f6d1e3e03092048f0b054488a47738ca2426a3b8c04f23451b9e2d386e68edf014c8e2476980c2469a3b3c2bf23411d760a391308eb7190c89e47598c9645223abc46f227d1d5622d90c6826f04ac09b413d825a04f20a1c12d02851976321865c82b7051c0ad4159828e05620afc14702bd04e60958138827704ac09d4133825604ca09ac12b02690b3615e82cc859f0af416742d5857a0b520a2c12d028905060968140827f04b409f41818292060216fc2bf05bd06160a48184830705240c1466f8c8a19ba338c6450ce119b6322866c8e17190c85a46598c86196232dc6430cb519ce32286728dab1c2c36a46c98e161b2239bc7690e6d1c9e3b487668e131da439342238e12088a34cc7090d311ac638486b08e031d7438046978eba1a5a38dc75d0e351ae63ae86b88e4b1e3c39247218f1e1c8238fc7970e3d1cd63d0873484d71e8413547238f421c8a39cc7ad0e711bb63c286ec8d2b1e1434a41bf8f2206fa35ac79b0d691c0e3cc87028d1b1e6434644918ee612423a9c77109211d463b78490884b1d6c212473d8eaa109239dc75708491ce63a884248e6f1d6421247358ea610921c6c73d07191c1e39b838c8e071cd41c647018e760e32376c739071909ae383826a84471c0c11146958e02088a0dfc6ed037d002634a80088d1b1a3400446978d2e002234cc69900113ee632f84cd23553ed6252856c9f4b01848e14245858a09127cfc64f22f9057625f815c9d3700e474d46678c96199a7ccc47522813e4e326913a81bb04bc06e45e18c9e17820e6c153039919f6326867c8cff193433f41a182a206820cfc151033d0cfe163833e82fb053c0be417b829e05ea0bbc14f02ed05e60a78178833b05440ce45318ca214c2332c64b0cc9198e325866285db0b14176422f82aa08ba334c64b0cd11dae149876a9ea301c488841a589ee0692794c2b122853b8e03a90fe8e1f117c85d42d180b6018476d41ef84fe09e412a4007800e3e94168805b0e1d001e1ee81ef000e3ed419186909a3b16842ca470f8e1e3b8a348c3e50831001e31e800683df0f747a88d1d00ce07bc0658ee300ae444c16841ef9ea204747da83dd05e20c8c348805f1f4907a60f4827103dd34767a88f9300ba347417883dd1f2601741688069000e13fc08b8f290362068a68ec69122d23ed23a5c06922351a461ee82d1000e1d2c12d8fbf09ae34647dd86911f260e7c7cc4d1986461dee034871989e6446a348c32300d2444a12dc323058a0f8c12d42d1800e3e947dc869101f2001c7d284d91a3a346431e86331f6a1d2c7cf87191f261dec8e182d11e511c66003863d22da3ed2348cf510d223e647d280070e323ee617b8f9e8e33001c7d284d90c7a3ed438c91af0e96001c31c86331f6e3ef47df8fc11f720ee472e47198e323e92859c2af2165) (q (ReplayFast.packedGroup 6 0x3e7670f821d05e23e5c7ce90669f2f01bc38c4f17843a1dec74b8f1721220bc438c8f96a1233c5c10e909120ce44762799105247a48aa848c77b1d2e424488e509987524812848c21d1e2e387c1db8feb244a035c273877b1d2e014c0858a7b878a29ea840c6af0dd13c5e70f806b24490ede03683b69c3f42643bd8e971e2e013c823803100f61aac8769091244a387c24491cb22b60e6c8df8ec30692420270fd0990ef63a5c78b804f208e00c403d86a90b3a387c7f591c52035426684c86a90b3a1dec74b8e1f1fd63c5c027901b03e6060284cd0470ef63a5c188909500623c5c027920ea1231dec88e8e969f63011c0bc4faf87ca441270fc77b1d2e481c3bd8e972036387c7e4802f1f5e425478b804f241e1aac88f91cd2132049408f90911e9a0ee482391bf098a3b9c7614e99a08e131474c4e1f8ef63a5c7d790951c3e38740d4922524623ec2920c047019d48fe02484d1047205ea7d7c77b043a13d47d7906700ea13fc882911b066648f61f29224a4771d241e9523989723b9a91bc07b246b1aac919d11f02bd48c6024911ca45f1bfc10c518b89b20c1401784b9231548b629681cca44b3eac7c65211897213542d58fa11dcd425e015804f00f5087691292111d86425c10e909509aa42042d483b3208d48ae848877b024a3a5a914c02b00f5489e01584d50b52462e8c5807aa44b087484a877b1d2e0c5c84052238682456a910c77b00f63a5a90fd1bf07363e548e5521181923c5c9089096a43b1dec90d8e969f8f01ec355911f03a6056210ed097043a419c1b290808e77472c8ad844f07120d44392873a843b1dec74b821d00a23eec7c6421d9f8e42043bd8e97243a486c10e521d8ef63a5c1859046843b406c84b821d210201bc3bd8e9700f61aac35490ed0b3a347c7f5921f243a3b0a90fd21f00923f248b59046a43f387c70e904722d63f24777c1a91ddd347e2708d1ea43b032410ecf170ef63a5c10e921b8062411a90cc4c90a2908763bd8e97009e406c907909703ee1ab437f90810b5a0872908c3692101483e3bd8e9700f6049408c90911f1a0fcc7cbcf9720cd481e08c8f8ca3ef01cc87251f18682478e262915aa20313840159100a39b130c0af516b898a45aa8cdc3390a6145b61128256a2bf472c8a0c7150d6201ea88ec11f1e993f1e7e38f4ca20307e487fc07b21ef45c40c24fc78ef63a5c08a81211f1a0fcc8484fbb8ef63a5c1f9812521213ec60388eee9f571dec08c8e969f4713ec0d04f9d8ef63a5c7cbc2ff21013b962da82fd0a093a7e3468d198d66028a3bdcfa321023a7c3bd83271dc91dee84a90812036411c3bd83090b6a0ecc7cb477b9d3e1dec84a84d509b2425c68c90668ef7420474f83271f3a3fac27384e120ce1dec84b4f9d9d3e0c9c26984891c3e387403381ab1f62411c0d1919b1f9200f47a6824121323b3c1d48a5d0dba1c4c16a837f14c53b9e01a81d322a93b3e01d815e9d8f0c9c02181ad23391d0e02e81868e7b1d0c39e4e9f9c3e38748488ec71f92010c7d580691f3a3b9c84a8e9f1fd6180c7dd84fb034242cc76781789f773b9c84a8f9d1d8e3f24021909102f63b3e268863721313a7e7d58fc71dce42547dd8ecf1d3d426e249911a9f8f3eac0348f9d1d8e3f247e1c04301113f0614d90be9dcf3b9c7d54fbd815a0d627ddcfab00d23e747638fc9008647327cecec71f9206b47ce4fb780ce02227d8c1ad0086019c7774faf9e2e0d9c8404fad899605e27d5d08120ce0d9c7d1c0cb1e2d3e767ce90949f43447c3bb85049f3b18f48484ee586ce3b92763d047007a1314848901b0196033478b90811d860c1c0e9834901163b1a7cbc0cd1d853d3e01e84c51e9e3e5638a869b02bd3d3e1d291ca9d9f0bc41929047212a3b3c8404ef189d2478a777c4ef09963bb68f981a102f642cc0bc4eeb84f207aa773c069240d3b968338ee180d2439276fc25914dd3b3e26d80c71d860ecc2da901a9d3f42048238f1706be406a74cc03d02bd0d7e26d8fa286b30d64215835e8f4319d47de47338076483a1dbc2071f6d0ece8a0911085a30edc1d941df89f2094488e40bf83be0b4476780bf023a3b9205fc1df017e3b7c1938ee7000e1ccc77082f109b203343d08e9885a3077c3998ee105a202fc0038fc71ea23bbc74f86351dc93a7e7a88eef09c6033474c82f1064e3b9c76f87a1a2be44421c3c75f0901077e003836705a20e1c0d58067019a02fc19282f1000e3e7474f83490f423e5c79392131f55023e0ef8529011d0e1e0038367070d3ba615482b89dbb120439a87609db7089411d473189f206821c3c0bf1db60c8c1fb83870e62001a76dc73321fd2a660e484ae8f4344047d6473385a2019c88047318c6618e47d88faf1f6647f47d643fd8a5a023e04781cc870f0e1c7d483271f4d0e1e19183251f850b463d08edb000e02fc7a78ee109ce3b7417882d11dca0c9c8f88ee685a31e8476d8007017e3f1c7a78ee105a23b747748eeb1dce3eec54c84e71dbe0bc40668e99006e0d241c387330e6243b48ac82cf07fa0b7a54ccef10b862a62775cfbb0c6218dc7768eee9dd316d42d985ad1dce3ba49098eea9f2313c47e04f4f9dba0bc41928ee71dbe136c2da91310eee43b488880cd1d311e860038367000e1e847c880691f293c9e25e808b006e075c763c0a321ee) (ReplayFast.packedGroup 6 0x314097813125c605444218026a5d34b240988c6b25cb07dc0628c3ea58f4b949638c66a5cf1104217835ca5cb074c0eb8d28a5c74b8c0fb81f31aa94b8e2208437085e10f463f92e183ea327296fc13101894b6e139828503d611042178d7925b6313a96ec0c51905113e139828503d61104217844f1af2313c96b92db86ba34340ec884d069635b296bcc4f1af209cc14281eb088204bc2178131029e2fe4013835d1aca0b141a684bd006e35a496d88bd22b6021c38a8c130d624b5a96dc2f705f235d40d68c129c3b34f40f98c8697f304bc0988e1c889f113c139828503d61104097842f02622fe40ea81d7188e053c013835d18a60b1424c8c5702f24b3c62d85b305e6237445e92d5810e144c19651c1826203140f890fe9c3b05e40a78499004d2fe6139828503d6113c217844106ba4b3c426c12f0262213442780269087213c3f980bd190e0d3461f444f825e04c422780271b3a09cc14281eb029e34a463381d3088210bc1ae884d0e570d246f0444f84e60a140f58e1d1aa2319c2bb8131058a36746df803709ce01842278d2903a613148aa872b0dad113e6a882c51b7e01842738d9d006e12640988179089e381c0d68c2b05f201ec354872b8b3a47140c291c11935113e6a882c51b7e01842738d9d006e2fe4142812904f60bdc25b92d50e261c6c8e5915b22220b7c2278343071211b439a872b06e202cc0f982090f8e028442152d589ce1de47728de09c4313fc0db4e1d825e04c40a884f5004e0b1424c84a725aa319c6ce8dbf006e4b6c6948179034e06a46158e070622015426c84b700f6467c3bc85050b4218cc2ca8e210cea387296dcd9d006e074c96cd2d91c0e367426281d3006e0b146df8817035630ac17c92d0a5b30b146df8d9d05ee1d7442588170dba021c8cf8c2b25af015403d52d5885e11041ae92cd085e11041ae81d5109e4b3e9678c53068e316a969c12518bd4b4602a911ca59b126416292cd03ae213c967c34d06963642966c12f18a6315c62384bd02f2069c0d48bff18c600c418885b109b214143bb90ed23960e6c08f80ef18814b2e6358c67096609cc14281eb189e04bc13d81311896082c0fa92c903aa311c0a7802718a60b1462b806105ee0e7a964c12f0262210c4208026a58f075462352c5808601245ff811f18814b0e07f813e8eb3117414e8758a583062c0c69104a57f028409c454d8a9a156425752bd86ea112405081390e4a4aba295c6510a56110a95dc15302a2082295cc4690c8a04ac2268734a56f0fc41fa838f08354ad61c7841307794a7611c929ca567071c10752b1858e0d52957c44906a14ab62ab854b095d4aae2f785f5095d4aa6199832b09da4412953d0e909014a9621c843307dd4a8e0a192a1a216120294fd0331d120be4827529d89a205f2108c4790cf90836108827904191d6e224922b0eb54a6e2ae8354a5330e2439c529783120962947c58f251d4a561578189252707bc1055291899605f2947c2b30cfd4a360ab81da833f13e40cf528b872e0372944c29921dd4a1e036819c83fb06f405e81fca50b15ec941c2a708ee19ca940c4791f251a9605e81fd0d4a0dc2921c0df248549fe22a865aa15b02cc856527d8dee07f20bbc4cf02ed1bde36986f6a4f70624105527984e209b41378189041619d412a5277888e101c23e527588aa1d6a1a8c33706a10fee1c483fb07ad49ce2998668a4e306548c7526f8d2e1d4a2a7c55b0a9e12ba927c46f249d49462399250a4db1ea47e4526b82c2089c11d526181524982934c475054e4942933c161047549962778514a4c715ec3395261814a009a92fc161035d4976112823ea4b710cc1ad47098c0a03e412c434f8e120d3a92cc337069d495e27a819ea4ab1eac3395253832a030c10447458d921d12928c5790ce5493e3058670828b11d405e8144a49b0794267817aa4970a4c22c85330cb549260b09245248f197c0f3524582c208f2921c5e3047d48f619b8370a46301b4013522b8f4e1c9c23e5221815a07aa90ec6d106e1464e29e870b2326076a90dc2a70ce247468518142a34313c430f472d8e5a0dba855c5830ce54246339872d06e1419e13f81e6a08f09e40f34feb88a217ac32c4fc98bd61daa59dcb3b05962ca239bc7370f653eee155820e87630ec4221472f89de067a352c6a50e5d1c9639286c48e9b1d343d94f9d89ee1d2a384c7090f4d3e360f28f4d838a15aa78bc0f90c0a095a761c18904113a662628ee69d2f132c70fc04302f11dee19291a081eb011407a421d8ef61aac88f8e9904391dee7ce921d212108767e4821d1c3e3b0c7cb90671e9a3c5c0d48feb09ce48747c6877b1d2e411c17c92211f761aa284ac06b2155406e27381849d873b0c80d50919f1a4882761c77b1d2e3e341789047006242547e484c5223a4244761511d8db23b9a84ad047223a419c3bd8e9700623d3478b82f11f1a06a491091d11fd53eee2ce81869f1b3d343bd8e9700a201547c68fbb20cd3d363bd8e971e9a015484a4f4d9e9a425688e90669e9b1dec74b921b0ef63a5c84a830509b24884354859d22b23d3416f4fab80d6042a7a6c3c50ef63a5c9158fab1f1a047c8c68f4ca457387c0368fa51fd5489601786d92471483e028807aa23b387c037911d0439481e26d84b90b6a1412902c4e90b86145a848c0c91c3d)))) (q (q (ReplayFast.packedGroup 6 0x385c96f82071aa14a8e74c86dd0e260bac666d16b1bc131ce08f8ccc8d7b039c49c40058116028a001c273050a07ac2278005000631cc0148441085e4a8c1ad8c1f019e1af460b52cf8b8630ea35ec1d7069616cc09884bd259e0bc48ad87110dfe1af2967cadb1f2e0bcc60d52a398e61104217835d03ae4b3c395c041008609cc140872a98e71104139842f05022ffc021804106ba4b1c967872b84762afa001c005089e000c3958c5718e6318c95185b109e600a40248c4118a60c442598c5b1f9643b43bb85050242135c8828c5f07c631c2639c00500061cac62b84f3089e1104217835b18b616cc951804918a64b3c620911b220a0c8495a8c5f074a31cc2e18bcca547000c62d85b300f2113c01492c7188e12fc95192ee8e57000c227872b05fe316a395c02900aa01ec35590ed00521caa977d2c722aa311a976c055026203141038c4b25d7139c8e052e79b324b9c69e4003a59e000a951c6db0dfe21be10c81f125be033a001c86f088210bc1ad800300f20014227802904e60a140f58131019e4a8c6ee8db31f2e0bc406282071a8a4b9e02984db23814a8e05981d7139224e403c81310b662b9c96d8adb06660fdc5728475018a1134951858f054e2baa96dc2f1062e3e5c6dd486f888210bc1ad800303ae01e4139828503d60b5c96792db05fe21ba96dc2d700f23774182886f865a2b6a001c005089e00a443784bf0006015488e82f9240b0bfc6c84003a40a01e4014800305e2033c7cb92da800712fc77386db21ea075c88e8003259e028a96dc42f04e619a425f8ee70dba1c4c0eb8029050a07ac6e38441085e0d746c6834d05aa17ac5745205897e3b9c36d90f503ae00a496780a30006481488e52cb824a3802902c2f1099201e40678f971de237c417f8dce90df075c2278273050a07ac220842f2596481496d804902ce0d7455f834d10dd4b6e03c81aea5b345048ad520583ae0014139828503d6481469a85c3149216cc0035205800a09cc14281eb088210bc265835d03ae290c902834d1b594b2e0028783258b04c4793c20701891e0e03c80ce8eff0d3479345d18f061c4c8ad45498196083a002c2850a9207c4227827303d6001401485d10b4e1dfc5ff804318a64b1c62384bd0432455488f86fc8eff169c0eb82190dfa1dfc88f86e702ba305c0218d108ba311042178c6b185e075c1ae92d91b4100162a481f1089e00a400292c70ba212fc8aa86db0dfe08642d385b31bc90016142827b0a92082c107844f04e607ac220842f06ba01240f88029000a4b142d392db2596075c10c86fd0efe1b9c43752cb98a60be496552db8b4e01ec35586ad21da1bfc10c81d70e57314c25e92cf22b50016395805100aa04bc96b800502164b6c972c11f19794b6e028800507ca047c3b9c125198900162d38523188a339c0eb834d00091cae02a82f125961dcc3958dc2a5970bc43958c568ee7169c0eb82190dfa1dfc3738d8d0e5713ec12245d1a58e311c69685a704321bf43bf86e71a21152639585490ba2302c139828503d6113c96585a7258e04c496d81b925ca1ab437f92e70ee54ba623592a2a5cb00a42208437085e10f4972807b00aa01440928d1719be0fcc69052e5824a04646908cdf07e6344417c8d14a5b704c451d81f70ee7031463d45d18ba209cc14281eb089e1cac96592c70b4e057436d86ff043d17462a48273050a07ac227872b25964b1c2178437088210f43b98029188e2ffc25f91550dae167496d85d11896014c68f45d18a46169c62384bf0052455488f87770dae051c008801304e60a049728c6309de314c15e92e90d1e174425784c90a1e08f456352e989ba137c6388c57049e4b4a972c4d50a0a0c4462952db84e60a140f5813125ca28ea2a4c273050a07ac227872b25964b1c96d8c47097e169c29180290a92455296dc42f0882113c1ae8273050a07ac39592cb0b4e148c96392db097e05742a4c6db0f024b3c2a452e783ee086296dcd1125b30d340408a42a5974b1c69684bf18d6057436e871325954b5e08f8cd0a59b031464e52cb98d600a4220842f06ba36841a6893922b60b549658c2f0082039c66852cb86163792395c44f04e60a140f58441085e0d7439592c59b4231ac1a681d71486059c55f522789de0682395c42f08820d74227804304e60a140f5872b258a04c40eb9227069a2ab496580c525c54b2e556843704f6068427c86810b062baa913c1d7182e4b2c69e81a109f613bc6c68d9900aa0c1425992271b214b2e0fa8a3a8e5701240218167258a1cac60b886f823e32e2421c3e304ad1cae0eb834d157d113e139828503d61104097827b085e04c422792d9029e055c5fc92d7004e0d74162872b1086075c9668c6b18a6315c62592cb0416169c0fa8c6310f206b42898bff05f221ba421c2c5085e11041ae828504f6319c70b8d9d1b7e210c1058d5103ea21cc05087c69087137c01b81a7035230ac70382f900aa01ec2d5913722611cae139828503d610bc220835d109a210c633872b1b39210e139828503d610bc2208131025e4b641ae814f004e4b5c0ab844f04f64b341058842a5b3113c139828503d604bc13d813125b64b9c963884d25d2082c0a88027259e4b1c3e18c671a52027c96c52e9a58e04bc09892c925d2210c70b8d2903ea00d46a8815125b2009a421d2c90262) (ReplayFast.packedGroup 6 0x82c96f4f27805600c46294e29835e14726f4c1251b29028e773914d01452efe2778bbe9a6b012494e4cc58b3a1dbc64b4c4189d216525dfc1a90a2d105620a886f90de307c1848c1690df0c4418b8d90882b044c984863d082a317c62d85b5261e310462384b9005e4c448cf87790a0a134c26b93072601105608993090c7a13fc0158d3510de331419685b51bae36cc6c884d900aa12dc03d86ab0d5243b48ac91cb25fe0e6c1e2841490df11042178131025e34d41ab8003099e053c984802b02262efc31e82c5004e38a4292856f0ad6073c0b18f27212e1aac35690ed0dfe4c5c43785b51b2237c484c865f1bd121be4378112a31707c496f4f2789fe375c19991a69c5311042178d3506ae044c9848bbf0c7a13fc71485b51e4e3654199834917813c9e089863d261234d471485b5263138a66eb8de51b2216ac7144d3582264c2431e918b1e4e466491c92111a6a1b7498a919f0b6a425c6f251998226001c2da91991a5a13541d98d10a333044c003863d1a424c248c58f27212e1aac87691111a21462e015813109b201549129198977f044c984863d02621684989802b177e331479384d900aa462c8ccc00706ca0d9c6968c7b238203141038d0a9e4f13fc2208437085e10f468b92252422014c0278dc31a82322c0dc83b699bf36348c58d10998b00ac27f8441085e04c41ab832d198a36346c8836506ce36846438f2725cd33160158cc51b66136402a9198998b053c0978131069222f453b802702ce2d7a5dfd309022618f498984ff088204bc217843d02620b1466f8dd71a6a34840a780271b2a0d5c199804906920ef4662897901ce2efa69ad2252422014c0278df91a924b146494cdf822618f498493130b424c5469a8d890232337a69ac00302264c2431e93131a6a168498cc2c5025e04c40a78027009238a465c8d89022a339a714c2c51c521ddc8769317222204546c48cee9c53161489884d309ae4c1c7144d358b424c54162802b0a4a170427990970d56467c87687791a6a053c2679317095e36b488891312132135c6f485d91bd94c5e0978131029e009c0248cc1222232e284bc02b212e01ec02980511b1233849628c76a62b074c91c92250db6013c02886ff043207c46c492df18ed4c4e2d08c5f261e310462384b9005e48d4988c07b00a24c42620d30f058a04bc098814f004e0124620811526233624622530f98ae136402a8c53006246668cc9130a61b311c62b918b80aa462a984cc170c7a308c5ff8113183e16d498483b2a61717042788d1aa613134c26b84d9186e306c983c3e322094c162e08c3aa60717042b6530198e234cc912921100a6013c7148d5d258a328a97fc05505bd4be6097804901dd372e2929172889f372c6e78e5d1b8d044e2278d750c7a113c6ba81131aca0c246b64d89825e0f940854113889e35d497c92fd0052313c08980431aca34346b68f952221044e2278d7525f200a46b880031826044c6c4807aa5fb12dc6b252fb82da07926c4c6ab21da00a46b284b723960e6c97d86391b0239746c44113825e015402980511ad234e467283e50226094497dc6331b094be62278d7500060a14097827302624be4013814f02a2126c25481e51a72136c97d5233a4661dda97dcd6d189e11042178d6506ae0c241d985a10add4be66b6844f1aea313c220842f058a35941ab8d6906120d2445e832d01964a8e1b38c82889f000c220812f085e04c422792a3004e0b146b48d6d06ae4be42df83651af94be66278d6506924bd646e837d11b54a8e0a78273050a0794254844f236a000c26392f52546144c97bd1570add4a8e26392a2a5eb313c0a78273050a079440a87bd0142455c41251b5825e04c48da52f386ca484c6be52f18b42145a96ec28504f604c427484ef241f082c0625101874a2a12227c44f2202304c0928d70a20335942278d71008232d41d2843d085e0ef46278d6d22ae0d240408a84889f3594627828504f6113c27484ef09da35f469c820b1ad2440460983271ada455c1a482f3010229da880c06102620be488092dc889f35940148003189e0a14139844f0082012460981e51a1a385c6be8d6d06160d948b58d690e2a0fcc358920f19c94bbe19092c79ad20d946b64e17898e110421785bf0a4a1af61ab856e889f359400184c7189e113c2df85251c2e0c9c6b6915700960d242b7816d02c6297a227ccb51afa113c0218c131ada0d9435e8d68889f000c263804b064e14542278002a547113c28a4e17898e381e2df8514889f17146c440038006113c6b24d7980a6061a35ec3f3022a3392227c003189e35e422786bd03b2381c68646bd8006113c35e8e07808601246098ccd823e32d235ec42f08820d740018c4f1af20d3425e844f005209cc14281eb0d7a304c686834d097a057452186dd03721c4c8ad82f105f243946b446bd9a1a00a40208cb522aa1b7438986bd05a9000e2278273050a07ac220842f0006319c1ae8d9d1c2e30ac02192c7199a020c6df8de106920bcc56d4ccd8006113c70b8c2b008634a46ce8c67005233349518e0706123782951c003089e385c61580431a52367463380292545333674c86dd0e26333270bc003089e36740148c671c2e34a40248c729c2f3a6436e919f1c2e381c9518dbf00aa0be403d4e179d321b748cf8311212e01ec9088c9b00a6)) (q (ReplayFast.packedGroup 6 0x44c2178e1706ae35241a48fc71d32074c0418ada9f8f21340e98e9986ce31ea712c0871031385e1798d489bf30bcc6cc4de9850a09ec84b4dc783a63442439c41501c6044c0018441050a04bc13d842f0262053c0218357236a009c3998a3b0412348443992e323da16842df8dc706ce31fa6e3c4e703e6321c17983b3192d21ce43983491a930d9c6434d2186ce30fa51dc0cb01c51cce16280e30226315c6c6834901960b146a0828504f6082464581f310e51056071812f026210546d982c50e66053c02180268e67351462d80e302260a14139827b03ca001c0e980cb0412323c0f98a3b01024b2220acd4501c6105439948bb8196323a399cc5b01c6044c3998002902f04bc0988815102e009a399c4e700c204c40628c8f238a1b8c1b6911f1bca1494356859909d246d46ee80432472001a356c5c11be11056142827b05d7032c10440e3850a09ec09886ad1176038c60f82eb1b660154793811318b610540038fc705f2364220ac113082a0bac39980e309de000c26381a90a2e17146f846ad8d5a000c2928113082a0bac39985bf09d216640718c1f1b660154793828504f6348410492eb1a89348600185250226105417587330b7e13a42cc8207019d1ab61758113082a1ccc00182f10d69038e6908f2701c6044c20a82eb0e66000c1b98d350692315c356876e9a6b363402a836506ce368464385250b7e13a42cc820725d634f23b7c76f18ad34860718bff0692305a071c003022610541758733088210bc0718d3518160d5c69091f509d216fc0a784c7025e04c46a488dd004e058c5454d498a4a15ac140843d06fa30ec32f8d1b0bc2236c2574d3584e60a140ab81e501c6044c001841505d61ccc70b8d21983633261b28c2e9177483c06746b5898e1ad2071c2eb01c60bfc1858d8c8d6b16fc8a840e385d6038c35a8c568edf0d9463546b59e4e0d9463586ad86ce4bb461f40e3822610541758733000611041428273085e00ac07181570ede07941ab8d8d23ea12361b28da081c7044c20a82eb0e66000c220828504e610dc217843d01c6079468b83650919038e071802b0226000c20a82eb0e66110421783570d5a33240d48d4100a601ec35586a90d6a16740028d1f11753326098812f029e290c413802702da297a4bccda112f2321a356c055088210bc1ab80e30056044c20a82eb0e66000c03d83650d561ab435a86ff000a332445dc1a9029e04bc09888bb23ea058c0b08887004d33260018113082a0bac39984c70262033c96e80c503e24bc410c4979876e34f245dc441050a10dc13d842f087a04c410592cc81c725e4354859d0d56044c0e981cf0056000c20a82eb0e6622ec664836501c6123670b8d2c81c70d9415f90ed039e00ac2208437085e10f41ab91f51b42456c244848d098238941b38d35193a33448e08d550352038a664d0ed03a6073c220842f1a2a0d5c6c691f5057a456c6e1848d0982347c6e38d411a6a06a465e80e3924e026407148bb8226105417588bb0e6525e608981d3039e10541758733245222ee02a80531a8234540d48bf900924b92399c441025e10bc0988c63184e37746dd802b05fe0afc02a87331a42074c692814f06ae0cb46cc8979117622f404c80270092332407186ab00f5038e876869301c60b3a690cc63184e37746dd873305fe1104097842f02623484692814f06ae0cb456d88bd004e05b45af4d218e66015417f802b02620d9403d911d1c161aac24486b5000a325c8e080c5040e3532399c3491b310bae08984150e66309c1758d99026204bc1628151004e00a46318ddd0ede34940248b25823e33223b7c30b1d311cce1758003050a09cc26387330a4a16fc90981a903ca4bda399c00321ca0c84399876f0b8a4b2a3b7c73321ca0c84969873321ca0c843b781251bad1dbe39990e506421104217835705d637a4089828504e60d240928df90b5a2a2c0d481e51a42074c5734733a1ca0c84220842f06ae000c26382eb09f60a141398c230d7a30ec31d8517186606a432f81e50ae11af62e28c3a85d71dbc1758733183e2ffc3b784ed0006131c1628441025e10bc21e8131164a14942df86bd029e009c1ab8c17009248942b78349180e0c840b18c23077a440235ec0030ede2c942df8525098e11041428273085e079435e4b258e66303c60f876f02260a1413d820b185e07d42d68c1f17fe11042178357182e0d245298b250a262cca090c1211a911cce089876f0006131c1628441050a04bc139842f02621ccc6258053260e0d5c793807b0d52167468f918b18d545c603d91711a3d4c1e3998c5b0616314a399c76f05d61cca980c11f19814b9e6f2830b1b41489600184c7050a04bc13981310a4a16fc2b7851903ca058c0a780268e67044c3b78003098e0b142208285025e09cc217813106ae1ccc8c5c5250b7e15bc0f2814f004e058c909473380560b1409781312316053c0138049244a014c03d86ab0d5243b42ce8d1f1bca368466883490e66473c6fc5225a31604c409782c5029e009c0248cb1022a048467083f31a91462e015918b1a8a34f46858e999d3243848b5518b8056014c03d86ab0d52447c2ce8d1f1a5a3a646d0476f882a044c6318c271bba35346cc805300560d24185807b0d561aa4876859d22b612243b781852316325a8d3c36d18fd46668da8514a12f) (q (ReplayFast.packedGroup 6 0x20ac6414c4789e21662615c2f100f5000e0018de0882b04bc098815100ea009a001cc471a523674217844106aa105464d800318ce04c46608c2b0616013c36c81cf016201146394cc1850a09cc098803f03ce02c236cc4c5007a1b648aa4c478006319c0978131029e011c68d8d511a4233040138d9d058a36fc03084e7188e031c61580312381311e0018c670262011c0978cc1029e009c1628c471b7d3306660807300d233e2690cdc71a4230aa6e3cded00d2371a6f6c00318ce011c0a7812f0262009c1628dc79b3a0bcc6df4d218616367268dcd1b00ce01c467cccf9023230aa68dc00318ce011c0a7812f0262009c1628cc19b7e1054623c3671935105600180c918cd000e6238c2b1982326c04b800300d61052623ccc11936025c6234cc1812e330461583671b7e01a40014cc18166025c3c14c6b8b3a060262dc0c30109314e23b8142988f018c0014c3f80de4b7a5ffc2ff25b52fe60248bf8948712cc2824a3b80da03124bccd6d1bca21ce68f8d4490e31164149865a909b294405e89b090831ccc415c369102f0d9c6e147f180ea3e8a3e2c4590cb51cce2208437085e10f46478c9d06ca322a2a4c1370d921ea432d4519a61a318a20ac11919f10d6e0428c13082a300c036851904e60a142a481eb009a30ac5ff81d70e664b3c5ff8c2b03ae11042178c1f06b616cc1a58ae68e67303c6098c2f0dc3169c356454998261b842a48c2f0b5a307a395cd1b01ed1b8628c8085082a300c036806b04f60a041298549181e304c142827b185e082c0fa86bd163d152628c86b505e21522356c1f50dc2347a2a4cc1f0a32021420a8c0300d630240368c0f00de306c3b48365186e30bc27585bf0a4a030c2cc4519810a1054601806f183601b460784e717fe304c6138c1f0b6a0bf41d98c16891b0fd41e88b1a882b02cc067434386861ce2089c4c70a31038e2d588c8810b038c0018415010a12340898ddd0356484a089c0e3082a05442468d91025e04c427f85490226010c01382c51b660bdc162812f0f7e1fc441083290d5a20a4209810b105603fc67746ad8736039c97c8cc08227123408980850a92038c6c880030a4a11042178357050a09cc21e81e51082205c52180410106290435682cb0ade291426683c08a93038c20a8151091a364425b8c5b000602142928441085e0d5c0898285025e09cc09881a703ca001c773911f0eee020401382c5093236cc2b782f709b21684898448d81c610540a88113025e04c424685490356069c39582c51d311cae3958d991a4a36ec1a4803703a613148aa82f321c2456a395c441086e10bc21e85b50ede1cac88883b30e2a136434d92391a2d1cae6c68d1109b248e425c8fa08a931524399872b0edf0bf41848d8c8e571ccc20a80850aee05fc3958d8d06ce25e2395c131025e10540a8872b004e044c2a485b5010a1234220842f06ae000c139827b069223742e082b88e571ccc0898549082a038c04283b7091a0a14139804303ca1cac88887150d3648e463d83671a291cce20a80e302a2021427a812f02620b143b780268e57010c3e28083148115260018415088210bc071815106ae021490983b702261234142812f04e604c46cc83490a920b14013804303ca34940e9872a8a93325c1b38dba891b0214001848d0a92484c6314549882a021424683b7187e038c0a8812f0262152402187328a9305446298309187e04bc09885490e67009c162836718ad15260208273050208ec0418a5c891b038c20a815118a6044c0d581a718c6311c040803d096e04bc0988027058a315c26c92331dc902160718415022621c424681a70a9202146238c6318d6314c01e84b906123482042c11301c61054438848d034e1524042884d10e61cca426c4410226038c20a842f02a20d5c438848d04e60a140d381e50a920204426408582a204bc09882c509f6009c042911a8a93316c6c88de51bba001c908830d05ee375c6d9825b0c6637b2246c87101c610540a88113025e04c451d848d18b637946ee85ab0a920b147d1802703e2010c0038adba47222ee91786da8a9312346f280e31b660db445d448d81c61054142827b091a010c8da8548891b044c071841510e228ec220842f02a20d5c142827303ca213424684fb0edf020c88d448d888210bc1ab876f091a0d240418adb05e60c246dd448d891a3632426c12f0262009c426837510b528ee0e78dc7147621026e3c04317f128ee3e28a3b0612318c0e98d24947705443e2812f026228ec39982c5004e00a46e381d31a4a445469684d50765371e6238c6318d61314690d2330b0928ee16b876f10e7074c1b28d2c90e3038c20a828504f606ac27785498a920682420cc5b03a6001a3e2cdc718a5105651d84148e67110421b842f087a315c0e98d16882b0a1443984150226000c13d82091c4a1ccc97187c5108221c491c86dd0e26444470e4871992e07cc6a648419a1607cc63d47c58a4a479a399ce2504f60a14104827310e6079439988410f8a02848ab88708e67105413d8285041234840718441025e10bc09883570e66385c0134e2584f60a141048d21082a038c0898c57189630fc0f982c5025e04c470b91b5004e389488d4e17888210bc1ab8083010229441b98a529a43105451d8e171a413a6604080269c2f0a1451d844104e621cc0f2841501c6) (ReplayFast.packedGroup 6 0x13bc00580850026000c26385250b7e02bc8b9475d8eba04a400580850022004c001802d098e1dc40058d411aaa37a48d3475d8252002c04280110026000c01684c709ca1d743b8c5250b7e13a425780af815e149400880130e5709cc21785950e5638923aec17f0052002c6f4873300a605fc03d86a90b3a347c40b897889cb139417c830b1b6513969028d8c815f15ac057856c8253047c09444b58b8a3ee20d9c4c51d9d04a6016800b010a01143b9800b239d00b603c802d10de00b46cc830b1bb900b60168d751b3200c43ae8d4d0ee236ec09484e700a601ec2728cc50d5104a6016875d1a9a014c0d98079000604a425a8d248ee300b43ae8d4d00a606cc6ba8d990062000c0988771001601bc0948c9700f6349435586a903c643b42ce80b1238a0d048e14771858a00b40d9812f02621dc46928783829e011c013477183661d740168d4d00a61dc23aec02d03661e0c162875d08291e0e6dd8ddd01921de61b38c968ee304a43aec045164904a66cc8121898a00c4098807b0db21aac0e790ed244602c2016c121005a00c46c8402d824200b40948771009a01bc6b6875d1a891dc609481211a8a014c6b684db23821d7664790810ee1191e029839e825306cc01682c5082a01149808121805a06cc09486470016011402381210f0616d43ae92c517f61de42c292d68ef3002c3bc919f00f6014408f8cab1b121dca5fdcd11197212e46d084d50a0a2fde3bb911f22951d760238bf71a22321c25c875c97ef16d40058047008a2fdc38a90ed0d621ddc03d9131009e014426b8c77194609448cb4bf7896e16d48e58bf70d5601ec0278051081631dc6c48c9297ef12dc88f8bf70ef2467c03d804f02be31ea5fbd11f096e2fdc0af8cae97ef44c426b8585223e12dc16280032132057c6968d331a6214942ec84cd22e51e0e0d981290c8e011c68692fd0192320c3aec04f246d04860d98647008a002c094802d0eba01ec0298051196233846c481208ebb06cc32380470252467c3bc875d097248d23aecd111a1a342c25b85b509b61412323c129005a0b140978131082a191c1a0875d0f0601ec35586a921da16745ff914f1a2234f40a78771004e01bc6434783825e04c40268053004e053c685475d836604a4323802d058a10543c183410d56467c876877917fe453c9038d3c8c8f00b41628415025206cc09880b1039e191c3ae86dd233e1e0e03d8053009e032463f4647800604c405881e3058a10546868d0b0b6a014c26d807b0d52467c2ce87790ee244ec8988646825300b416281b300f2000c0148031005e10540944647990e07c461f4129896a3442016c1b300061e0c2928bfb025200a4018802d1b2216d466f8cb903c64a7431c8da482532fdc3238097000604c46d9805500f61aac8768c4b0162078c0948d9098970d0470b8d9097ef191c5fb86ab00f60154622c04f0192322a5fbc0970006110421b842f087a04c4876911f17ee453c1a080b1039e078c3ae81291a2d2fde6c6873b81923522323c047008a025c32386ab00f601549724647a23e191c68886498972057a323d11f21da12dc094815f1a2904a625b82bd0252015426c807b0d52467c8ac877905be1cec323864917ee051c3474bfb800604c46b4805509b2146403d86ab233e43b488f877917f62ffc058804525fa359465a8505239642642d0839b1b023ee464d4bff868235b48a78d6497f7000c0e781e30eba34323c1c1b30f062ffc5fd8dc31b1a161425b87770ef243b48cf91cb00f60e6c0288ceb023e46fc65e4bfb812e04a402a84d900f61aac354919f21da45643bc82df188a2fec6d0873b88da136425b8ee522b60cdc39d4c4586ca16146c84bff806236846c683651b211e0e9638d7c8a3300c46b244e580a6002c01491c0896b06dc69041b3810a36fc3c1806d036612d46a08d5506ca351225ac0850f0601b40d98dbf1b8e12d40358de1010a013403d86a90b3a44ec27281f5258d1396042806b023233f225ac085009a35d46318d4d1c1600ac8b841b38366000c29280850f0601ac0368dbf096a316c2728dbb1a9a33d43b48c471c2113966df8783096a021402684e50dd2467c793807a89cb36fc3c181b318b6000c292808500d601b462384e51a821aec67544e5810a1e0c035806d009a139225acbff1bba0c146d941b380061494042878300d601b46df804d188a06cc06184b483671684042878300da36fc00c801b00f2000c2a684af099e156c1968dc7036614644928a41014229da622c4f109ca36ec62b8d4119d636cc015831721021aea272cc45005604646708cef09ca340a622cc63188a312c63883050ed112d6042878300d612d46f0c02b1c3912d6042804d1b7e1e0c03680030b82373c25a8de123a6353225ac49f000617042d08525010a013421b827b060a136403d919f0ef2167c282867d096a17647184e25886e09ec140843d0bc2197c33e4e1d82323112653cca309e237e46534e17896e456a6fcc5250cea17042cb4ded831616626e3cdc7060a378617f8ddc9b8f36ec18b8db29b7f021403c8d509b3b138468f818503f2320a6a8c06f019d34a6881865a9a43011c6904cc199823772690c4cf03c605e268dc07f18cd33e60638084998337e46dd4c9b84e610bc2b8856f099a1992639c12f0262129c254802698cf0334042482b9ada))))) (q (q (q (ReplayFast.packedGroup 6 0xb40d982f1015e305c1908c27058a0bb420a835b008a301c0238c0b182600a46178bf70b0900a6016835b015e0b140d982ed082a02ac097807502a2498400182f1182e0c8461384b70052011460380471816046c61984cd0a4a4c142b742ed982e0c846138c13183e16d41788c0f09b60d7c8988c030eea01bc2ce82ed09e630fc88281f107ca061402e8c0885db01bc6f441b3805a0d6c064802d000606cc1768c26836721bc016835b000606cc61380c905db300c60f86b506d230ba0d9c02d06b6307c60b8c13015e0b142da81b3082a303c064835f180506ce25b800b03661ddc2c28505185e135c17683e3186d02be057802d183603d607a8c1e8367447c25b8029008e057c60540f5805a0d6c1b380f4815f02bc63341298ede36cc17b8d90815f02bc094828504f6019c031820907ba36cc645876f03650f76057827b00ce0a140318209086e11040328003085e10f41ee8c8f18fe31dc17e83650ed2329c64e43dd825202bc13d8067050a018c10481b305ee0bf46c841b380fa2132057c0af1b7600b46138ddd0366319a094cd1b025106ce0318778825302bc196411b9f2a426207ac0c9180502be0168003015e0c9c35e802d015e0c9c00180f502361494274872b005a0c9c089c0c906b503d601680af064e305c60f8c1b06b60bc400183f3022603d466485d918760e9c2098e5c81eb302c01e84c5025e09cc140823d1866473436e8713239642641cd80f5180d044e193802d182e000c1ad83f318160bc426381131876197c09487150d36093c0d981cf180e0ee425a4129807a13148f191cb06820e6c8d44113986e18bc61940af8006131c057926500061ad40894121819a06ba089c0af0006131c016828504f60a04105812102520f7403192e300fa044c2758255149d0f76016811a849f00f42629154825300b40428129007e046a094c003015e131c8cc412198260484042803f233104866b48d7d00c6093a057c02d00060a1413d82810b7e02bc27784eb0a12082c090808506b6018c032825d149e4b8c4154121800616fc0168120815f000c2df802d015e04a2127c36d190504a60908084815f000c2df802d015e0486066811b9836332460f40af8006131c016835b00fa146a016c11b09ca01e40168d51010900b60648003058a02bc20a802d050a09ec10486af02360bc401691f702364b9c1ee830b06d2321a08dc5190252000c016824f02360fcc68a80af1b1a3114090411b8252146412780af000604c46a080530236078c6c680b100620d0403d86ab0d5243b42ce82cf22b647641cd84c1089d046e28c81291a82014c08d824f000600b468a802f00f61aa42ce8d1f1b8614942df84e901921cae142827b22a5146612780c9058a02bc20a851900a6013c63f451984f60b140578415050a082408d8131025e1cac013814f18e6093c016800309da47ac28c472b849e00b400182c5015e105408d828504f604c4026807300de082435792e30a32078c05883410e6600c403d86ab0d5243b42ce82cf22b61cac1cd8489096a06146b047338232339a395c03122b6122426081851ab11abe27691e88a331abc28c8d9112f200c484046af826234b46d0802f0db201ec0e786ab016243b48f84519826216b428c81cf01620d043578d1f0dd2467c03d83690062321a357cd0b1a7a00bc8a091e28a331ab468586d91a79093e03c80851aa2046c094808522ae013400c801b000600b4263807918ae00ac03d86a90b3a033c0368d411a3e370c29285bf09d2093a1eec11919dd04a609483dd1e4d093e2ca856b049e12ba1eec12900621cec6c8412987ba04a416b80c90e6621041b68de487e706a469043dd8252000c01684c70a4a16fc1ee856b015a15b21eec02d09d2000c2df85250252015405784c700f20a1413d813107e612b403d86ab21da166406482090d5e02c45df83410a32478c1ee45198006131c29284e9095a0b5c28c46af800604a40e781e3005a01e435783dd98f60d9c1ee46af80aa0b5c00186d90a3334d46c844ad803645e21f9c4e90b7e149425584ad0e55093e2928273085e389433a80f682530214001802d0252093c035806d09d214942df805500f61aa48ac859d0b3216540f8901b19c21d9c6ae86751ac1093e27485250b7e0a1413d9153242613a42df85251bda0212094c11b0252110421b842f087a093c64e83671bc9093e1b2836d191d04a602a807b0d521674042806d02520d94439412980aa01ec354808500da16747d28d548237000c01684c7023635f427481291c0d046e08d92c6825304a46b6811b1ad203249514129805a093c6b280311ada000c08d8d69025201542638441050a09cc2178085189e0d5c00d801900f64bbc1a486ab0d5235f4876859d0a4a13a48fa915b095e4bcc0f284c10352360469c85d923b23612127c11b00f20caa094c2ff1ad9046e08d81291ac9046e127806f058a02bc20a8d3900a600b4001811b1ae20c8435a8d7d1b3a1ba428c86ae8237093c039811a849f0b140578415005a04bc09880270a323594094824f1ae20fcc08dc11b19c90fce6b88d65029e343426280851e9e487c65a424f84f60a0412783f3064209744534129861635b2057c00b010a0114666800b010a011409480af0ee24b9408f800b010a0114668836d18e91dc6005875d81920212057c02d0eba) (ReplayFast.packedGroup 6 0x2f0e208840b17852f5e2a28bd6a207132c2648240a20315dc870c0b3041942f6209838f220d42be266856c82e705cc12050ad89f218927e3c6751f8d42ae0a981510415428e0ca927100d6083284cc4790d01425e94182a708ee4742848c23b1d3205e2833c4cf0ad9411e32891daa03719d41458fc7840609527d8c38f08263e8e22d83ba9f43131c28b8f95893a15b26f2cde504193d3e7938071041131de3278c769e4f083c10484f523e53c5e22d91209dcb024c9164be188162f8228fc5d90a3e17ea767c5e301be0eb246bc8d711b6009a761ce991f6208ea688c5e31a2133e623b82a7214a1eac67c4e998476134411f4e97837a320a718c23d0516055c0dd81da9c4b08f4267885a9c3b0a447f54e17836206e4033910e9c231ecc36987329c1703a411f4e0788a6039c20583ae9bf3140c2de4ded81ce35826f4c4f70c41320e2be8c829bcb13e43104de1855a1a1c15c465d8d9219726eec2a3054a28ca6b8c43b085a0ef239dc4e91ae111c6238873a9b87114c6e14dc788e642426e1c0e7026d36fe0318067041136ee13f823303cd36de82382b89b67039c1d64da58942129c2ca403f853605b401f4da189de145a6cec293215d366627781b899fb0a9c23b8cfd250536563058bac9b130bdc73c4c87854e321a6c2c22504a5352604b8d4899cf0a4c22c8ce6997b32f4227465d8f5219726c0c065021135f628484ae9aeb1e7c28b8d7189d61a026b6d0a70ed535a613f81e49acb13ac3104d61852642bc364926c9abb140c2dd4d59854a493a6aac231051535463d38d4d8d46205a6a4c6a3089d00fe01f81e4990f070410490d5016615dc6438c5289cb05bc2724d45841e082427a8d4180ce47ca69ec1b9036234e603391849a6b00f490f4c87a1464a0a60bc2b3190d156e2ad8c1688ab11541a5865a9a67067c771819d00e20fc2698c22701ae08ea696c61b0d01349630286709a3710bc93980289a2b05840f44c878b2616446434d1182ae08f2686c65f048115762ae86669a1711cc8554d038c060fc267ed0a3028133e63388f17028133d6214843906b933be0aa8c8a99d74a0c8568c5299cf196c866844e99cb109c92d4ce184ee08ea66fc651038a0a2a668c5770b91333629e81bd03b533262f18bfa998b04bc11390b0998311641498137197b43343b54cb98bc6196265ac071034132c62fd823e995f09fc1054cab88b60d52653c52503cd328e14d827f0462079264dc4932405325e13f8271050a2a62649c27f04e208f2647cbad01fe280a47ac2290bc1216e11e823f009205e242bc85710b612ba478c8f111ea12ba572c53d15c9322e1138026990f0a6c85890c1045212ba61bc45b186e0eea641cf99054649f2627c619189d31ee1058c7b041d31fe159864d0c32184c54cd0c115320a2a63dc06d23e531de114828a84870b1419441ed83da090a63ac7810db531ce14590c1038a12ba638c0710f09318e0b781e88bb7176c2574c6186660ca4034910498bf019c0ce4c5b8126073262bc593095d313e30984ae98973bbc0f44c45838a466a61fc76b01be178c1df4c3b8b22466a61bc43906a930ce29d927e985f05a40dc4c2782f2010c19941ed84fe07b23b6c5e70ed9308e0b081b8982f0a6c0b7858d8382079a2c4c5890b1a12ba609c2932325040e32281028e570aac395435b85ee0d6a521c4db1485303e14792bc9817136477243b386120eca604c2a524c504a60948cc0980f0dd49574c0388e24b0a5ffc47724352fee14d924497ef00e40ac4bc5806a45aa5dfc05923891c0616187008e0f0b0c383470385861c0a376c2c30dd90e36161838c844705341114695829a1a520dfc14b037d210614788408ce311dc338444f8526113a592c03d23c525e62788df8914f018480d4767807642620efc3e703bd0446162811080bf017c3b34873835a3a5a3cdc0750f3521be93491352139213622483830905210622b92be8ce30a9c338482b8526116436190a7026e490c3b5481788a2039c14981368f0706248c7477986aa0d6421c80970782037c09947738d0e3e4a3b8c465089a12023b7cc6118be110a39dd13902811cce23880ff02811cae85e82b88d7b11ac322848302061d7c2bb90a5230602cc0a146b5890244d433846af855e3b0a28cc27f04de05840f3408d8416083c046923089cb0a6c833823c896b0a6c0b090672489113e22c8138882b01b48c243dd8ad2199a1afc2b30b1e19ea1adc4d9006212dc20584032376472a176c4eb0a35043e032810e85a710442078403178906ce09781310f05046e1f1862282271494279859481eb13348d440af85a60612016c06b018900a6001828504f600b405781131806307c08d80f5183613b4014820906d247a46174029805200b40578c23183e046c1ad800301ea306c60b8307058a10541f9804518163d3c60340f5815e00b407a411b815e00b460f81131806046c1b38c1a823700a401680af1846307c61383131826044c60182c502361054607835f182d046e6118c1f184e0c4c609800b182e0ccc1af9113181d044e0168113015f02bc0318cf8815f02bc63380690052046c6db8db3060e363208dc11b1b2a0bec6c8411b85ea0bcc6eb40af8052319c142843704f610f4034807f00ce019403e820907da29448fd8ce519c207cc63b4029805202bc0348c668053)) (q (ReplayFast.packedGroup 6 0x38aa9a9c4cf09a2468426d86391ab546863c88d1d8c72386a2cbc6510c9a4d4c4bc859703e2468469f9357226213c468e51a1a342363c89885b51b694686327864d114e1ba438d86e7078a4d6431991a11b514d6632684b72262302c31985a11f2237ba2cbc59712f3136426d8d428b2f1944326879126b213c42cb85a12262367c4bc8db0a6b318cc6d48dcd096e302c6f753578c66357a9aac6331bfd4d4e9a98dc50b0a363a9a9d3531b4612dc6058de6a6a716141b28d92a6a3167489e8d5706da350a9a7cdbd1b360be46144bbf89ce2efc37c824ea69b07548aa534b80b207cc057534987064d1e29d8d28a35746ac1e040af89b602ba8e1c27f23854d162bd81029d2f02f474b5343852214f46944c178c9a305a99fc46b089648ba99ec297219546de0738d9d21d24cf201cc0390986455282fc29b2162337c2cc46e580ca068a35cc03503a6001437286b909121b7477346e5977e001487a86e4a08b411482c902f060e417a822d1b7208a0bcc83951b785ae0bec99f517780a601ea1edd1b707b51b9e27391768ba30d3401b85d10dcd4d0618382fb205d4cfe81e82f520b14cf61fc8770a67711ac24191350ce14ce621c842b07754cde0668358a2af005c8ab4db7852e36da99ac0ad03d14cce09a90e908fd4b7614a92dd05714cc609b828f14954cbe14c866287c3111c23283e1075907b614d816103d94cb622c847d21ce1daa995c7610d86429c22788712653025c8c951dd9b3a47740a053278b724c963c68764a647103c242455d85321a242ae5321a26a121298fc55123354c762b185f30cd1487605e921ca6371a14794531988ca0ffc2404c83817a320a913c06d244d4c5e15286b49feb3fd418883051fdd0d6e02a835a9877072461d4d0b854a342a142c285005214cc13981eaa62b00bc00346bd854e1af2046d0ab0119492614d92489dbf03e476f4d29889634a292acded144d139626484e4a4630a943fa4fe988d249542404e959cde0c2474a4fcf9fd248c47e7531385221962988c01d01dd4c3e225844d0fd14c361478138a61311a423589bea60f005400580b0a60b101c48853018fb217ac3f452fd88d211ac2328a2ca5ef3fc473282f91ff14bce3618816a5e3433493a52ef80e24632976c6c3089e025c14d81eb04fe20aa850c82b089e09fc85052eb845217c42f052e7a4b6146a972c76109054b2627d84ae8397072c2984ff59fea0be47fe4e69a58e39bc9648e949cc339a473082f71cc54b8e1478136a5bf0a743345255a4aa1d7a96ec27704da08f206cc0d901dd4b2e0a792caa5b7112c226897ea5af09fc1128c7aa5a73b8c0db51ff801e089c074909087270e4c8ff43b584520ed2967c31120614b364158760a58f4b1c81f82f920b54b2e0a981e6a5930bdc73d52c7860a0c4481152c5899e15ca961c53300514afe15392e8a57b1324265823ca55f439c32c4dbb853636ea951c29d255619a235ac4690d694a8622f8354a53b0a8c922525b829e496a353c46b0d4e04fa93fc167009549f68b580b0a4e702ac01351ff844e47fa936c44b089a24ba70fc4cf1c3d499623592a1027d498e2fc823c9f3f112c2268449130d0ed62f88f9e87630ed41d84e0b8be2382a639c29b18e52646225844d088e264292dc151035d493e3618840a3e30ac430991f0a217442c0a0524588d64a840a0520d8c9a0894906524389aa141291bc5eb22b948d6035806d1b0948ce22584491435322e8608c8b05153fa60fb81f31fd148c60fc900e893f127c24985faa45f120c8858142a45b11ac3ad522585464ba2911c23f0bb232c674c8cb09bf31c9c2424625895612843124ceb8f5642940e082af19d50e061c08df88f8b0a8c399417780e20fb20bac17702ea0d622efc2930d86429c22787c5012e177a90fc6cb0e654316862865aa43706440db520f898e4362903c4d10bf947ee8fd8b868bb742dc2ed8442a40b04ac0968914a40701c406d51b5855e46d28fdc5eb16e93f460fc8fd0a2c313dc8b04e118926133c70b4bd7854e38449274ae595ca2f6457d853f17e12b965eb853b15c92f5e5eb8af887bb0a7c1ee51f5853e0a2a6bec50f1af947ce267856a8bbf14cc0f4422f8bbe0e5c11751a985560a5c8d451f1845a09528f5c189055e43528f4d0a50f5633aa8f3d1c9036d09a60a78151036107ee134822103f547468f391d11695479e2c18579168d478e2ce88a6a3b715dc1094c41836e31041064d2d856234b28e9c4ed095d47462be8bf2a39f0624357820d1f8f09fc7e34ee5855e062477286d30f6619c494186050aee4a4a772c2a708ee314c0a080b301f23b943574caf827e03e494b87830cea32ba772c27f0f0508161028ee483f709540bf81faa38b065410451c3848e08228e0c22b051546ee265817aa36b42943d58cf904fe33aa8d4c1c121961ebc3668ceaa34f132c0f451998b4a196a8c9c53306b1432e14984590d86429c8654ceb854e33aa865c44f2196196a8c5c6c3026d461626485fca2f3025c1ac517185560ae232ec45905261974227516b808e011411d4d959b2a2ee262bc59118ad455e00580eea2a70a747128668a2a3451c848514b853a004c955913b847e012411e513988ee0a9c0a05121853a17dc88dc45d0cd1314e1538c52a20f03ac883511588b60d761ae84390781444e84880430475) (q (ReplayFast.packedGroup 6 0x1ba46c780310e3622a61858db48e37193c326871b0c3e0f9c9ac471b9a86014c6e6908123ad1ba613e82830dd20be438d82551abe0a0c13e82550c9a388486385131151431e6768d629c4322e430586e69abf0a1c13e864d1b0e357c454851326aa082c71581f510fe15e443c471b8dd20be4327864d0c3e0f141f3935f0dcf431c37346e98c9e193469f84e70dd236a430f83c507ce165c7d2912b25fd1ba669f84e704fa0a0c30291d704aa1ba438d864d1172015430582df05fe364a435ce210d2201740a78c2909964dac4358c18a6d7304460a828704fa1934141850909d613a412a820b186207d458f93698af22c8a435d1d3183a3044328864f0c9a12bc4358c3914f6165c67fc3e70c3d29ee27380610c9e193453d861e90d73054608865104fa1934141860504aa4da4454886b0a2633fa9b4cc1d05e630828e9c6510c9e0b148e953618ca210fc1448435085a36a46c782c522c14d7e0928d4aa6b304946dc4b2d89da06da594cb2d0af22ca29aac64d1b4921ae143827d0aee07d4105886a9c4301747105351869a456a90bc11919f533fe2ca8c3099c7046467b4b9587c618a25c8c3111b1d1a46141827d04a6017421a843b036e061c34885090a1613a427683f5172233b471a4b91850e09f4105828304a64d5490b8b951722338a5cac64d0ed22e5c5ca93510af633fa9aac28704fa082c3268d6b1a8637140fa93519636182c591521799da374c904cdb105f230f2348c14f050609f4129805d036e132c0c386510c9e12bc0db843508760b141fa828304fa094c90b8691241230e46e682f91b5148263269208a42f0a0c13e82530a2633b421a843b058a0fd43268e35241322e430588ac99db192c326868a8d230a0c13e82531151165e2cb8c251b720be46cb45978b2e30641818d8e8b2f0bd41878c1c830f193c3268d6480bb069c0c382f10b2e1a4402e8f9d19d91aee35d8d970612376a676cced050609f412984350c9a10ec8bec3ed0c4533b612d828304fa094c67682f719d2193c325864d0c7218846d384930bf6045c1dc8cba99db0a0c13e82530c9e192c3268ced022e32fc31c86211b92124c89ec3b90bf501762cb818700ba18cc6e682f71b511aee18683131b2501763488597030e069c03482c500861944143843f04fa19340a780cd0196082404a802701a201749b4913c80bb0af41848cf11a8e3174648805d0d76052401b808b22f944f66c98c8906d2368a83cc6331c691a460c382f1227a1a440c382f1227a06942cb9355227a061c17881a50b2e06b41899078a27b165c0c38d059a0a0bf41848d8e9a0b36d417b8d9298f318cc6f74597835a165c6de8ddf01960d9c64c4b158ca219349b44597835a069c328828704fa1934065820926d2377c64c83691c19061e0d68187162a165c6de4b15830e06b49ac859d034e1d0e7d28d4e8b2f061c0d693590b3a069c6a78d770b2e32640f980590301165e0d681a7030e35dc9ac859d1a9e4dac70684e1030707d40c14187a6b216740d3827d05064d842cb877721da061c129935109b644f458a87430c9e10d4326843b18f233cc03192091a0a485c67683ed00c218a468f84f119fd485e328843f051210d4216814f058a458426784d119d233ec680935f19e148266798435087618148de83ef030633b40fa920919fd2c5689e84db0d7631e47d2818319da07d41918f9719fd061e0d3935926c2165c3bb90ed030e134c26d921712f1061e9ac859d162a061c9a8c1a726b24d849b8935126ea0bae328828704fa193427882eb0b3d4d469a89372a6eb069c9ab5371834e4d649b085970eee43b49b89356a42f0a0c13e81a726e2095416280430ca2193c216843b029e12bc69f84d102d2356c3b38cb3021e035c1f29216a6e30b14328843f051210d4216814f04b645846a584cf09a234fc6a38d5326be356a58acb1526e2021c0d25371834e4d649b0859d26ea032c9b85375834e350c02d93738196320258ac1a726b24d842ce8b1501964dc46a1805b19014dc689e806119194dbe6a380611b694db62f185330ca94dae0438f96962b0004162828304fa069c12a935926c2165c3bb90ed0b3a1944143864f029e4dac0c18b15041613cc2578d3f099e351c7e58d52962b021c58a536b834e4d649b086510c9a07c43198d5f03ea38ac9b4c4f30b3d4d862ce93611a754d9e3198d86a6c318cc6c3863d1ae6096c7d28d6aa6b306b4325870d26b235dc31c8d8309a218cc6c3863d1ae6359c87884b70736472c1dc803b196d4d663ba870d034e06b413e82830b2e353c9ac8dbd00c24d84302876923b2095467b86e90e361b9c1e2810ca6c732641b38ddea6c306b40d387750b2e353c38693591b7a139c0308e1326c20614374871b0dce0f149b284f126c54d9670683651bbd4d8e327864d0c3d4d860d68e13034e353c328864d03e207d470684f10b3d4d7e25d83a3068e0b329acc1ad0ca210fc1448435085a053c1628d9b26b2384c8b0825b0962133c2688df51c12383c1d182cd068e377a9acc1ad034e0b14328864f04fa0a0c0a7860504aa4d6425784d10c5e383a9aec1f10b3d4d666a7828704fa13cc1058e0d03ea2c541708323163637d41e5812319ee043c66545978b2e4d4e1628651087e193c1448435085a053c9a99161095e13cc9ac935b8c6636a29acc5850c66) (ReplayFast.packedGroup 6 0x15ac3208de70b8237ca320c36d019632421b1c5c51be50b7e375821305be0d1c1a4864106c51c6e265804d00a21944327814f1c361c6c25784e906ca386238dc82110520c9c1d18df68c83012402884cb0ca2193c0a783ad1a420d9470c84e9095e009407743ad899619443258c690ad616fc1b28c6c86c70d241a38051247e0eb41b180511a4230b408c91bf19f50eb6028923f019a0d8e63783618c72319216fc21300a22a1410980510c962a342f586eb00a2084c3258a8d08a2013491f86510c822ff438d8e0f09b20b7c70d8d21099e15ac63785a107650b7e25b84d90b5e14143bb877521da45647e5800106c60d8416f83890e7a0eb238dc051104e1944327827d0506053c26584af09de13ac12a8a6a8dd71bac661883304260134028842d08760e6c1e08d7109a21db438d8cca906701441a38349199e3484621476d8c9a29dc5478413150e47243058cd48e37194432584d90e36310c1d985a10b5e15ac667471b896e01340288d21199e32dc1a391a30f211bae1098cc30dd6193c32585fb19860b5c02680510ca2193c13a8283029e08fc52e817b0026010c257832d06ca13a466946eb80a209d414184cf1d32333c1a38a5e8dbf15fc2bc88330eda2a4a307c4d10c1d1ab630282d7086a09f4141843b19ee0fd412b83d114dd1a463198d9a8c4f0954534460f80a2193c325923f1ae217ea1e1c57d0b062f22039c1f514a10136039804d05cb0b9417f82f91b250b9661082f318310136039804d183a22a46c7421380a2084c690843f085a0d52109c43f085a0d5a0c2d16718420c146da4073830a018c026801b0ca2193c0a78d0500e636d46468dbd099612bc27483691b8901ce0c2804d1a0a0194033806300360144328864f029e084c43984cb039e12bc1e185a10926341421a82f1087601cc1798d9b19d20bb427483f505c90f0e13e8287041219342cd83c31922151e1b28c9e878719342cd836d06ce379a172c3c305ca32921e1c36d1c560b961e88ede84bb36f4109cd9b05e6377a0c2c2f10c4d01ce6ef8d6f1a8e4dbc27486ad1bcd017602e80731b720bcc6ed4073860e0bd46da405d9b1e364c17d8d96809b0bc4026805d00a2151a026c04d0912366c02683190c9e19346cb8633210236a202ecc19009b0b143288287087e193c144843504fa10b43268283029e0af41e184b70622017426b9161095e134c2798691009a01cc037806905ca09741098c05182230e461881f902922c6c59181850afe183c750469187860c4417883090c4e30820efcc3118220a1c13e820b03be3052313c0511f8512462d580590d5901761e1830d06220bc426884cf092612dc15e827d0506091484d804d00e601d40348c11184a30b461a8c0509b61c6c618852303f2124461c825300b912460a485d30dd612421e1c05109120f0c61482f10a8f01a47e14489829e132c8e943c38616377a0efc1f5149d0176327864d09ee2e52028c69100a20bc48d2805103be1a440d4805d183a2e446de405183be0f0c0288db487871a440d48051029e135c2688ddf02d718e46f54051829e1a4402884d109ae077c0d486df00ba0cb4092811f1b720f0c65f40518dbe1a440d4805d029e12240b5854709ae12c431380510b5e14143bb90ed091e046467440519b3633dc018834700a24b62313c07509f63ebc27d807523c1151e0b5853309121b7c0ef8691035236f46b591a10eee43b46c7848f80623f2a0b5c48f09121b7c2a384cf02d605a46cf8d7b1c3646843bb90ed1abe1d9c08c839b199e189c67d4547891e077c348814f09ae18e46e444d78ca2193c16292c8891f077c34881a90ca2193c0a78dbd1c120b1427d84d689131b7c0ef869103520174328864f029e134c244848f1b7a382416284d7899e12ba247c6910352077c36f84d300ba053c244848f0ca2193c26a8d1d099e12bc162832d1b8a23242e08dd2891f077c328843f051210d4216814f091e16d426b8d6b1b0e35ec16284cf22c1123e0ef86910352193c6bb8dbd1c1216b416284cf1b963832244c4890b6616bc6bb4489887e10b4299835509a61944327848f068e122461784af058a0cb445e448f9b36363c26b8da9023233a41f48628891310fc216853306aa134c244848f00620d1c8ad87110f02151c68084d716be3724717912b0c7a0f8c6fe4b5f8bd62d7a680cdbd00ea049408c8df51f5e33da5afc42d0c9a10ec5b88b6716be18241dd8413225618e470946df83be1a440d4805d0ca2193c0a78c29183a0b1427d835b8dbe12ba0efc05d03be0d6c61046df89a218e461a435b8d2201740ef8365186213d4328864d06ce167c1038c0483bf1a440d481df26ca194432684f50b3e081c9b141df8c721a4436f835b03be37f408c8d010c6638bc89bc3e72255077e348913704720d6c08f8119198e32b40ef863319a944de327864b240d1b7e31c8da7024a047c08c8d97197633a41dc86de8c53193c32684f904a218a2895c64f0c9a13e430f4de98c9e19346f450c798420c4c612508189ee0f8c30f4e219b4e18dc6cb4d5f896e0c448f7471d8a0a44dc8bb46b18e3a1ac48bb486b8ca20a1c13e864d041232642cf836709e636f238dc651050e09f432684f31f2e08242cf469180ba06dc13a827d0d22142467682b88dd3182c71a4691829e132c8e9886b0d220174328864f095e)))) (q (q (ReplayFast.packedGroup 6 0x1b9e026816b04261bac26885a50aee14cc216843b1ace17246c1834717820c8c3738d728dd7010c0b585a50aee14cc109805104fa19340a784d702f2359c2e490d5068e2f742c18b328d2305ac2d285331b360d1c6bb8d9b0aee084c026842d087617245e083231bea1a442688e0f0dcf0eec363c3a317991a460268213178215dc028827d029e135c6138d4f21aa07d4599464184fa0a0c27584ef0c4d179e02980ae8a6b45bc8bb43ad80a643fa1d2c63326c105ae1668db50912377c0b582cd1b6a12246ef82c50ca210fc1448435085a053c268916118f10d86328864b25890bb6328828704fa19342ca859b09ea082216fc4f50b3d0b3e328864b23e50b3616f8051059a0b3c65d923f06c10b7e16682130ca2192c26582ed1b3e0b7c2b543619b4e18e46cd42cf859a084c328864b06c2367c267856b059e17046d842cf859e364a1b0c2cd1b26084c02680510ca2193c325853305da366c26c84b30b5e14143ba836110422a0453b8a7f0a8a29042e483a522e6452469f43a5809a01440b78a5c86c30b34176804d05ae0ca41b08493074a36a41d68a7b1a7d0eb689b811719d10e9616682ed0d210d8617682cd1b364d6c1668d930ca2193c0a78361095e13c4167436185ae0bb419482cd1b3612cc26c804d1b2616bc28287750a66084c15f80510c9e192c41d87b5104e20dc29b868f0b9e17241d384130bca17ec6d342ed859a084c02886510c9e192c0a784cb05be0bb46d484eb095e20ec413853b106d0bb6028804d059a132c16f8d930c9a359c2d98aa71b42182c3738d3e85bf364c6d885c3059f0d946d142cd84260afc02680510ca2193c325864d029e0b3401d82cf097a0b7c26582ed068e29dc546882710462a3c8ad84af0e1a134c27484eb0a0e2a2c2d285351c56181c34742ed85be132c16784bd059a00ec06f8213009a01440a7836106c60e6c6b891cb0e1a456408f8c2100860c9c8ce82ed19e2017c6f743638c9e192c2fd436181be1944327842d0c9610ec1e08deb103e0ea44198a95105214ec257850715250b7e16782cd0076037c109804d00a210b4325843b05be13441e0836109b20d8c6f583a9152a2a1429d913e86c73f2c86d8a5e86c3377c707834707522a1216fc2cf097a0b3401d8213009a0144328864f05be0d846ef8347104e456c545870d0b4a167470691730e850d8616f82cf042601441b083470b5e2a2a1b0c4d9059e0b34026864f0c9635bc2d8836085bf0b3c25e82cd00760134327864b0b420d8c26c8505227e1ddc1cd83a921da3f2c16f43638b420b3c25e8533059a00ec10982d7009a014432882870c9e09d46ef834714ee209c8ad832d0e22010c3c08179039e4794706917303d6031c43542cf859a084c02686510c9e192c1678de3099e15ac2d083631bbe13641b0d13f07360ea416fc5fb1bd50b3e167860f059a037c1678d7105ae013402882df09fe0ca453c83a5075237f216fc2cd01be0b3c6b8821305ae013402883ad11520ea453c882906560ca4320871a859f0b34109804d00a20b3c16f8361075a22a426083a914f220a43208e090e36179a320c0510ca2193c325814f1a42133c63284af0a0e15aa1d6c05106922a14073892686c3084c16782df059a014426c836106920ecc54285b50752360a1b0c2cd059e0b7c06f805104ea0a0c45483a9047e298216fc64f0c9613442fd42cf859a037c109804d00a210b421d83c109a20b3c16f841314ee0dd453e42df80a2193416f8361075a0dd454b43ad8c9a182c1ba8aa286c32a3c3058a8685bf014416f83611c26484c1b28e2a86c3193c32691c90c3e13c41b28e0c85bf193470491c904390b3e1cd86510c96136489f85a10b6a15ac6bd42cd84260134028842d0c9a10ec375923f05be0e6c1dd8641059a00dc1a48a77104e2a3c16784130e1a43b45438a890b3a1ddc30583ad0d8e0d8426c837d07651b1e328864f0c96053c26584af09d6141c2b5821c875b013452f86c706c3384c8958742859b190402886eb247e10ec21682df07760e6c109804d0c9e192c32683ad0eda0d84299834714ee2a3c166841321da2a1c3bb860b14be3854709868b074e172252fc4d90b5e44c21b0c051247e22a41d683610c7238221b0c0511a420d82454c0511c363484637476d896e130470743ad8736014491f86c70eda0eb42f38d210982386a3b6c4cb009a014413e8283064e3b1c176825714d1179e0268051075a34842f38c2c8d8f132c02680510ca2193c325864d029e0d1c53b8827151e104c2578a8709d6141c305868b1c69190602886eb247e0b7c1cd8213009a37ac2608d6f0c8230842f3c0550062457a16fc0510dd648fc10982d7009a192c16f8deb0eda179c62e88a9065a1b1a454c051247e37ac32588a91bc60d3441948a98996194432583630ad520ce54685eb1509179e028923f1bd61304109804d0ca20a1c327827d0c96053c6908de31ade179c265881f106620ec25784ef09d2351c1058de703ea295a419c6510c9e37cc6768507095e17ac414481f8c961b1e53c85eb1501179e16b82bf0c96377c19684d90b6229e440f8a8114ee14142f385370d8d1db616f86eb1ade084c320c64100a248fc024804d050e09d43b68ddf1f5a03340f5476d9bc637ac26084d923421ddc876873d019a317239ec03726a11906328864b099e) (ReplayFast.packedGroup 6 0x144c348883089a71a441498653094e128424c80250036004c255802111e2134c2b588d70c6e30cc29d87a720821a8c373c1231b39134e25384a1093212ac26988e5102e1b243d488710e1614cc7de88568d23119c34887610d86429c27d8455089e21c404b853306b2205c46946df8656128424c86c7810e145a22ac2930d86429c22a844e8d23116432ec40f0901191e1ba837d11b913ee36190a7187e367226dc8c70c8e4c8c27d82930ec21b0c8538d9d0ed6037c2f183bf09b5191e46384fb08b2191c3b0846706ea120445e84d3081222fa323c2930d86429c2278871012e115429983591179179e2f383ba8c6f0d241a38ce68c634334438460f8d86429c6ce83a90ed5179e1de85858bc6037c660454785921b0c8538d9d0ed614d606f85e3078113ee1fb84fb117a14d422c88c709021d8436190a71b3a113c420876b10e2037c04b884b0bc614cc44281ed104113ee27d853588ce231a27dc459118e4cac24044db9b8622fa26bc2c725620d5c29984d5812e339a269c2c70592116c1dd8cab06ae178c29980970cb912de16283150606408216ac3a905a912ce80883d11ebd123e2928529041d1226249849d0add0f9617884c721a50ede0a884af095a004c77643b39fea39821d2c2910a7a112c32d439f83a600d41a5815d229a00121b0c4bd0e790b3e0eb86e0859b12e46054289953e140c53e41df807a472a0b5c63d1c2902be319863d1bfd014e12a81de80a30d9c2a3404d80a61b82000c289009a0144301807509f61224000807904fa0a0c8d2910506660f94421404d815e0a24244800102d6013416685af09660b3c6b38d3f00a6179c1cf81f1162a368a167c16b015e0134000828909120b342d7848f21da1ddc52193531a750b366cd8d4f006212f41a3853522b5084e26d85b50e3902be057814f0c9e194414482c50426386427984af09a2122468e8e08842702bc6cf82890912382425b82bd02d60134028864b0c9a053c2bb85a909aa084c6a984d709a2386c31b8df70b9244c453f8aa7154a1ddc3c384130dbd084e0578d9f0512122470484b700020134029839f1af502be057828909120b14000816b04260134028864f029e348426782cf06c2153c26b84f3059a0d246328c6d18a2313425b8646859b053c14484cf09120b341d28d9a815f0a241098051050e09f40a783b31b3e183c267857709ae359c10580af1a7d0ece1448489058a0004109804d0c9e053c01883b31c12133c16783610a9e135c6bb84d309e6353c70681f507590ece000803100f20a24244816b07660ccc109804d096e453c38690ed0b3a1ddc1db82cf0c62168492143b780020edc6a984db1af10ede1448001029e135c2688e1b0c56087489b92168767084c026805114ed0a26000807902d6084c166804d00a2363c144832d076637046908c59069229da1d9c2cd1b1e0a240b5800100f20cb4109804d00a20d1c53b428980020b346c7803102d6084c0268051029e132c1d98dc1097a0d1c8ad87110f020a240e785851b8a0edc2d0879e8b0b16948f24289859a363c0b583b31b820d1c0008031009a12f48ad870d0b3a132c02886510c9e053c7d68013095e13ac2778dcd23ae350a000c16b04260b341438275029e000426584891b1e30744398289076637040f58347076e3714063835a876f194432784e9095e23742e18dd287670b342448213059e17146e94289859a00042448d6b02d6084c2d085b3059e3702000c2cd00020a2460e435b86d23232144c2cd00a201340b58d8f1b7a0d6c6e08d6b0512033462c42898b5e12dc2e8877f051237141db8c8c86b70b346c7816b042601340288d21059e0d8462c8d6b0b42073c01b834922221c4487690f50eee00146468289076e16146e2428992f20eca000c16b04260144000835b051230b460c8d21059e18c460085a109aa0eca318c2c502d6084c02886510c9e053c69084cf059e12bc2d084d309e60ecc636460f858a1944327814f1b3e368c26784f3095d0a2634882c50426193c0a7860f051218dc3188e1b1c5e0b3c1b084f70a9d0a261628651087e0a2421a842d029e37dc6fe84cf0c5645846ff469180d2010c028871a86b70004162816b0426014432882870c9e09f40a78e091b3634842678c6509ae12bc6bb83491a9e13cc706820b015f07d45294001809a1a441ad80011b36032c64c80cd1aee1dfc632400180d2010c02880011b461c6c0a7864f0ca20b1427984af09a23882000c04300a21d0c0a7800109ae13440268051015e360c71383b719421dfc0668c6e815f053c00084d709a210ec21683bb02d60d1c2d78533042602bc2e486c71bf502be0268051087e10d4216843b076e02bc1d18d73192a1dfc066876e815f0144542400182d60d1c2d78533058a084c02680510ca2193c0a786e709e612bc26880011ab602bc31b8d4a815f356c034842d08760c8c0d18cb30782471a000c4db09e616bc25986510c9a14143bb90ed1f9600049ae80ae8e8701a438dc32301110d6e34882c50ca2193c0a78c29186213cc1ad469182d61a4460c83470b4a15dc299821300a21b9e2e48a8a8d2305ac2d285770a66084c02680510d221b9c2e4871b068e2a2a38dc4b30b4a15dc143827d0e36031c1078c890fe24d2c69f471b8a660a1c13a81eb18aa0d2c0eb8ae68dd716941a581d723c9)) (q (ReplayFast.packedGroup 6 0x1e47f8871f0ed63aac0eb8359058a4084312829308b204ac6e180e10eea12143b28721063e16c446e82d9043d1dd625384a1093212ac42b8d15112d1c7e25384a1093212ac3d187a70e3e1c9c3b7c31f090a16c447843738526194c25384990a6615ac43883410f4e1a8c39384851b86135a026c1010526194c2538499058a0b1c3b7902f009a409418b8e6b019a032c7f785b506e614cc43887a70d461dd42b58dc306ae116c4734775858a1dd42e0902886e70dcc0804775858a1dd2026c76f058a040481786311cd6126417884a10a2a17147789029009a03243bf404d858a409c7f78d8d1b1e006c0098ea906b20d2c0eb804d109e312c7e9477f8ede0b14817849902020bc477890290eeb0da477e476f82020bfc3b78e7701960d9c781476f82020bf417f876f1ce2032c1b38f008edf040417f82f109323bc431883651ce518c624c82f1094214542e280cd06e70d64012801b002600841b9837911ad189608082f10036004c04481010c6218923b6c73d1cd60bec736473d860e0bd473c462585e2128424c82c50e7a39b473c82f70c491cf617884a109320b1439e82f30612146c73e473d85e2128424c82c51cd60bf428d8e708c63040417884a109320b1441886310ec212dc242830b05fe0c5c28d9024896f0c3c25b46318d86429c318844f10e2025c2998359104d1c761fb84808c63040417884a109320b1422a836120420c14312c51b253d179e14d8161217209fc11d45478c62367227dc2250536499a26dd2f11081134e85388710a664bb21dbc76109090c76080840d090a1d84361844f214e21c40eb85330ed6367407084590eca1c842d0812b063a087c443884f1a2a209a10fc467081a12143af8643066e1d6c39c85d50e061bec10f431d85b2047c18e41ed829605341354101820200ec47280e7007604046b088e48293354443841018076040447e80250036004c01081ed085a10bc22d88d702920d843d7803b1162342c2f3887683db00ec08088fd09b613ec20988ed17ae2022080c03b09b6009400d83b7082623b444b8101084e151c404810b0d9a1ccc45882a1052a0ae4306916c8203006c08087a70d46113c04b808509b60edc08087a70d46113c04b84d31b3a037c209864d058e42dc1d881ec89a70b1c8a24101858e21c42998cab0076136c14984a709421264012801b002612ac01088d71866040447841ed80260094010801b0076235c47684d30526129c2508499095618940f686c90f5230cc4788809021603fc3438f7a83db004c0128021003600ec46b88970ca6129c25084990956113c420809710ae0ab433e86870ad607b44184625885e23b432686250bce21dc40482a30e66225c366862b852a183e112882a8bcf129c25084990956183c3d386a31082179a307c4a70942126425592750bcf215c8598896876f00ec16282c909f6109c1db88ed07d6186c45844fb8592179a1dbc3c509b60edc1e8c4a10932006c63086c725510ede01d84db02031d0c418403b89a64c8c080932b007504060a481010ec20d8636190a7089e0d34438410189a64c8a01dc4d326461edc0a484db05761d7c3b087470d86429c3078d9d089e1dac43888d301be00ec04b83610bc6130429984fb0e1a0fdc20985e511aa221c070846502021c74427434f8166300a16ed2f30ec1052626983d10c56134c1e8809702920b1481084db0526116415d846709061d8436190a71b3a1dac4388feb01be00cc2f184bb0bca14cc1ac87b711a6221c27d841311aa038416d82dd069e213c04c853924dd0d3e1ac871c8293134c1e8932309a60f441a7809b0142027c149875f0ec2429c3b588711fd617941a285370e7a429c438876b09761b0c6ce84d307a2136c22c812b0c861d0c16290211b22364c25384a109320aec25584670e7203543b68007076e3f540a4806109ce49ba3b6c0d5028e00e436b868d05ba1c0a3a1c2c525a91cf685388710a662174976889a8e3b07b4413462b889e108e361876126450d3e1498459269230cc29d8423069d0f461e884db058a0cac043883087a3136c38e84d3058a12ac81e90210c561cf477f836d206e0e9c1e8903a8e7b36446c98025058e105c7d582d11eda3ccc08a80cb1cd90f46162902111da009400d83d08c570b1481088ed004a006c306903b07a30f440858f6c8c1b128425586770c3d134e26d860d0c56134c6f684d689a7134c31584550e3a1b341a08653094e128424c84ab0e861e9c351844f1082025c42b889711da129c24c876d10ee3f0439e856a8edb1db439988088edb0a8c40447438526129c2508499095630cc478873d91da009400d880902162f5c07f8f6f0d0e23f238ec4131bda2392315c37509a6116431587610e3518ae26984590e361d7c852871d0d86113c04b90a710e214cc1ac84d3102e234c20988d50ed60b14255873d06d20d9c814902f0b860e9c812862b20591cf660188028e3b1b0c853844f012e21c429983590c8d183626d84d307ee18dc6f684d708b21c6c3af8761214e21c43b584c10d86113c04b853306b20d84469841308ce23542f28d9d01c21edc386803b0e8e0aec38e8101813214e4346868f02020b7430683d88e3b1b0c2278097214e21c42998359110e4bb4427471b87ee1a4226bc8e511b6116c26b4711819a0cb2348c4670901134e162832909a6) (q (ReplayFast.packedGroup 6 0x1b0c38a88410d36222c4288039000e0584414478181ce23923bfc0e711a50e76079831108be009400980ef088a1f643f087d70efe198c1ce83a906ea40f21cec7d707ee336c66b8f37073a1e043d18e9d069212143af84670e711e8e00980210162157c3238f448f030cdc3eb477f853a1f32188c025002603bc07983111e6e4c043bec00501ce23a23bac0b3027d0c469808025002603bc1fb8445000a23a41d4846111f23d14188876f86fa23fa188c00506221c7e36183a38ec21a42139c2a51fd103ce012801301e642dc1398dad0cca0e8c3b780ef0e3e33623b7c76f1b5a0b146e7841305760bcc6f8476f804a006c0858d070eda001447780ff101d1db63ee80ff0f750e8e13986651b5a0b241dd8e0107461ba238fc3a90dd323a400287d881e736c400082750506009400986e907360ea466e823d01e51ba638f800104ea0a0c3b6800104ea0a0c11e86e908261dbc44246e98c9a229425084ab0c3e1ba4447476f858a374c6d882f31be51db611e888a8e3f36c416483bb1c0a0e8c20788e48df30df43f246eb852a1f3236fc0e726651ace066832a8d1f44d423e4637858e4a6a312c0bd1e31179e0d6817a89af414c8369087237a3f92260c4c106da0d9477944c19fca0d9c77a44bf810e0caa259c003216d0f96470927510c50b3e16286de8577233400287d282bb057446e854510b9057629d853d109d05262598ffa81470aac8b2404d81460bc425084990292057428a82bb01460b3c17d814902ba01342e1903701960bd61b68efe859f052405182f1094212640ae85150292013415d80a302ba0b142e19029059e40820a4c0a3009a0bc400d801305ea0c1c0a480888603001447c42bb858a41120aec2c502ba4094189902082bb0c0417d903281470b140ae80a30576411481884c10b860d9425f42bb82ba0aec26040a382ba18dc02684c1035a135c0d582f109420bcc01e8fdf00c2189483585e707ca486483880a320dd179e0ae82f30c4a41ac26082c50bcd18960ae804d0c6e13040d582f31fbe06b426b86250d1e032c78640a381464762347c1d5177d0576162804d204618dc0ae8fd903561a3a0aec2c520461acc7d3804d209a3fec066815d06923aca35cc2b1239d1ace16290230c6e01340d6868fa0b60c248264637809a0bc4318c01b00260222312d00305e63fca2f3c5c52089135e16287ad000d1306260903105ee41a2260c2fd05e640fa25fd06d05e6410a25bcdf90f4d0c0e963830306320c3c812444388f2110a1b9c2f5060239c21b0c2951bc1013602682c506c239bc73d82f31d0d0d86162836105fe0c2c8114361858a40c418fc2f920990c461638311026d0c7607382c71b860c4609a828f012e43f443042d587be1832051c6f92399001608082f1094212641628625000a028c0a483070626409428a82c50c4a0014051810102920c1c0268313204a0fdc82285c320520b3e1b480cb1df9052602682c507ee4114810830d209e06b40d580071fae3fe401e84c50292414c0fa82cf0b42171482881d511764d32167c2c520420c3482782bb85e2060e25084990a2905261629021061a413c1fb904505e2126477840a38202013416283f7208a0bc424c82fb05ea0c0481981ad0356001c7ea8ff100c2028c77890368147194c25384991a3e1b8c88f80a310e240d43d385c50d4615b46ce81cf17ed028e0ea86e0809b12dc162876c800b189408082f10ca6128424c82c5009a0524185863705e60c240028e851cfa145477885a10b8a3a047318e7f097a028c72d803d03aa455463a91e4814712f4162830b06120bcc73e8c1d1836006c0098eef1cbe13841b48e3b01461df42ce818281470b1437580c91c6d001618482f3094e126416280cd01960c4405181ad034e3c2475a90651fb60da401b9063000a073c0eb930320c100160f98059000a31ac35940a385e60c2418880cb019a0b14167803d098a0aec0d580a285770bcc18482cf06220aec16a4311858a40043188ffc85ab0b147ee86311fb50b3e1628fa90c623eca15dc2f30575028e7848eb50116074c05142bb8196033416281b10c623c2c35c8eb682bb03340658eb30d723c1a0a4c04d0c4a05740a48097089e1b243d488710a661dac2f186250526004c16380211fd6239444b8cab096a02c210fc3111b11052608080250036004c010821f0596235c1ac85330291087e3128101094e128424c82c50956135c10f86c90f5221c493a8533069a215c75882f905ee07a471c81ad1d75087e26b8625094e128424c84ab1b3a210406f88570bce225a0aec101058a12143b086c3214e0d846ce844f0ed621c40198097098214cc1ac82d50e2a1a6c0ae8007110e058442781d71ff24bdc17b81ad20090136026903d058a408408082f10932087c06680c91cda3bfc18290331de20c7a10fc04d1b22364c81e82c52042040417884a70942126415d801b002612ac755821f1cda015418290330a2a3bc42e290371fe240d426f8523059e075c7ea8eef000e07a40a384bf02ba215c36b84850d1e1d842f28d6c843f013481e82c52042032c77f821f063a170418fc36d206d0c7610f804d1fe23aac312903503ae1dd424287610d863fc41498dc306b20c7210fc04d1fe201e408084a7094212642558373206a087c36286c30e421d843b7421f9b3a01341b990350202) (ReplayFast.packedGroup 6 0xb141bf90051fe20bdc7fc477d852a3ba23b7c1d51d4518de234866c8b1b102436f4243807218dc1218039020215dc16388b108d2163422681030906097c3b086c3027204dc04b835708b61df22c6c039020222c423482430aee0b1c3f4844b0206120c12f8761214e196432d853319564c02121c039058e18dc121835506b23ef42c6803906f21f4c3a187be8b1b025c2228039020222c4002846910c20a3c09c84618d861d8432e43ffa18a4a0a121c243007216fc2b085330c6e040416287ed0fd21f0c234844b05220de432d87d30f4e0ca4393871c8487113401c85bf0b8218dc0808577058a0014481880f054e3fa41fb9341048623321d4c44d108622c494180050f5e2184361930c80730b1c1ff83f700720c04230858d08be4a841ab8569012e119c1d486f88b1b0c0401c858d000a1dba2c6c3010df200e2230c3010c8e00e21d4c44d09021d843618139051e0df442e403b82ba420a01ccda50c9a0ffc1d48039007614cc20b8479005242da01dc03908c200ec1ff830107ee4ac4472403988c20ea41ff84990956109c2c685fb007116364288da48967129c24c88970add11866d2864d00760ea433c86850b1a129c24c856d08c20574259458d9b4a0c041d48685132200ec25384990ada19e433a83ff07ee0b1416484170dd2121442183f50ec203e41ac86c3214e491404b825f02723fac3f443a99b4a00ec32683ff094e1264163858d07521a142b688ed216e000c1aa815c91db0c041fb845b11da1f0c3dd87d7245a1fa2476c45b088a0c041fb800510c2237c407846b10ae11f238ac7e5000a23fa0aec15d11fe218429f88de875316346d2864d07fe0ea438a845d25864a221d4c03b094e12642b683ff07ee23b422d83a9060123b6180803b07fe0fdc1638cab11c916366d283010cf2109c01d83ff07ee1634472c4a7093215bc94483a88b1b129c6d282ad007612641638cab115a15b201dc8f1052e07046d282b3060223b432683ff07ee15dc25384a109320b1401d88e5065a145c47c80ad019208240d488ad0ad6163247cc4ff052e07ac2998485264a16da472c0cb052e0704472403b852e070415983010c9a128424c8515007621dc06588e5819a2394104403b915a00ea478c4a70942166201dc7d30076233201cc039211523be34283dc91db36943f284a7094216641598005115a23fa472c4a10932006c0098085019e07940d38eec91b74c9c24248d78002079a3b3c2a71fd10ea61d4876691ab0b1481e905905ee41ea469c0df118f025c09a4715858e0b2416883b10e2923060c2934e917f0a3c0eb813890a31a1414c88509177039c7a448b1920600143f646c788d211ac40943ff8942126416286c707fd22b614c868505710ffe1808da50c9a0134464837d07fe1f4c00288cd0d0a37c483990b7080e117445f48a98efe420a1ffc301009a11e433c88c107fe41ca44fc37d26451da6838904d1fbe1da47b946c786561b1c194489b8a7e303a44bc45f0ad9223e08f8f1e8ffb22b407f87fc90770ab441d488b9f32221e3e3800510f9221600288ee90ef0b1443b929f05ee0c161828e6c90ef0b14810821f209d21ae20080ff24891f8617887e090af493c3b0481f88961fa22fec37509050ef68748dc282030ef4343801b0042378414c88430202105c23c8f29251e17f2080c68702021f3620790728bfb031443543bd88ce040424c8025002612ac164885706c203b41e083bd103e17f41fb855d106211fc3b086c3110e212442087cc90d71a1c08088670f8e02f47894867800a22da421c8430f75215e3438101084e111422e928f06c2119c24c8025002612ac07685fd077e0fdc23f875f214a1fe47cc88668fbb0ab43ee82711bc1209e3af84848dd7112c22488de8203040415686870dd60ae2080c8270aba0d8444f83790201214615682b890870014407482786ea0de445e8743104d20ee14a82b8906f0ab43438833852e0ae2418c44d08921f5a414cce10571208e7c08f7106da3b5a410c0011dd918de22f86368fc3106c026430186021f821a8c37706a1207e24c84ab0bfa1804404c45d0d12157c94447dd8b1e083a3ecc2ab0f6b0a6415c4301912e20c418088fd0f6a202477288b08f6b0a543da8ee911611ede0de821518251ed643b830111fa129c25084990956001440488f908ee1a244788c090f5b1ecc3698f9886030a5415682b90d0a0c023d1c6890eb11e0615990d48eb70a5492e471b859217dc38ac45d078103ce1638569015a437a01cc3f701e6111401c845d08b61c543f087670eb61c6c3af90a50f8e3e643dd477fa07a0d3475f47678fae1fa425384990026008405885730f8649d42a287a720923b14393834909091d6e3e6842f085a42cc3e8471587ee117422d842d085e001446f88f907521c54242875f214a227c3ad887d216622da3adc0051f32203a38ac37511f11a6e11283b78552094a1d4c00511be129c24c8013004202c42b98861014221047578ec50d860d1c1db439d86ea1d6a01cc03908350d9e874848486231f4c45e80a1109500e6079831108be009400980ef07ee11141ce803907520a7c331855f1e8a3cdc1628f3b08be4bd41a48e9d01920d9c76643a99e8a3cdc009802101623a741a488db109e0a3c38f813680730fdc079878108be1dfc1788375090a40f43b083a90ece)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x210c1538fe90752207a012c0250036168402680210602025c2d082c5019a0cac1fb86f908ce113414792a70271009600d85a1009a025c0108301058a0094066844508b6117c195846707ee4d0c3f486df11d100962d0801b058e0d54026802105e20d0401c82c5019a0324196802520a640dc8048f111d1a085402d803100f61aac35490ed0b3a2c94453800707e63f92012c02507e6001c027805f000e015498a807b06da1aac77f90ed1649013e16290211cf23c14592803d009e4502012c2c5004a408473c8fd71ff23c1401884e100b245dc0fa90f6804b00e417a802500bf0db471e40258062015403d857d0982478c354402180360084026802510962324180840f012e0c043e9844d051e04e4361876108ce0df423f40258042128424c805f0a2a009443b405f80360084066804d858e0d5c2598358804b0de418040218042013400d82c7004a32ac20d402580420c041bc8533004200940668021009a0fdc180801b0aba0b1c1ab844508b6119c23e87610d86429c01d88610fd223a4028c28f1b8500ee32d887105221f0a012c2c510ee171444b40218036157415d401b8602006c46a801b0942126401d851b004a008481a8051000e00f426282c520a200ec02f81ab1d16401c17c8055223a213c75e405f804a008481a8051000e131401c907d058a41447f1806100be401c68f86e3223e3b9c75e80c706da3c3a02fc1af00a300e4012802120fa0b1482884df206a00ec0d48873200e3f8c74581f505f200c41d640218602129c24c856f0ae60a6401d85c50036008402683f7106200e416282b905421f843d187f920b242241b692e88043004c01080b106223afa01dc4a7093200ec3fe856e8077009400d8039058a414483e903520ea0bdc3fe80e3200d009602f80250a6600e401d85b1230d00ee0c1805f003600e4299810b02ba00ec43b802506021264162801311ba1efc028800702fa069c890918911ce0b2c81b90211faa01840fa848a8307017c00d80390a66042c0ae803b0c6221da0aec6890b8d042e02f87fd02b9017e299803900be172c344810b10c200143e1410b80be14cc01c85cb0d12042c46f80050fad042e00d805f0a6600e42e58689059201341fb83010dd604042a2890308d211f43b086c30a8a21043f4405f8036060a012c01b0ffa00e483b9033004a401201dc84b117a14fc464402582ba14cc24c80130b4e2374464885d059607544738007224205f200dc499058a004c1ad82cf065a006c003808702f1006e253849907ca15bc1ad82e500360b3c1f2835b00721a14012803b20ee017c42e857910c5017e0ea9004807700941f2835b007200ec804805183aa16c442e403b804a0b14167832d07ca0d6c2d1885d03b207547528ff9018e0db477c4025894e12641f2856f06b60b3c83a82c50006006c19480510c7241fc33090b70c660b5410e401b858a0b3c19484a709320f942b7835b05e20144012801b058e12ac0ae803b0006414481a9075098a18e483f85fb0736104c1d881df0c1a1c34085821d22b2017c7bb42cf87ca12f416742e58026008484180b10efe0b9475f403b894e12642b7803a897b12f419384a709320f942b7835b0076006c010829910460ae415580c4897b0c9c1fb83e506b60c0441180b3090a1d7c3b090a50d8612f434288a90fda23844208862897b20c425384990ade05744218e8b023249921f2c35b0602004c0108101016220c43fe85d10d12171425e83f7064e033c05983e4897b004c01080b105e2103c01c903120d6400c83684bd1d7117463fe835b00260c0401080b10f9a004c24c874302f2001c1788025064e20743be80ed1d360b1482c8ebf207a403474984c525a112f625e85d09153314c40187bb10821fca1adc3010c8e04041ad83f7007220c43fe8327104602cc46685cb0a6622a495f87ed11c2303c43148cd8602191c1ad87fd064e208c059883102020fdc34483e59086119c1f2484f8192208a1f2d2e909020a9c3b08903214e0f92411c013004202c406747fd8072129c24c85cd0b921a242b9435b86020b14195835b0532191c080840f0d12032c774803909420b14012801b0956188408483f10ffa208a1adc4a7093215cc162832b065221cc1808039081e0d6c1ba884f119a0d947fd81d51f4d233680781d51f890d6e01c82c5211e0d9482e42c9917a212c2a288cc80a300e416280511bce36d41ad88f105910146164805111e30b1c216824381920d5a028c03900a2090a46bc69d0cb50b960ec884e85930c04253864b093215cc01c82c511ae0b9442786d9059207546b588ed86ca35fa164c001086a10b401c82c5058e0b2469783651a2d1b66000800703aa35ba172c00100720b141ba80071bce364c6da8d6f06da0d340ea8c9118ba031c1728c2100aa1b6246bc039058a370470c83651bc5234614388d686ff0bf418b8e6a86b70db4648424380720b146e2835b1b6900e6180857706fe234412180390dd6040c1538842807300e43448299048620c4468837f0aee040c15082b891cb4a0c918867291ab0dd41bc88bc91a30dfc1218577081e22a415388311fd122a61ba8802907f44f411d437f86fe00e40808743107d0dfe01c810111a2090c470837f11521a2445848a991ca00e446a80cd0b7e22a2472c039058a21dc2e18897a07a416417c8e928f7f) (ReplayFast.packedGroup 6 0x413a828305ca01a40d880350476033466580011a4e35dc14382750c96193463281e503a62b2456589350246045c22c8df519ee44dc5628e1308d212043b090a70c5e1daa01ac2e5000201a40d8806704d235dc00280410002349c0a38287087e032c0668c99012a31940458027006a074c06880d702b233dc36b80570d1a0af46cd406984ba297412e82e5000209d4141823b00820224033806900e636f212ec25d05ca0eb4034800104ea0a0c0d1823a875b193c13e864d050646941d681a509ee094c31043ad84fa0a0c12a8a5a85cb00040dc8c2907a2377c1e191a5075a0b9470943d18002349c614802f037235dc6de88c100aa01cc6cd84c5023e44746658c6507a2384c69a86ac87a33d4467140739aee0a1c13e8d4f05ca384c53d84f100e638321e1c30b1b350eb60d28ce287532f148b7922886b7431c18b83191bb50976682825c869735dc6b782fd1ad50d266328c5d05fa31621a3cc9105fa3232194cd4f1a860bf46a3431d887e10d4216843b03e64b82188c001181a075461643018db2378a17dc00106020bec695430183aa074c634402b83ea00ac1d642fb83ae312217ac9b11506013c52842eb85d62d042bc8b4485d7160c2be8bec84b70f0c59441df91da35ba0b5c64f0c9a13ac30f4073841601ca087c10f02d6061c71a862f0c6a38cc17b8e0482d7000432782750c9619341418e1502d618e483c8e051c66188428f849304b5043e17582f5000a0bac0a8810f000234dc32882870c9e09d414181df1c2a13bc25784c7257a48247118d8b03ce075455e41df821e30f40ef82eb04a241e2175c0011a6e043c61e802f04fa19341418d6304aa094c0d28dd31f4a1b8c88f91cd024a38cc70283e72392192470a41df82323422087c287086a09f4141843b1b16043c031806700d2019465482091ac6374c684825303e60c042468e34821f043c0ef82eb000209d4216864b050610ec17b8e33047a0bec0d581a314ca0f048b142fb8c9e09f4326828304aa094c2758cfe85ef000432782750c960a0c17b42eb83be043c00082750c9e192c14182eb05ef132441f918485d7061c71a862f1c65096e8c883b90475077e70a810f05d6096c6e984d9000234dc25c8d8b0c960bec6d8803d05ee057c36e911f0e261ddc0ef915b0a0a1e441cd83410b4203d471142fb9c2a18e471942f5a34a374a175d0791c29043e0878d63234a193c21a864d08760bac3cb83ea85d7381417a862905d50bd6702811d1a11043e702810f1a120bd46e982fb0f1d0bd613e828302fe094c6f48d0902fe38140008435087638d41f783cb0f3206c476f410f9c0a043c0d282eb8c6a38d2087cdd3021e0bac716836d05e90bee17d8df286030004327864d149e359469e410f82fe381421a827d050610ec12a83eb021e048c66e42eb82fe0baa17ac0cb19510b9613e828305ab181431342cf81ce04d2165c005055e070411290b3198a04c4142916b004e48d48e242c9855a4262163c27f04e208ea162c1d315b50aee00280a724e5060e00284cf1b9504ee00281b301090456007919481e700148f88c5680b7016c0798eb9068e3ab2079c34b069a40c202dd06b1d820d24820404f8f5a342a01cc5831fd1004e149813a800b0aec162830100b61b1c241875f0f56013c00982c700720014458880f18121af4443403985760b14180805b0d8e120c3af90f30f56013c00980390c9603cc08a8813100630243fa91830166060a08ac2bb058a0c0402d86c709061d7c852804f022a3e64164411585760b14180805b0d8e120c3b086c30ebe4294009829700720aac8c181c100f61af405986a7028603e412f88b9114a04dc8b68249022a032c60f42c98f5621fc2bc88e4858f0aec162830100b61b1c241875f0f56013c00987ed0f76302435e87c680b7016c162c0130602112c22684490fae03cc3f4405b860200e402d846308d600ec421405b858a1a1442182c50d0a0aec18084830ebe42941568039059202cc16384790d02186c02d42c9802600e48c1888a858f1a9c60188850ed90b1615688330025013e163804f058a240415688ad0e290b1e0278301089a1f92162c04f10160a9c180846b0576004c01c84830ebe42943d581430166460c68588788577013c00983010c8e03cc1be8714830715e491e417d889a038a0aec40f262d042e154916c820311a460440e3854a4d12063cefb1fa2407a03dc2ab21a9017e77582b880b7219c3e8404f8602013c08088b108d2103c98784810ebe004c3d58d0b00be001445b805b10f9017e00987d10f8e016e6758842809f004c01c855f0d12172a026c0df026d00ee3428f92804b0a9c399402188964c4a00dc2ad0cf5004e00d80130f8600842ae800510c10086009801b0f86008401c885d000a218422f8299004a0ab4342867f0cca11e41e88849082e44b438d40258026218c18080130f86113443787f28027006c18082c700260d5c1ac9145009a111422f853308ce1ba420384810ec21b0c853803b063a1fa2009c097004a008418082c500261f942268467261a1b0c3b080cd0e3a0caa009c021058a1acc18081010036157401088b1002612643a1817905e20d041fb80c900b61214003875f214a1eac066884318a64a0c1b6804e80b70c04080801b0aba00844588743012e210c153805b06d249b4974405b9162)) (q (ReplayFast.packedGroup 6 0xd8c4d843738c060aac14a82b908320cb42e18da081470d54299802921660aac0e080a30926131c064820907660f446a08603065e29a4181c3031cd21cf41b98e6a87a3028c26383d08767070415582950146159c0648209098e124c25883550a6600a48598045198a023415c85c103c615dc0e781f107660f460668c2287670fdc6a08603065a0ecc10b86fd223e056c85a9143000d0ece1d98a7f14ee29f41c188da86c72a0c54091a91249028e15583550a6600a40e0829518ee0114662808d0a4a043c06480a286ab0a54141800104760aac15c80350ca20a1c327864b0c9a0d541b180eb01d21a2c1e883e507e601a420390ab0b92141c057440780021944327810f036a170c0d8881487e70324046810f04110f963288287087e10b432585730b8202341ab43d180020a1c46881e50b8202321b1c2ab052a0ae41aa828300020d8c11e43558506000411d80df047a0a1c21f842d0c96193495e85f9099a1a2c46883550b920f442bb806907e60f9449d8907127e24e422382a7080d0f9688c83e523d20a9c3608d9d15f62ba4203c37502050fce5818af11bda25121f2c9d31ac2272a1e8d27d22d64c421e1c1c9263d0f0626490f0875b03dc33e43a988ca0bda1cfc6170c2202ba1b2c4010ee10d2e0e0834a86b70704884834b841242fc0c181e4869342947cc4347a43a3e62194c30b075107860ee81e105150c7627585dd015d0c4627386b125fd0c062fb90f885fb387c1ac40f789e243bc29280f685d301bc17442fb8a4a13cc05742f7888e120217ac46b221611fa048c52701220cfa002c00521290bb60028c7285cb001495142df800a33ba16ac00519150b360028c56858b001460b427d800a2a6212ec005192d096e0028c4e8427001463f408d800a02320d9c0050365077e0028dca83a700142a741b5800a16220d1c00525590616002854c82d700149554159800a498208dc00522f5043e002917281ef001407b40af800a12ba013c005004d018e14a882880a7010c2f340358506193413e80af02b2014c08d810f00c600d4065818482370694129811a80a7043c031803502b2032c0c28f9700a60c5c63c4053800213fc0d8828304fa014a087c06302b202bc01a84ff021e0004143864f04fa06c4104816b034606d469d8c8103ee355c1d383e3065106d627f864f036a32140fc8d7f074e0f8c1a541b58c9e07cc18e83a707c60d1a0d1c0350c96295c3268a590c0a02bc1fb863914aa112c23486b50902097c957416b850e09f4104800109fe06c4141825526ae293c9b381f319120c24648406382b200d427f8001036229f40ac827d05060b543268159150611a405783f70c962a0422584810ebe1eac031828704fa4c5c33691db14a1018e326803502b213fc0008063036a2a0c3258a81015e0fdc1438275019207945208069052214cc53e815d889611a446b4063806a056427f800104ea0a0c03181b1034608ec52e4159806a13fc000815d0372074c0ac864d05e905760e98035234a05ac066815d0002084c6e28d2f18da379c0ef82cc84270004109800724223172109c001087e10d4216843b0426345c1b680cb18f9084e908836518b105ae0ac816a83bf1ddc88f923883a700d48d28d0482d7194432682de82b300d48d28159030a001401a80af09fe00040ac81b902a219443278275050629a40cb84af14ba498c20d4159821e00d4057815919da0fdc000828704ea09f4325864d019a0794065820f0aee17040348add15be2b844e3844b0ecd056667685a103e2469427f8001087e10d4216843b069603341a482c51a2e0bf400341478e62095c0ce40af828e00d48d2864f086a193421d8797015d051e01a814706b600d40a380010c7a30946b98d231a9612e401782131bb5051e000803509fe06c413a8283028e1b9411d86bb14b9051e13e828304a602bc21a864d087637a48be405d80ba051c55f853b158d051e2a2853d16d901765b78ac90a7e2e2a01ac035021e000432882870c9e09d402e814719da17140f3818702d60564000828704ea079c52e8a3d06020c2c6cf81d51a2505ae60a816b1add061e002925b1af905ae52e830b1acd05661888a3c828f001400086510c9e09d4141823d257a0bdc0a391d3095e13bc71485970a1219020a3c4a325cd0346263807280d3000417d8d0f18a207646bd405d806a043c143827d00d2017427781ab196a032c10785c305d90176002810f00d203440a3828304fa09540d284eb0c0a1944143864f0c96193434585c3041601740ac84af0a1e0bd20aec1df1ad50566325864d1186233c465886d089605720a3c4350876061c8fb83eb021903460008275085a0a0c21d82f7083608f41e080410bfd01a621a827d085a0a0c21d806908320bdc20d83c101a2094c0c38ee107e9034603381ab034501a621a827d050610ec034818702d6094c8d283ec80d309f4141825700d202fe27781ab1a8101a6065843508760fbc034828704fa082400080cd0082034404480bf0ef60564263850f00ba051a0acc0050ef60a1c13e820904ea00040f2810f0ca2193c325864d00e601740a38509095e233c436804f0ffd051e21a843f050e09f4104842d0c9a10ec176825b1afe135c64e8c6d073e3862068c77b0c9a01f402e82f480e717142b6406980d2045c08e8cc680d332b40918cf2806b) (q (ReplayFast.packedGroup 6 0xb046d78dab1db914262f1870e82831f7c0a087b887ab117417d4141857e0b0c23283d521c61d8c3a786d5025a050413384c50892112c3ea87e70aba227c3f1450586ea201a1e8c2c3057e0f4227bc0df0eb511be32282c3057e0b04237860b2371139e941836918a512f623b82bf05820dec25e44e59b3a116485d44c585860afc26244df8e76145218dc2bd057e140c1bd831a89b317dc38743d187a248ea26bc4770e7112be32282c3058211cc25744d1a56a3ec406f865f22f204ca1cfc39f0bc630dc99c853309aa4512262c3d10e920f52260c61d090e02ba25ed2690af21cb225cc4750e7112ce29990dc895f1cdc92844ab8a7621c2245c6cd1f310f9614a917487a717c40574355a14a1eac1aa43d185820b0c39a43bb883e107430583d2875b0a4c694439f88b633043b580df0f4e35248d64367902e10241b3435b8ac2437201dc2ad0532117c01d431f834e122a00cc01906b504be00c812e8077006401d42fb80320eb2172c01907750b3600c83d0859700641f241b3803206ca15dc01905f509d600c839e81ef006407b426980320b2a12dc019057503ce00c80f2800b0064002423980320b920f3c0190bb5074e00c82cc836b006412d41a38032074a0c2c019036905ae00c81a282b300640c24153803205aa0a8c01902b102be00c80ae804f0064013414f83c205e2015c4e1005504862998cd0803300640a8814f024212aa00cc1530c96006413a8239063e09a415082ad1032209441a883d105e11241c1934482a720e40a9814f003212ac14b809703ce14cc67387bc8957054c0a786b70031129e29e84a6895315f431244a786fa112c85444a384f610dc33f44a18f56429423b81410e1219c224dc5cd0a4a173a033c06700861344410424d849a091c145449984564a2a246c5e31979122e0218fb6825f04bc0ac828488ff045c09b435b855e070410481950c960a7c1ad8159025e47021adc29f0c960abc0e0828522520d6a230c2af04fe08b403a444185623f1a0f0c00103c10c2622e8300859f114c167421f8612087a13bc277238510fe10a8e96880f0854203431d80023bba0f1c68303c505560aa831c887b16fc907443b855244921a9c45f2639097613c825c81230d4c04840538996014a21ac5551889098e22d877883f7098c0fd442d84ee4b5a215c4c71c210046008914a880f0a4466643f38452382a143c4c709c90976143825c87cb11e489983c3073d0f4623c839f0cf90eee23c83ad85320ab401dc685075a00ea1dbc3490ebd0ece14f8569244109a614f8268803f007c78c81f31fd90dce32591f486c70acc145435598a607dc941427586aa0062134c55f259508e615583548463140c16c905a83b342943d580b198a64404941407388d6103c225848080d307e40fb8fcc8047102417b401980d20064154826d02aa053c11e823b00e617dc008802301dd01ce06f85e3046222d2034c0190552220200fc577018e07dc0fa8ef68033007c00c864b113a006400f864d1126228c3fb844b081e0a9c922888101f208e200fc0b1003209d432584a9093605540a7801f24b60ae411e823b00e6178c06f80cd00d2217c66087c0816309a400fc01904ea192c0aa814f107208f411d85850f7900660ec8011003e00640a9815505320a2c04280b1005214cc22092a083b30dcc1b181d9052a211a0ecc37303b20d8e0a9801902aa319c14541d9856e0dcc1b180cd029e07643b78ea703b3053c0ec81d71f350dce1b982b902a6055415b828b0032021404b925b0fde1ef441c844f105e11ac22c846086c700a4860837306c60a543e5889d010e116444187f711261034235869d10e10dce0a8814f035e0d8e14a881a86ab054c0aa829725964b0c145431f8ad20a7c96542c5824a3d1a11cc15102aa0eda118ccc10f9d078e2a581e30cfe109c21990ef04e214c20f1c26d04f243bc21585308367096c89740a386ee48f2037d0310ed20c7c743406d83124492023c12f0262009c3ae92ba808b0d541558295038201140238281050a08ec0a7816103660b2c6df80ad0192082403881df14e20dd4535404780da02b41aa82ab052a43040e080a3213e05bc63b806d198a011c04681b500de42cc0f1837d06ea2e7a0f1c1c106aa01b415582952182331402280cd01920564104807103bf077c727811f1e39077e08b81191c85028e03682ab03820a5463b804503c6090426680c900eb083c0ef820880df01b402282ab052a0ae4118806f03c63432037c2ab052a0ae411880a300da0d5485990b1038231dc8608cc5213e14646dd91210cd205bc02380750852109c0469181019a03240ac820900de01c419683f505122f0c20d8c8f1ef908c60e08231213e05bc036835505563314023808d058a0a54051868b057108c603680ad008a01b40f18241099a028c155856b0192123a094cbd71779028e03682ab03820a5463b83552182156c0da80c9230501b61aa90b3055642c40e08295217207940b6806d05be0304793406d852a07041558c7700da030c1a5406da30601b403d40759b421e7c03d404583820d5414a82ab008a328c142828a80df01bc03a8208808b0aac0e080a3213e0a541aa8231051606cc6df81610472346c21b842f087a4b2c165816f008a331404682b90192082407784f50c0601c41dd837308260fd428d86750252) (ReplayFast.packedGroup 6 0x4942390c06b01b51c7630d843a88871934221471b8c0a15dc31b458d889a163238ac4c7234d1c3621391b28d1b47b4346470988f234b237ccded152503b607681de8dab1b5495b8415036e13ac349468d8d1a1662375c47918e21ba60db873b0d251b960b086268dab3b8c36a432386420c8a36fd1a50da90c8e19192d28933045c764422f820a126206ec1e903d605840b2827f023608bc06e46d9a21e1a4a36acb2d0d2706dc34981ae82ef11e43c28ee302ed05ee24a817a8da3133435e46cb83820a5c92690dc8d8f1b1c8c3448f8556070414b90dd0d6e123c2b546c78d8a41d42d5907c8d8b169c2d890768d7b3e340f4459f82c2324c85c449b8b9a126c2cf46bb937e26ac07189ba8d6f07ac26781e48633153c323422f872a08bc66f80ae861b0c641868e6c85bb0b7401146b3876e4272358c0ef03bd1ab623c928e8d57465c8a346a18cea1a82354c5f91f451a9e3238c628d47117c11c46a1886a09d234ec1d305951a6630d82588d2f3ec42c290bc8d27132c28a468d838a07aa1b1c64d03820d8a33fc46b245d19ce66f833e8cdb041c08280268cd3093c003466188ce0eea324c5790145191e2b38555015d12b630e86150959190667a83ec8c7b01dc397832c8c6b00046aa4305a53e087c18290208a5714ac21a45e1872a1782319c22b06e5067e92b819f059118c6171832a8c5b119c1ba92768c5307940f484c71e99189e1639247048118960b090b903d2197c6494621836a0d7a306ccf90ebd179e2078be08bbb1ca405145db889a11244c145538aca154c05745d1881e105c809413382662542124c2490bba42b22e3c4971f6917164cb83a51279170623192fd0b7f1a1c94745a38a3215122cbc44b0906439c93a45898d8642822b9c6cb1f31156e29d853d15c5153e32791288267342c4cd4009826600222a6c1330d31152e099868c8a8b04cc3a9451f82661d4228cc1330d2d143609986928a0b062435780cb036d13de834906b098e137a272c5e30ca9138e2c0866d09c60dba253c291094d135e27b8d9c89a311344cc4387881e0e1a262c1890d7202cc65744bd81f218140858b0a897346d43af44af82164bbc21d447f8f563492239c4750afa02f47cc86d1014511be1c28d5c88a7161411e4425838247ac35785770166028a090c44b02ba04847f443bb9fd6439c011431b844a4b32160c37d268502d602b80b50d86429c16042c385460df405e933e858304cc14984591b3a04e461980d300663a7a15fc295044a20ac13342bd90ae2132133c6cd0f5e19c489c81418c0a03e40854133877604cc0a0844d05860b0413384250c8604ac2338edc84cf0504099844d02560b0c16083bb0636099c15e83d508c63b72133c31b0776099c18d868507760504099844d0a31099e133813308a612143b08741100a04cc15f814088a7118c01d82670a0a200218dc26706362042212c26710190bee30d810a84cf04cc2358141089a0eec17d848104ce09843b092450d8611fa1ddc40f02650af615e86851b5d0c6e09984690282113416182c10c8a04ac2078edc860314342e742bf81ce147a099c31b11f619140a0812b05860b04239813311b2115c25c84250d821b544038f99108221d444a804510b104ce18d88fb028204ac15f813311d60c0447b855d11e6182c20190c308de1d341dd4301863623ec2398645028204ac16182c108b2109436a8025100d04ce22988e308b60c6c47d84730c8a050409582c3058204cc06f92b5112a231414a830111ee116425c84250d821b54403844f18a612f47cc8097016623cc43a88af06b63b941129113019d0c0622988e308b60c02099c31b11f611cc22988e30c8a050425788f70aba23cc099828f112a136442c44af828204ac16182c109c904ce262831b11f60504095813311ee11642574133863623ec2bc85a1098a11cc22988e3057e0b0492887b10f661a841b7837b118a1a8c22d8141057a0afc099809709a240bc1ac81132095131618d88fb054e201a229c14101ce114c15e82c309721cfc20583aa89730c6c47d84d7100d0c6e18d885111ed0f6e14c86850cc90f461ca88f483c7161c0f141fd8afa0a8c0fe431b82821164321812b063623ac20188af08da0f6c1e880f90c0a042c44a43db8282116416082c30c8604ac39c879d05260f6c262862d0cb10f6e0a084590c8604ac16182bf05820f6a18dc4b90bc622540a0831b1b3a037c3ad88ae863712e423c85e30a8a238c0a0829308b21b0436286c9214a1c843d4854b0cb623cc29d88d91f622314208831a8973201c0a08459052619643ce82c10586190c09584b88a971a1c94788751f32201a2a2c14105260af42f58dc30e8a381a0a0c1410fbd135e09682c30582191426b40f78cea03da298d33906ad050620781408a4b0df499092688a3f0af416184470755146e344877c873b119c1ce42fb85860b04096846b1db905063dc8141054e1f7c17d844b0fce11243ea81410aba1f8c3ef8469057e0b042bc86730f621a841be836e85f71f7c0a084690c8a0b0c160851b0f7105060a087db0fbe0b0c15f82c10fd611e43dc812d08d60ab417d851f0fce1a1433e8edd1ba20f8c701451f8fd605043ed847905f61f7c3dc846b0a3d0bee3ef844508960bec3f3451f8c860b0c160851b825a3b720a0c14101fe1ee228cc2bd0586)))) (q (q (ReplayFast.packedGroup 6 0x16c07889471e7a039c584405b839e058433490308063106c015868b006a15c4018805b0ae20174835405b88360ab423c8dd700b6032406693070f2e1ba43c283fd034d00c60158571090a1d843618030806f21045544031883641ac02d9031012e2cec29f80308057103c1ba8037033a00ac0b584850ec21b0c3af90a50d1241cc20d8809046a3e642e64037833a00ac0b586890c0212143b087230ebe1eac344829908920f1432284690d620e6c22e87a321de14cc19b8c0724b200dc43289d7025a0a9c338867f05ea3b742eb808b017603ec0d046c5890a1d7c87987ab08d2138c322812d054e4a0c33882f51dba15fc2eb80fb0ea11ac620d9072833b103c0ce463792e6210456a4171847a14cc01481e0823705442a981eb03d2071408d8171015d0e06151872e861325dc4208ad88423140c1c081f70b6d0676015816b08920dd40ce82110b3608d41848565890a1d7c3d590a513c62c7c89c867102822c3a184c579090a1d7c3d587670c6e275c31785f7210908d6242875f0f56342a108c59b06ea106c839906d056a15e411a419d805605ac1088375090a1d7c85286b10b360674844857d0c0106761ba84850ec21b0c3af90a50d62067419184730b9906761ba82990c96067459182a9162644842fb82250a6615943ad913b005203a4256419d890a1d7c85286b108921b14184819c8d8b3e6448d4309812e12143b086c30ebe429409a80df06123e644fc419d8afa0672108c375090a1d84361875f214a166c20d907320da1ac410880970afa1d4a2e6c9d51082246a2afc55f13b21df44eb455f81c628143be89f48a0f112423484830ec21b0c24d80e313820af4484449b93a2210448b4323969e279c55c895908d60af2015c37500550c460a988f483431bb4004403192660b3c557402b82d600ac191840f05e205ac22483c5090a41cc3af876108261eac361849b0d8a15dc2e585cd0abe0c9c19085130a0e3a4c82c903d00620c447f3922703424c1c06746c59fd24a0c12f82a51212370c4ee449b890a1d84361875f21e64294839900d0c02126c2bb81f503ee17347f38f130a26489a300cb230efa2c4a24dd0890c6a3e64059891b144e1da416784f5012e126c19380ce8647103c14c84850ebe1eac85283230c020aa411a46b18f322d3a191c59b21123ba43624235890a1d7c3d590a506461802108c57d0af2256444d8ab91626189452c419d8d1212143b2878d089216e423980e313aa27e431286ba8057103c015409388ce17f2015c16b0d12166c17882990c9606742098dd720da0ad48018211019603247438eb90232047c0158f731e7a3f7c035910d1476024c1264211890a1d84391875f0b36084411a87970e8506760b58689033a0aa424287610d861d7c87990a50d121124191873f016618d42be879118a61ac433f47918af2279a191c4850ebe1eac85283230f211e667cc8a368f2f41b480181f71e191e463af874393c62d3c67c8225161d1cfe24287610e461b0c2cd82350e7e1d0c06780970afa15e43a9cb3d059e25623a1c0870afa15e452c473f8e7e033c7468119023e3de48df8f408e7f0c9c36390770cbe18e48424235a0da400c78685a70b5641a411a832506da4132362c57d26d1067622484850ebe42943d5860121e606740598635090a1d84361857d0e8615e4358c25f12b2370c59e419d890a1d7c85287ab0c02166c0ce82108c032c7c191cf991a1628da0cec3c50d8a0c8c771819d065a142c8878017001601c4358432385e21804527832326d23f9482990371d1a00c418846c5810e317c52786018afa0c068048fe503e63c42108c4850ec21c8c83690031e1a07dc58f85a7042208d60678097180d08460438a4e82d70dd4031c47907aa018c342841b0f99018e23c8685055a19f43088f9309e205ac23c8685055a19f430882e5085e3e4c27883d50532192c10891ed092a14b49978601051608cc11a806282d7161c0b583008ccb0ddc3a9453188b614c20a7c4cf029d17f622485fc8b0f1a1c2c3463586ea1cfa1fcc5b30d8908de11b863487cb0a6c93543a987f20ea2160c4670581069e15483e480cf069c0334247848e480a1f0c29f21f501b6157806c84f710041f0404784f6011a134c29b04d1198e3bd8b3688531a0c0f1829d0cca054c21486630aae05ac13a88f48f1f0edc039477f85461dee05e8779881e4ba23bbc40f1fd1199614e81530cc9174e3b585d3013f113c438809f013614dc2a085a28ee30edc241476f88ce4d2219fc1c3038a0cfa3b6c161224a06443a247699e263f9c0f9900c8ea715f42dc47518e0215122dcc53f0b711d3e0a881ea8d1f1a3c68545b9842a16e219ecbdd074a2f7a0e5c33d039516268538588895b0a5c11283e519be046c08384ad22d900fe0218041058e00fa31ec293269106763f88d33250e317c0ce841b00e218f22c4d24b0b1105ee14b8479033e34b430d84f5196a06843a285990216002c0bd474d8af609ca3a4c59905911ba623c86e88e8b1cdc2cc473b83e63f8237cced51eba07cc7ab44919e5e3b2479f8f2d09223d022c3c5870e75031e55286f91259007e00f80c68e8719fc4ec405f852e157c02f473f88ce48f239ec11b03c91cee15682cc8e6f0714653472fa56e0fac07c83f705e908462cd8c4704211cb623c867507e91ca65068a112192) (ReplayFast.packedGroup 6 0x15e235868b00ba1df40ce40538056015c20780d500a612143b090a713ca279c4eb927508f21dcc2c389c1121205bc2ef40d580a61124234848301aa1d8202bc40f005600c40298235090a1d848538057052a05ec83984131bc228e448d8fc9144d015e0e58053881e0844235805300ba1a1c794805680bb1124241876116a2165c55c829700b9014e10881a1089211ac241875f0f5619c430290a5227203e462980b3054e08443b0810b0d86251c5888293089e00dc2ef8121012e014c067421188d611243b8419d889211ac2418761214e159458884ab128d0356361890913ca21044eb84d31381031e14989628063103c06380310056035410889d900af067414a8b2100ae3784300419d845a06744eb422d928e20dc01b419d833a2c8a108c0d5006200ac143823504220a546f08a08843703243b44211850e08d40e5c4850ec2429c4fc8837034727dc93a89c281ab12143b090a70d86031c01885a1005611241e2877d0346275c4a3812d08d6210458888711b3a113c3b58643068a0d3439a80d51fed068e3be8f29090a1d7c3d582871a1627e2063c40f018e00c401581a313b200ac01880c7046a068c0e5817b852a12143b086c30d0e05ea0e5c68713f1068e343828716460a1c0d0cb2100af12143af90a52272314c02b8449054e3fa435a84dd0ec2429c36180fb10d2174c4a4419d890a1d7c852913918a6015c22482a71fd21ad426e8761214e1b0c4a3886501f6174c58840c7881e031c24287610d861d7c3d580310d0e00ac0ce81a1052a342c0bd41a18d0e08d44fc419f8526242a0cec287018d05ee2e6891b0b1228e2063c0310d0e00ac063817a81ab086c1d085d501aa1c0c37d417b890a1d84015819d02f6036a0cec4850ec2017414a8b1282f711ac24287610d861d7c3d582a900560a9c3388cf90942181411282470fe2251c1f892b7083610c42138b11265a14d46ce40c7890a1d8406380db9212275c31589e4818f12143b0875f05521a1c15b805d054e33e4250827f045608941168191031e251c01b81a30e9d00de24287610d8600da02ed0a716a2256493a8ab90b122c4a018c40f00ba11e40188f930aee0ab406d802b057212143b090a7052a0a5c02d80c703410176015803102e6036c242875f214a3e642428761214e1b0c02d829500ba25242c48b2082e712143b090a70892157c0b5c91b147212ac51b410980e2042206dc4850ec2429c361875f005611241548f291dd21df4137828d052e016c034929d19f2045c09b896680d3141c2e64031881e00c201ac0cb060201a477c81f51de500c601a80db006200ac1c7816b090a293c3b090a70ebe42947cc803e82d71a2c33a8577090a1d8485380dd00b605ac23c844902f61fc41c081a082d712143b090a70892096407c929d007d0376156871d22da022627a8cb4807f26f448284ab137500d6015868b01b61c2452d80dd00561a2c15684790d02185c30880db0e12067c28e8031090a1d848538035052a05ac08883e7033a032c06686f9007e022400a8173039e072c08b849083970a14651867305a105ce24287610d8615c43638636807f00fc0b9419d872600d40b9819d01920a140e5827f067e0bb41688e9883970a140f2823703bd0676067807702a105ce2b886c7149249d455240ed8bf203ac0b940dd80561a2c06d8709149d036e018838f00561a2c01a82f501ba036c076868b0cea11e42248211070227a2076c03500561a2c01880dd01b619d42bb82f5071e11e422482110e5a0e04083810503420a5c0a8868d0926127427a856b03de07aa06dc675071e0ab423c82950422036a06ec1cb00561a2c15684790d020bd40b583e70c2e1c24018803501da01f469c82b70196033418086f9010a067406e842b0ad6149c16880690931037604281eb01ba0cfc1684287876e12120cec571090a1d84361875f214a067427f86c71f32126a076c6d9002e002c07641cb80561a2c15684790d020bd40b583e70c2e1c24018829507260a1c03e808107fa009c2b881cb04ea05a469e84ff03390bd6018838f090a1d84853802b0d160ab423c803500b60a5410882f50cea036e39683eb09ee1bac03e80cd1b02443406d8085003a0f9411f828b076214bc0e644f7852a0ab43b681070e3a08940c885990a5a483420ac13124fa021217ac02b0d160ab42428761214e016c14a803108f21c24340861705ea0f9c1c98415050f1b5414344158e1212143b086c300fa0ff402e42878db2033c9838c23050e434a17ac2f52005084636f807d1f3a1c6416440c788920a8c97484850eca1e343b086c30c6e16e4063821115790ff60b081511a2a1b442cf42f588f21c248368b1f0b4e16ac27b41a1890a1d943c687610d86126c2dc89c281bb0a140f4816301b9067624287650f1a1d84361819d093606842de82151389068629d853f13a5067624287650f1a1d84361844905464ba431b80c70b6e07dc2de40c78a7614fc56b405d92922104555405b928e2c442558b0e806300ac018851d083612143b090a720d2400c06385b10a0618e48ae8a808063106c015868b055a00c414b900300b601742ba906f02d619d4317907082d7400c23c87090d0241b43cb81f5082a3f7a02ec16100ba1cdc3a28493093e15ac25a405d88f21c2434087971a7a0324314405b839e106c10b86fd223e)) (q (ReplayFast.packedGroup 6 0x105651a889b13a50f96233824c876f11a41db83e5140a0af44e243b788d21124126840f09021d7c3b087ab0d86210424d8429135201b430290c286e728d415e89d2849b0aac2248297038201144fb80190166030c09783730a9e08ac08d819700f615dc20784810bba27d2051c3e100c600ac051824d076e11ac20a931b134a21343af90f312620624212827f038e07240f7918f0c3a259c008c107020a0042212c18905561abc10580b30aee18d220ac46b0556269c4d18f29109a1d7c85284c5125d0ede4ba885112ed093605183e100561124215875f236a21bc4b940a388d60f84031802b089210c4051824d076e103c24087610d86214418443b788d62b5c15e8bba849b11ac224824d0c960a6498d840f09021d843618841037e08941db81a7026249f4042810724e10ede112931b038e0724526878300da041c082861d00230044013424d88d6112420784810ec21b0c4208b031592193438482fb0e3a0a5411280710406105412640a38056028c2128851076d109601580a3008a2d6a051c1c1052e0aac2248045084a4c6c00c80b3018604bc1b9854f0456046c0cb820b0aee2e34051909c884b103c235844909021d7c8798b8b084a2992218c2ab089210ac3af8761214a1eac8f486c3227219c40e0884101f21814218810b10de2b52218c44910de2b1a215c46b0bf90f8603183e10856246414c86891dd22432215c3e100560bd4031842b134e0a643448ee912ed10ae23583e100c6112432e802b05561d7c8f48271085610844ba442b897200aa1f0c02b05ea018c22483e1085628e4207868900be1c7c2e6442b88d20c042fe87610d86210421489d30d121df44e244299082270a180c30107cb01144f44301860201144fb43e180560bd4031846b07c20f942fe87610d860c2420ec841037e146c58143e58056018c17a83e108d60aac20e91e907ca09c4224865d0ec21b0c4208ad708431a248b8441d88d60ff6224838687cb46d401543e188d60aac0e085fd0ebe47a41a2c345076f01145ae4345860201145c74301803203241f041bf90822b2a031c02b060206fc207834507420edc48b89070706018a1dbc64d055601cc3b090a724ea250449b89350a763ca43848225052a00a480d43a1881e136c1ce89d1070612dc255439d8526136c235807326921d84563862b15a90d1614b80930ec2432c1c08093052e1d84865804508d6024c3af90a50556256c15c84c512410c0601581bf05eb11e42df41bf80560f1420782f5037d088e039875f0ec2429c93a82231289091e207844909b6026c4ea89c308d24b34240409b89b601cc04d875f0ec22b2c42290a50f561b0c8539139250619c407e80fb09ba174a0dfc40f0ca611240f881bf048e11a4240875f0ec2429c93a8907044746d449b41bf881e136c1498ded06020a5404d89d5138a11a411292cd0bf9026e6f6829309b604ac2078643089211ac039875f0ec21b0c853844f026e1dac438809b068a037c07085e30bca14dc76e8707071a1d6c0df822315b20a9c38242f5852e0bd43af876121960cfc1c0c04512150cfe0e082ab23d201144b3430188922b2c42289c302ba0cdc1ba85410d890bd61ba848485a315f410a84a6851b08540de82a3066e15f43524247934e0e744a2405f9012246c513846706ea163404b805e81bb1b0c0284063896e0e9202bd0e900a100ae02b802b048e018c59b8b17055a2ccc98d861b0e122cd41608b07155a0a543b680dc80c7091c02b802b00c61114225828d083a1114210837d0afa0d1c50e82e524650a365ed82e517b9018e01580570efe0a3412380570056286c11a806314390a3650c909d05821d844e489ed136605842ef890e848f015c015824716660df4991875f0f5649a44ed42479a16013c3d98727264608d61be8a1880a70a94029422d8af61dda108c1cb081e28742358ba309021d84108821b0efa2dc2108cb71052a08944158988833b2e840858b6e81b70a54112882b121d015e0158057042200ac06d819d039711140e5844d1311086e344868717bd0676015805701b6067423c87730b161dfc50d842913d9036e01582a5009e160c3bb844d121d015e01580db00ae112c015819d00621e3c4fe4211966a1a2458b877d160d072e1728f9e833b2874151866281b7119c06d8b370d0e3ca458b40db8896194c20784810ebe1d8458b90a50f56036c89c867101f218140858b0682ef160c1bc810280af0a9422580538b061dda015c375005500c63438f28805700c402b80530056278c4f2890902e70a4c3b74121946a49d44e84031881e00c2051c75f21e618d2018c12100ae014c018802b08ce05cc2428761214e068414a82ad08f21d943c6875f21e606741c7841302ee072c51a8665066e15f405189d306de3f3c16b83eb0c2e19d410d868c839712143b090a7039612ac48641cb890a1d8485381a1052a1b0c48b8589093506762428761214e281c0ce84ab0a7648dc488419d922e0d9c51141738d1605ca090c05700a600ac0ce840f00ae014c01584850ec2429c0d087090c36048408541a193ee067c61989f4833b1a2c207817282f72d4493a8ab880af103c108844908d6120c3b090a700a600ac02b80d596422c7c255894880af00ac029821100ae112423584830ec2429c06a861b0e12016c090c4f701b9035630d810b00b5) (q (ReplayFast.packedGroup 6 0x12043af87ab054e4ba49418baf12de02cc2bb838301c60af458d918315a10a1e5d88baf0c7a25ba123cbeb132e136c57942238956281a099c07f019d026e93a8ac280bb0174015809b0892091c4cd891b050e088c09989a6850f4c6419f875e848f4bf42248247050e100402f8481120e1d84853927502662462143c913044626644b786890efa257a123c2ab08920704123805f0701091e48991e907f9026e02e809b06ca091c09987610d86210414381bf160618ac0514287852e432c1a2424786ca1d8436188410892017c12389c50852089414a877d10561a244e94247852e432c180409b80564bf40f884490136103c2408bb317061d841128045052a1b0c123841c813700ac04d81338532108204dd2fd03e21124099840f09021d843618841139a026c57a413385564bf422481c10266103c240875f23d22802099c29725fa01142fe875f0ec233ac86589f6817325d42cb893680bf0a9c435405d889200ac02e8369081e4bf4240875f0f56017c5eb8d591211017e97e84810ebe1eac099405d80ba00ac22492fd0172103c240875f0ec21b0c1438b231766040c2e6868900bd0a1e3d58287163628041aa8b5481734bf4224840f09021d84361884108aa02e432984490d1210743be805f02062c4a05cc0b915ed115697e840f09021d7c3d5845517ae356428d89d688ab02e44e68ac315620d563d183550d12174205cc68910121df420b8b7301e222ea04fc2a90d121ed202ec4490056017404f92fd081e12043af87ab12ee25246ac896e813f00ac02e80b908924bf404f840f09022c8c3b08bb3020627e42698a38813f112420784810ebe1d843d5809f050f2f5c0bdcd5913b1027e58d8bb114021154143405d889200ac02e809f0173112497e80b9081e12043af8761214a1b0c85385cd108205ec3e28af68173112420784810ebe1d843d586c3214e210405c8bd71ab2270205cc841081e11244e68af51562214c15392e9248a19c405c80fb0c12174a02ec4490056017404fc09f06d3266c4ac81031235027e04f8913121208d6201860b262d027e153886b12a2103c98b929d0c0a03e4085895e80bb00ac97e8449013e017451c840f09020a5c4fc81cb8b121d8202ec02b25fa027c224805d081e12043b0845517de2d44081c2a310d5017601592fd013e112497e84830ec20a5c02e82a310d62e0c2c48bee813f112404f865d0ebe1d843d580db1ab2279426989d681b728ac26989f0813f1124153886b081e1ddc24086b5248a13743b086050c0e03e407d80fd0d86429c0858b81111a027a031c07321ce0e92015c10306d2036c031802b06fa2e7a015c0db00c608d4235802b06fa103c0e584810ec226142508b6c86d3040c01580db00c60da450c8a1d121e4c8c3b089ed052a12444288a1a8923429c38590cb13910da603180db005611ac0e584830ec21b0c1b48ba312d62e7c23c8b53052a124456682c100a22e841ea8b98892321448658ba086d30da424880450942262449c931b0582261a250c0450efa1b0c0e584a10d0a2bac1478051026e08445e744a1808a1df414a86c30d16129c38482fb261a11040838097010a4832248c95d214e2dc498d8b6f0e164cf455f436997ba26145b6931b052a08944158bda833b2724028828f0941040e06d8063020608d41be8369089a2612081c02b01b6018c081819d13da1df44fe41038cd61a2c0ce8a1913da243c991844d0af21d844fe849102061b0c4e4825f00a2128609b8a130423037c2fb875a833b0a9c20784850ebe42943d591390ce203e40ce8605021649445cf419da4d22db206dc06301b600ac17a821081b7036c0ce8063094211344b540db81b61df40ce8063096e036c3ec802a896f27b47cf836881b71a240ce802b00c6036c7cf84a193fa0da6153840f0eee0da497440db8d123e7c23484a101b61972250c9ed0d123e7c2348499881e12e4240449188d212441c3419d80c600ac17a84a104221f6425b83c51f3e4c8c3af8761214a1eac36190a7033a27f45668c5325062e84455896b2626014420785e906d61b120cec46926461d84853875f0f5642941558f9f096e19141e2877d093227b409682a723d244e462992830ce206ec07c80fb0b0215fc1b586050e6a06742eb82910cb61c142a1814d0a3e3fac37644b785560704991875f23d212444fe44a795d224e43078abe8943018c01582f5042211a434483c51f3e120c3af8761214a1eac85384a113fa314c9418ba1115625ac1b583670ed6103c2f486c4894311a43448f9f09061d7c25080db8ec21d7c8da80db143512868da89ec89331d7c8da89c88923011467589ec88fb11f423385971776226c4ba447d95ae2b54233934682cf059c0dc4445810e033a218c1890d5e08340e481ef0c3a165213bc189252e095407c877504ed10ae3d590a5227202c407c8d0288470abc8ba44158182030c01343e58186062c10643e187064c8a1dbc7610d86210455d430990822b22051c7610d860c22031c06300560f8405183b7122e24641f2885112350f962078383089211a423e890d0ebe1eac87983e5120a0624357820d0e3607ba1f2c0b30c910ede1db83e5082a108c1c193230ec21b0c42885cc8847126c51b86c308f20f543b0862d14450f961db83e510a201144fc43e5876e281c1f28415263628dc2e683830845) (ReplayFast.packedGroup 6 0x276c022819c83c728644c28173889a017a02ec0370056176c02e40db9f3e009401b817301c6017c98c8a1914361d8485389ed0e1627f406d89c882e73e7c01b802b13062f4c50a8bd1052605cc37381a388d21b0436186c90f561d843d492832332120a0b9c2930ece05742bd855b23522cba0a0c1c7004d024e13886ae804b024c01b8025089a2624090cbd7121d00960908093006e0094344877d0281048604980371f3e04840a0cba300be27f2090c0371f3e0094071877d044a4c643b082951056086c02f8a1a81c7262402f890e804b4c643af90a513da00945b84093805600dc5ea85db005600dc02eca15054e103c35a9245173605045b4405b853216fc21381e30d0618842ab90ee807f311c2cc84f5087500de02e8037007e024c04d805a81ab0a54774810c81730ab4262917080b7017406a8449080211942408761214e016c05c83a106e5016e224886b04be016c071837508f9038e224840108ca12043b086c30ebe4294156877d098a038c42083750b2e24ba071c44910d6097c23280e32692292a071c941073a2bfa02dc44910d6097c081840108ca12043b086c300b60a849a48841156d03561b0805c812700dc01f805d0126026e342883a81270174015836108ce17f43b086c3214e024c04d884124ea266204dc93d073a2bd2049c9131082273202dc44908ca10042408761214e04840818375169a165c55a4037807e0174428802b00ba00dc02d844901c621ac12f840108ca12043b086c30126258c9a4896481270e74184405b80b61a1402d82991dd22d5202dc9f1048e11ac42687610d86429c02d84ab0b8900de0498851089211942008481006e0edc04d40b9920e49d448c409b86ea02e201bc6870892119420084810ec2429c3af8747214a00dc2c7835f0c0a068c07f8c0307b202cc1b6820d04a23e3a01bc44908ca10042408761214e0dd40d18103006e251a049c85108ce17f43b086c3214e026c02dc309133100fe01f805b008a017442880930892100423284810ec2429c0b980d5140a088c486417384ca0172049c05d0056099442880931452244c0b98a2a84cb0a6c6f0405b807e016c132805d10a2017401581a10892119420084810ec21b0c3af90a501c621ac601825f0166123c04b813912e64d244ba426580562d520d0c1c1052e0ab4326858f0d0e1e04251867b04920d8a071c449080211942408761214e068206ac449080211942408761214e040c06a409388d60a1a01fc093008a00fa06dc29b0c1d00fe04980db0892100423284810ec2429c112805d10a20d84132803f122e246429d86551992241201fc449080211942408761214e1d04361875f044a0a6c2c480e3144a00fc0b08bfb047617e406f88c70d790996224840108ca12043b0886b0206097c13282a192ae4d244aa42658d86089414d8589026e037c11d816114ad036e049805d005621441b080db0bfa11ac15040db889200ac3b090a704ca103c15e929d01b6244a15ec02b0ec2429c1128449022e0af44cb8999125214ec2728bfa857b1b0c14d8589026a2a6c04b816117f61b4468a4265968225442558b428127016c02e802b012601744288449080211942408761214e1d7c85281c1052e378415881a1180602cc104848f032a0544097822b06c5024e23382971bc22dfc13288511701016e049844908ca10042408761214e017442882970892378402d81030341024e015809284d302f491240e382560e246e182cf01ce038a049c26901250a861f08a2884d31d7c85289f11f322c2a132c63d12bd0986112816104763b3c5fd424d84fe09c411f41bf8d2a147a0b5c64b04d1038e1d58261068501ee085843b022a01c48c6909080d3065c03d405d80ba038c03440a382c2167c469824080d3112401592fd04ca1004240875f214a43cc3a38069134a246c43580ff0206300c4bb82a104be25640599349134e0a6400c89311dd2062413b8425041a18141d381c923fa0fec24b89930ade446a034c44925fa0994200848100d205ac5ae8045014505ae22482651646040c504406988924bf4132840109021d843618841214e01a40f8816b09560cfc14c824d037e1734435825f1b8604dc1808af0849b112420084810ebe429400c834f049905ae5c68045160101a622492fd04ca100424087610d860af41c1816b0646040c034416b88924bf4132840109021d8485382bd09561b0c420829702d6279c589833f10d6097c6e18137167a0c0606f85f724b905ae14b8449057a0e0c97e840109021d84853810313f205ac112877d0602045435d8bfb0dca17dc8a34301844a0aa434d825709f2187c2f78bfb0d750af651b8103169d099697e8449145a2fb44cd884d057a1d8457b90a709562ecc5c18bef055201141128b450546103c92280f90d36095c27c861f0bde2fec54e40e380ba00ac071844908d2100424087610ebe43cc3d5805f06020e0c13243018d86126c4fa80451ab2278a071c46908920c044cb891307062134071875f12a246d44b7430188d20d142078300868b11a41a28355109a0af425c89cd008a27c21aac46908921264514434588d211241a28383109a038c3af89df214a4cec25e9138868b11245148b41081e4a7498b80f90c0a042c5bf42658c8a0cdc2bc90c324a20dbc1e682650e690cfe5c78b51008a2c0a180ca010892))))) (q (q (q (ReplayFast.packedGroup 6 0x4b746db82790bde42e4062855281530174001801914e2005e14f81610c4a189c054811b044e005a08dc62502c22fec92485ef0bea071405780c5819a366492f401781de44842fb862517f60544114807d0aa6064c92f4003803201743be8851018a26e400c805d053e05ac3be80c5044a0aa40b880170bea197c2f1864b1256046c0b6923f1512115c1548aa31522099c20580e706d21b0c3a083af045e0b3c1a680030959046e154811b0d8233e45514171853e17dc0b89120823701740f48097059e2a4200bc2250eb644ec8a380ef0d36042c00b8730818b0894062924904362fea04fc42f086e0c24251401996ae027c155805d038207c414f864b00320af4061812f03ba153c08d81970646321c5c4409f96ae017414f82a9013e1a2415c409f86aa2c345c28b8913e6377404f424b8806179a0c3c0af030e486a04fc24b16d5017602e855d013e017414e86890efa2b4a14ec337013e01743d1868906ee1b043be829d05ce280a19bc09f00ba1a243be897085d30304959409f958a01742ae809f173a280c14c868912e2210436082e7a2e242947cc8b1c813f027c02e428784b60d6202ec05d176a017414382e710a22fcc57c822501b62f8c11282a9133a28bc0288cf90d810a1e02e828717690b9e02e8b84850f01744288bf3145e3b941744247844a4af428b8da109d610ea050c38f08850176428805d139e2bf456980a11dca291a050c04f156501760508a0301422144519805d048e24544dc822500da06243c1860501ae430c51080dd0f5d01761238851014228cc4f0857b1bba0854902891514060a3c0de82990552089402e86c10dde01441ba8a2080bb19143d586f50e0a0174337424793e602861738247066e02845eb8bad12e215e493487af0f621b0c3c68051174a17dc8908fb10a660a1c5c9433790a2091c5dc42e7848e2d5a050cb9d014225c2123c337044a091c1738ee5236a036c360892b00a22a42173c337048e214419f40d78efa089414c85f722421d6c89d930b01ae428c173820c867f1df411282990c960cfc5f285f72242036c3ad913b0a6601b40748029034e071c013930b21450cfe4d080510d8242943a38aa308ea089403687830c0a03e41fd813f17d202cc2184247866e0dcc12382a9044a099c67c86c30de21e2419f821512a60d140288b390bee44847d885330af22c9c143c37b050d0cfe14c864b06860a3c028833f0bee448429980291c610dde028884117950dce428837286eb17dc890823d0a664a3219bc851066e2e247728a6286e710fc5a5436997ae2a5a1a2cbd7167d091e123834486bf117c036833d01ee4b7a1aac12116ad0d3e1a782d486a317dc7d8434f88be17dc07591aa868b285c21f8b30866f0cdc4f940f7853a0acc2fa80f685970b2c2a885630d3a09d42f783d08597117c96f8c3b0d4617d42c982ca81ef17bc07b81d3224a0f0c0cb815281ef117c07b83c303690d0e21f8952867f10fc59c433d8aa2158c0da4337887e2c32150c5630d45091e15082468647278421189f2861303dc33e42cd83d207ac0b28279059901d613f822900e90c0632f8e2485eb11fc21542e9809e2d1a173c0c1004d091e4a98247127d0226158912522da022434042bd83820acc14f80190192030c3ae90bf0d6e153c2a981d3032e1e02150c0a108e62aca0a6c27507a1052e0a5814d0e09002634a8008851b11b494c42878a0616da132c57b07fd092e2bd833706ee02f46e3424786ee11d414640d9a2760362111c1612172167c2c282c6833b067417341a185ea0682050c4570a7e0284420872506a1086e0e28152842706d434040918122033a108d03320d20c3c744419d85d206720eec1c1055e18ca0cec4f3234a0832062c1610322497c0d880cd09d607bc85c400b8016031204dc1dd058d00de1258212804b078c01b809b0049016e3b0825f231500de0158037004a016c5cd810d033a3e7c98c8761214e1b0c5d089fd12d621c4081844f0a662c5c04b90dd159a018c0eb8b9f0d0e3da20f1c05b006e2d4a0cec0ff13f9017630281fa80b7017402d80250d0a1df202dc03700b62572090c2990d0a3ba202dc44d00ba0094158864d006e00ac342829900b62da498c875f0ec2429436189ed10d6040c601825f160e02cc6e18b6707aa117421b83db251217b42f9801908c2122413e405b889a017401280370056016c4f68b6902062c1a02ecf9f005600dc012805d26321d848538121044a06740f18987121e0e940818939008a25320f1c225052a4c643b0875f214a119401280371056286c0818b3501722a320cec2951f3e4c643b0819d10562614487868722e2040c4a6419d97b6286c343917102062cd2090cf9f005600dc012805d26321d8485386c30ebe42944f6886b0206300c12f8b0701661f745b6812102722dbc04b83a50cb612cc55f4121806e257202ecbd3130628545b48295044a20ac3b08072804b00dc02e8ba3005600dc02e8025143a2f544c4844d06ca21ac3b0825f0d86370c09b8bcf04222dc2012c02b006e01745ea802517be112c98c8761214e0cf45758a1d052e112c98c876102062cdc865898881c74c643af87ab0c16430a06dc45d0bee454a02ec037005601745cd803717ae27f202ec0db004a00dc02e81e301c6113409040e381c6017c98c875f0ec21eac361810113da) (ReplayFast.packedGroup 6 0x15741b4805308ce12043af87610f56046c68589d512361584976411b88ce12043b090a70d861d7c3d593130bc6342c051c91b1b3a037c3ad8a0880a7014c51c40178056005c08d80a313a228d448b80ad044626ea051c01702360b9401583690146119c163840f06fa1d341d689d50a6602b468a89be858f103c1c140a3802e046c172802b0626028c207837d090a1d8414a8589214e1dac2f186c31b3a037c3ad89c481470e3c23c82ad0c9a0da414a89d3015a0a14233857d06fa427478b875f0ec20cd44de90f30d860dbc0b08d1521720b5c05182b9058e159c35083b907d50c4e00b811b05ca00ac1898ded139602b411189b486270da44e980ad213a1d844de86c31a2a028c2b38555093e43c43a442e580560da4483891902fb02b484e89050ec23454853936d0b3d046e00b802b02fa28d448b8ded14461a5c506840f039e0da4233837906261a3c3b08a370d864c3404b811b140905f61b4802b02fa015c1478215039e15f41be909d0ec21d9436190a70f1a04dc2dd80df0a0642f418e40578582427402b8a2482fb0b4448c40178056117c172839d071600ac22f82e5002e13641be890702fa275200bc40f071211343a689d507ba005c4df438b8056117c172838b073b28dc48b840f054a113401c438b87164484207827a8717119c2078389089a0a3c3a68481077a289a1c4c467123624441be84470d1d0e0e51a874d14710e061d289bc86ef0eec5114375889a111c027899286d3112c22689188693113422389108683112c268431d938e1c2c507431b920e0e9448c42db8896111c51242658a7a0a44132427b8a660d0a118c0bd25d1078e1a4875f06fa12120e5c40508960e941c2922a8243072c24040d58aba0092026c04d03c6275c23580d50aba2c4422580730ec20484585886b04be0eec584833f128d048602689d703c603542ae8b1100e61d84361875f214a103c2258b050c8611ac0968865078a00c458982a70eee1ad489c8c530c0e03f407d80b706d63b744a382dd1b3a0e34072854c81ab013420781e30682275c4328b0f01aa2c2c07f81211622112c039806324ca1d8436189471b3a113c05d80b705b5048602689d7160a2f5c0908b1281ab01340f189d708d6035458880730ec21b0c853894705ba36743b58b0901be178c22d90f881ab013458781e313ae117c1728b13128e022e226886e809b013420780250aba0a541b080d5089a08c423584810ebe1d8485287ab0d86429c04582a9044a20ac67c8b5081172c8c590886918a644e49418671089e36743b58871011603f407d85230c0e182401985e90b4508c6226840f052a27944f3846909020c6c4ec40d5921225244ab8959055208943068072809b009402680d504621a2c3be831c846311ac207802504620f7426c85690e1e0ecc00b8dbb04f20c7413d844d09021d7c67c8a588463192c235840f046217dc89085330aa20c7415482250eb6036c06f8029034e316c047844506d21134240875f0ec233e436192e315710da64aa8959129633e41c28826863b25242268b1f10de2c8a118c46b081e08c4154822504f61134240875f0ec233e43618ab900a22cf213dc46b129e256430682f6846311ac2078949089a1204555805716310356012804d081e0a5432680d5046201cc3b0827b015a0a1418e858906d20ddc4a8436980e61d84853844b10d6097c32d85331a2a247a18ec2950b12252213dc0730ec20a541ba822504f508c6012804d081e0354235834112ae11342408b210ebe1d8485286c30462073c0568285089a21ec32683150e122d0c4358c0304be02ec05b813702720b6e07080e50a963462118c40f004a013423580d512ae113424087630d3e1d84361875f0e8e42945908ab7051e4c3409b8097013a026406f80e10eb6178c11282951d323b6c06a887b169a0ab408d8b4301fe300c05980bb0a320b6c21d916d0f0e01c408a9091168604ec18e84451656106411842db8c0a06d41ec83d70c7e148416d838b0a02151208dc70902360d6213dc82b12aa018c49940d5852a117c34282e50eb2199c06a84171f0a03fc58d833d02150136207804d06d21212026c9e3121201344f282c113820a540e5404d921211344f1840f08be09ec4f38469090227643b086c30702277426c85f713821d6c147804c8703279c484844d1b86097c3c8877684f71a141ed82e50eb20da42f189df04f627721bbc3150e110dd65908aab00c62c7a0a3c1470d350dce30e819108750da61be89e2845b0a94116435d823e046479243559cb2045c725434d80a22b5a1a2c33f0ec10d0e1be857d042a236a19fc45b0d86429c6ce844f0ed621c406f80970bc614cc1ae4023877a008a19bc16924c50c8e31f85eb12d90c5601f852d034d0c4e233829c861b01445814309a14e1b0c149844f1b3a196c04b80df0a664452183c09701be0b9e29985e3222909ee073827a857b166427983ea853b1034240422f86fa263a10dc5590b9d0406080897283bb1a9c0574193889611344b24171815a15841ac416b8d0e163c39541458546051208dd1ed09264362062d14506720d64857853080bb0174054c0a9061a0842054c30706260c54738406b80d6448c016405d9d2a3a1a005c00d00150066041807f004d000e02e80030ad23ef2001c05d003202a4062800314e1031614f81610572)) (q (ReplayFast.packedGroup 6 0x3720e6d0d1222e073413e41138d160a8415d409188361a2c150845f002e33b4089808705b60b841e1823902a602bc29982290bc200a41ef81e70c2a181404880b301bb03744ff8bff175503761c8846b17fe0bdc3b0897701ba2b621c8c46705ee1d7c3d58a0921862812170c08705b6445c1d4411388361a2c150845f052a005c1708225048e0c0408983c30472065c30e843a8227044c38883588543124c24a82a085c3106c15dc017052a0aac1d0868b08be4c2453682f70ebe26bc15d839104fe454c1e1865f0bde054c950870d06b20b8421c80c91bca0fd215dc68b08be005c155921521a20aec0bc8113065a032c03f80cd1e4e0d647dc8c9282270b8408983a9890e165215dc0ab01060d6415d832c8743465c8a8827f0e423d3a1cec1d30591001615982250d7248340c4806d1b0a071c00292228243105c09081191ccd0e064dd83811351049e09380ff0eae28221c8d1e914e90e2e1128423000208f203bc07d031601da1c4d18b0ec10d761ae80268707097463d4377a66e06da1aec25b013d059e040816686ab0d741aa4375a57a216a0d6c2f7090211344bd4101817e06b408041419e4e050413f913a86df4c342278aee8087010c920414182823c9a1a8c27f1d850d3613f833704b90cf61da80ae863b0a3c2268136863701b40c483159f2208320acc78702b20832189d13b01da0f4a172c1d307220b9207bc45f044a03dc8a942eb84fe08a40e9820a85cb1e8497581d285b7063428581b6858f24bc49682c11239098620990bd011e076a11ac7610d86205c1a64231952a2a4c1608a4483b703a401341cd84664b7a0bdc92302f6039c536417b924604dc1478a3e82b3082486890cf09e60972094c1c105364bea080cc930411027e0e3917e811f0e3c883401b911e394200bc017009a0094200829502f60a8c39981030da6112c22687b300360aa4118925d011e17dc04f8bd7134d027e1b081e31345023e223844d1322157404f8d591325006e200817b054603fc081841f08e21814223844b004a0f1408681010aba2ea40948295055a1a1c683801b0cfa162c2198cab228a05640478c768203040c226844b039a25d43ac868505461ccc36987b3020611340808976839b040c223844b01fe10041e284171f0a2ea4342817d97ae2eaa0bdc17b044a00940be855d052a0d841b49319058e1d844158235123505ee012817d0aba09841b0836926320b1c3af8761067e1eac0bd891a82fb0984012817d03b6073426c81dc839b076c0be8261004a0f140e681dd8d161df20e6c22508b60a5432591210bee0d4c8a985330aa21d6c89d823d01d212bc0ee869b231a00540e68029034d07760c78191004e04ec19d847b03cd076e0be8a05080228243a6844d121905f613081db08964c640ee8225052a1d84415827b214e014c48b8025044a0a543b0882b089605f20eec1dd004a02b44868223135d07764e2844b26321d8485383a51409076e130827b055a009414a83c5140e08940ed80ad050a337c0ee84af1db605844de41dd8c32184c0ee41db84f628d414a89d3037a085448c836906ca0a3c3b086c30de24c3409b809701be3b6c0ab919303b509ee342875884c30094130855d05b64c643af87ab04f60b1c6ac811a858f08d451c427b86c2098614a826104f60894163844b26321d8441582e4858f0984012834926320b94163875f0ec21eac36187411ab2289c0288db30a12275213dc9ff07521d7c3d5817b1411098614a846504f6112c98c87610e82429c1758313044a20ac483891104c22412189c9ff236e2432175c3a505220dda13dc025052a09ec04f82db144a4c643b0874105d609844de42eb85b64c643b086c305a328944e980511231027e156864d052a117c342809f25120c5419e801a84f70094503840108be23bc34292890a6628141a189c484630a8c1e2810301fe107c238860522da4bbc8924121881e105c7af4017802e0134090836125fa035411880d504e70d045158913004a0b7450f840f067e1e52090c04d002e0b44139827b05d62fac4cb840f089611ac14a812085d709cc13d83410d6509ce13d802511de136420782eb06ea0c4c1398bec8627103c0f142d1809a005c13d82d1061b11343bf42d1932e10fc49e427b804a28a413d8a2b05a227340568913044626da168c27b05a228aa13dc29512261134207874d04f628b447789cc84f7244c226874d145a1a1413d866684d32c0c134894485cb246c48b93050e9909a616e8af082872f9c18689a6802f013400b802b02860d842ae8231881e0a8c134844b046109a6134844d009e269a0a1c1430099072e23581cb05ba21c4567853d174d072e4b6893712e6072c4b4427588d6264424087610d862ea456b805112e9050e13a878f02850af60d18136828702f4015840f08d60a8c0a186d30f6642943af831d25d2121422683751a160d444c08385134909d60158313015a0a1405e82e5005611e401d82a306360e3c22d852b04ea0fdc05e831c84eb0e3c23c86a904ea0af4164431d88d6050c852875f25d21214226837d13450c6e015847900760a8c4c8877a86271e3c18942e588960b92189c02b08f200ec3bf844d134610fc4a142e585461de2029c31b122d005e026801706c2014a16bc29126260eec2f1891109ae27fa08dd2551235014e00b840f0056) (q (ReplayFast.packedGroup 6 0x17e487c805b81be015e163926d07461b0c184933080a702440f383b507390146676868b224217dc29985510052004406d913b047e0a2c07481c7004e030c03e818b18810046890853300520d4c13f80750182030c064834e800b103c008801700de0acc029822500a20d7c0c4806d1b0a1e8408a92792146011c002405180ae264434887610d86119c11882c705ba0144525405780a6005c07b806e80a7005c03782b301b21a1414a89910d221d8436190a700b605a4055818b00a6059c61780cd00ae032c04f82df0479015e7dc835880a7144488180df00ae020c02940579322367413a8056815705a40d881af0992032c080405b802e004403780d90d0a0a54159841719da03440c5818d00b6021408280c10196080416a81672552145202dc017258206340c589910d221d848538417012e02ac05380cd00b60b7c06e81070a2a072c181897e820f005c9608331035208f42f180ee820b06340c58445013e021428a816705aa07242b6835881a3004400b806f021a036434289910d221d8c34f87610d860a541598ced05d6041405980c3019603243ae81b70516411c27f80d1040a339489986052446037c090810725d2097c09b832312e9041e361805b046a075c16889cd120e46dc4e54105802e01bc15980d905d6004434289910d221d848538295082e08342c990d906ee145422284bf012e441402d9157047e178c06e80ef932209d4989893681bb1b0c167836e81b3005c03782b30022105c34280d90c0603bc06580cd1a8a350417e849f1925036603780110d0a0a5420b80d909260374065871701df477c19880ee81bb004403780170d0a0a5406c82b3041209fc08940d9802e0acc20b82eb10b6127c28b8c6101dd01be345845f002e0aac008806f01b206240368d85063604548a380cb23ce1d6a06cc225052a454c2f7807b0c3e065c34d811522a101ee112829500f501e608a909080df1a2c1508017020a01e403780cb010e02fc778820c80df01e40828011021a188c34582a108be005c155829525fa105c06c819d0a2a3bc40c6820d041602cc064827f06b20d5c0378fb9066a08fc08380df01ba1134223822e81bb1204974876104be0a9c3618379026e260206cc2a108be0b8416d83c3015e054c114831101b208fa03cc1050022188c34582a108be005c155829519da059c06e8079019601f404380cd02b2027c02382df06b20d5c8238fb9066a10e447a823d047e02bc18f80df09fa15dc0838127089a111c0be898a824f4bf400b84810ebe1d8c3d581d90d7e049c5d94107a5fa105c1a489ff140a12041be875f1baa37641468a0081bb059c0dc81b70316063402381cd05d20372082c01125fa29b422382f70ec21b0c0bd40dd82ce06dc01382df05aa0634823825d07320c4202dd0a70d862644029844f00ad0046676801700220a5402d870905f61104082810701ba108a02dc0170022024414a847919da016c0a6841b0472145426392bd2206089c355915721ca096c320423981220a5423c82cb02ce06b4065807d019a1d2c04f82df004e0e5c1f583ed0d56488a0a6c05b002e0044165809113220acc6768087035a14440a6827f045243ac17581d3015e06a47dd919b048202cc29980df046a11ac974848104be1d8436190a7026e196c4ba42359322090c02b82930a91015e51a805713a5053602d801719da00441658087035a14440488991052a11e41598239094a18441ca814d0b8e178c143823507dd0a1e02d801719da00441658087035a14441598295012208e4252814d0bc6184416485c7072a2644190872d046b0d6407c8097046a11ac922848104be1d8436190a7027219644ba4235932208d4121c919120e0b0448b42358d221d8411a882b144908e62fd827d19624be411e41ad852a0acc0b38c2f036e062c02381ad04520b7c0e982e8835b0244159827d0516184410182c880b7005c00882cb00b603be4c882c7048611ac2408761214e020e0e5827480b706b424a801700220b2c14a805b257a440c068822722ae0a1a02dc1ad002e00441658113044e08e41ac8fb9099e090406f80ef0106264406782c70166090c23592e900b61202121c9bb00ae26a211cc0cd04b60b8c1964113892e264414a8cb101be044c7128359012e0b1c09a86c30d921d843d4848108d60e02089c5e302260b1a0d6c017002202440d681e7856619d43088382835b005c14a82cb059216440e990d9045205342f183591d860b1c06f8113998209d44de40918b26185c16440118d160a8400b8ced01220044089843106e606240658515036d0046112845f0556044c17083730312361417483c30021044e11282a108be0a5418091530bde130411282ab052a10ec0858197032a041413e80dd84b60212048c0910d160a8422f801701ba044c86985151de213bc276820d2402090a089c01701220374089868b08be0a540b381ad019601f4066809f06b20d5c16f8fb9047a08fc18f86ab041a435c95241ad8d160a8400b816708be0aac14a8ced0dbe06dc0dc83030316063402381cd05d20f0c16f802702a602bc11f83970bc21aac1f6860508c606b43af87ab0e5219c45cb4113802e4c2453682f70ebe1d8436189af05ea24c40288a4c81bb024434582a108be005c14a8113010e0b6c17083c302a602bc1e882290c0a08f419981a921c2) (ReplayFast.packedGroup 6 0x9fc221850308de0b3435085e1066a0b241b8810f1de21cea060c77f13e102de3bf89f48157040c8db8365068a27ba032c19317161acc4fb402b800a0354343802b0d5a0684012800915862e044f8895f051e01cc1a280648057064c0558687001227c401589ac81571dfc02640a989de0962046c335011900ae940802b0b0e143c10d40a78aee07ea051c37d13e9027e0568569053e42fa004c40108ca028c22584810ec2429c0048005013e21ac081825f009a196c2c785330d0e172a04fc0d5004a242c0cf833f013d028e00480d5000a27dc4b280ff080211340819265009a02cc3ee400988021194053844b09021d843218005004a028c19f82dd13de00245bd40a7800a03544fb896502e62e3a051c90b17ae259a04fc9f70cc227ba04ac36b017602dc39c854d079e175c1c64091855e4a4a047c295048d023623a834680ef44ac03b408587ee02a2041c40f178501ee0268b0c80ef09fc124406f88d60e24240406593e211ac5c083bb16e5016e1be8ac680a31b04361805125c9014e152817680a342943d584e6806f06d48b64021917e16da00cc64d0566331414d80ad00320a141b14019853607040568057025207ac35b8053004d001600b8045000a0092004c12d09021d7c85282a71fd21ad46299139079e0dac76e4005881e006423580090896001400b829509021d7c3b090a7006e008411283610efa46d44158057128a4c4c2f1875b227603a4013819524e2428c03285c3036e24c2010c005052a378400b80050556002400c8021006e11ac22584810ec2429c36189771b3a113c43883070ed50086235844b09021d7c3d5867125061374852913901f647a40dd82a70ec2429c09686430c0e016c49b857f052200842f4805080b7429c321829310e21dac0f687050976148c0df403788d6112c2408761214e1d7c2ae8295006e08941b091b5105609a470e8992806f11ac22584810ec2429c361875f0c861574155803705260b7422788710ed62b3c04b85330a8614e42f28051175633942df40518f56429409682a723d244e49418671037603ec26e81ed037e1c1201bc46b089612043b090a712da17ac0774019881e002422580050aba005c14a801900a208941b08057006e170424082730ebe1d843d590a71056241c48d80210eae178c2bb875b2276428c0ed4037802e015c112844b052a119c2408761214e20ac48380210bc61d6c89d80e90cda00da028c005052a378400280090032112c00b80510b8212043b0833f1219014600480190896119c240875f0ec21eac87990a70d86119c004805112361dac2f180a280a3429c36183c5073624344e287fb0d2e367422788710ed627ec07080970a66150c29c85e506f2449c19a92b909c61d4200cc005003208941b0844b052a046c23484810ec21b0c853882b05ae241a00cc90d1bda27fa004c005052a378402880050aba005c15582950012089402b805b081e01bc22689a717ae3b9467c834123fe1d7c242837925b6104c00c406f844a11ac155829509021d7c3b091b50d86269c581831d261a037c04b925d1db63a642f88001030a428c042827d032e1a6c10680f90166499202dc46b132219743af8761236a1b0c0a1400980a200142ae8ad7002e15744ba844d0556103c004401984c20064318400988d604b42408975177a22cc3af8761051e47a432282a70d8606ec92292e90d6a0c74070870501fa02dc30380e500110146002855d000a0a540288de1147101464e98919051e0da40028017081e0aac14a84690902281c3b082250d860b4418e813901be025c92e8edb1d3217c4000818521460214823827d032e083421d869b0196187408a8187212100de93880268023112c14982bc800b009400b82ab052a0ae40028ced002e0044028805b044a0aac14a806f031201b46c286b9066e00dc03ac0c30eb901be11282ab052a015c8ff807b0cea184c30c90a304b6021401380ed04f9016e00b800500220894155868b01b6062403680d71b09014611282ab052a015c028870905f602442c883130cd90046207801080af071c060833b014e0252029c0c300e900460028017052a0aac029810d0726004402b805b05ca03b4055818b040e0d7202dc2e907ca096c01380eb010249fa02bc005002e0a541558053021a004413d806f0bf2015c20c805b077d015e002806f0bf2124c0298017052a0aac086801108ce09ec1c9807700ae131c881835901be025c041844b089a25d2041c4810ec21b0c09a897512e60b0449b4077819601fc0a04057802e0aac14a832d0f0e1c5c02b80cf0412037c1a8406f800a005c14a82ab00a60434008827b07260b94174806f083201dc42d875505d610b40cc82de80ef178c23382c724da12043b090a70ed629ca037c2e9003201dc196806f0f0e0bac42d40778a2e35d424e856d0e1901be199832d225a1e1c175820b04763b0c0e4906706b100461c98ced0d1644842fb80110a66036c89d823f047a00a411b81c7004e030c0ac807680a7001400b82ab052a116c676838f00a20244029808300de125c076833701560d34140818b05aa0cec221406f812201bc28a408381220aac14a8167035a032c03e80cd008e027c16a802707e60d32037c09105960aac7d88413217a17c4062808f01d2074c12e808c80a7005c002829505560144165845b00a6)))) (q (q (ReplayFast.packedGroup 6 0x84a0e6c1cd060a087c1bf41cd860a073418582f31cf9073673882ff2049052e0a5847302a5072e06f8546837f000c0a641b1842a031a0d6c00301b90386266823c813b116423b870b19ce151c3ce809d01c2039c01d41a38f1621c20d0c4931f2904960928f21023e394a092c119022e391a00dc01b024a048c720419f8506000411d419d8bd603720ccc0450021064e08280bd028106366f08295026d022e18181b70115062e1fc86c70b5a16d4849418784de35a2034cf9900d106167cc805083030ac40e9927a800b00148e84003800a000a0bec00523f505ee002828882ef00146474173800a48120b4c00515c9059e0028bac82cb001442a415d800a2aca0acc00513c1054e0028b48829b00145f8414b800a2f620a1c005133d05060028b1c827300144b84137800a2d5a09ac005173904ae0028b92825300145db4127800a2ee2090c0051749046e0028b38822700144ca410f800a282a083c005122904160028a02820700145174101800a224207ec005158903ee0028b6a81ef00145ba40ef800a2df2076c005170903a60028b8681cb00145c440e3800a2b4a06ec00515f5036e00289ce81b3001457640d7800a20b206ac005152d03460028a628193001452a40c7800a291a062c0051371030e0028a708183001455040bb800a24fa05cc005134102de002897c815700144b040a3800a263204fc005154502660028a90812b00144954093800a2a22048c005153d022e0028a7c810b00145984073800a254a037c005167d01a60028b4680cb00144ce4063800a2ed202fc005146101760028bc680b700145194053800a2fd2028c005169501360028afc805700145b04025800a2c9a011c64f0ca202ba010c6930a3900662748090802f0174042801704220c2c81f4017862e4b3a008c00513e500266ca8005800a0094026844d00420a4c00c84690046002434b801113d610341bc848102ba4cb43b085330bc61b0c1314011809a0064234802105ba0a4c226812b00a204dc07280e100761d7c0394009802e0044012804d003211a401082dd00c6002422689ef158222240344023809a00640108017004a00440318009089a27c44468069158500660268021052600940088009089a00644fc8b8308d60b745bd845b0d2e2d94206837900de4cb406f85e321f1008600b80250022018c2ae8009009a1134095801913ee2e3c5c08ac908d60a3c011805116f204dc06f80e501c242f401d805b16c500460268025002e00ac234801113ea00844fb829305ba27bc029815d07ee0e7a029c5330a7a00e44e14021802227d40158017009a1134012809f13860a3c02980a30af242743b087650d861e3418e8dc301be27bc85e802113d5014e026844d01c627c2008c02b009a113400b805f00a646a4008889900d22b1a008c04d08d20b74149844d0256009400881a301be0394070844f0076025c3af879d09020e941fb91af1581014e0158469009a11340958025002e014c5c5809f158e0a3c028831d1b860394070803b070d014e015808b009900ae026844d00322e344fc802b00ca013400b80190d86429c22783a510e2025c2598aca8057103c029804d0032005c0128b8f013e2b2c147829908d62e3445082ab089a07c4240806f0ebe1d845ae80df01ca038407390a50d862dec09c8353217a02645b283850a0600ac28686e314ce06040c4827721a63f82029c04d0032005c23582ab089a2e0c200836501fe1d7c9328b5d214a02cc5338189062a09da026c90b002e0134012800900a625940c987c90032259c031893500d30a44153812d08d2191420780730eee0eec35a924525d205743af85810afe181c07d836b0a861514380873880c702b41ad404d809a258a029c025009a15744b1404d881e242c00c852512cd00ee3d590a50c8a0a9c6299139250619c40a58094807302b486e4017809a00ec00b802500c600e4034844b1216024c4f8869700a5024e00484010e9a27d2034c0630076005c48589f7089a035411689f480a7014c4f5403980c60a9401d8017069227bc204803880c700ec00c801713f100ee01d804c80b71d7c14e403b861a013c00b801912cd00ae07e80bb027d0066015803b004a016c14b80ad003223bc031819316b22d6c03290cb12b501963b0909c80c70ab4032859300d1016e4288005004a00ac04980a300b602ac148806308d6258c03983bb0ec20cfc5bb40ab86fa2e2a049c0050326024c05593230ec2429c1d2893506ce0a4c002802526461d8436190a7089e04dc385865b0cb2025c06f82e7158102ae0028025005627d44b18ac7018e01cc3b086c3214e4c34994865a812700ac012800503262e2c4b289f715920a3c207932300de1d843b280df01ce2d6c361878d16f2024c5c08709217a15dc5b180218a0600842374093a6461d7c852803b13ee2d6c2358c030166299404980b880cb070414b90dd050a0c6201dc02b00ca0a64342804d004a005c01d83dd0cce11e429980ab13e22dfc21f8ac28157100405580b70802078a05bcb7f12c6113408140ab93ea0d0c4e140658056005c026806512c6242c161896480cb064c01580650056009405580c1016e103c6f684790526119c1be82c1213a15f43598d29265a270c3af876513de26b429985e3052e02b4879878d08b61a5c1c7933503d60a144f5852b02ca) (q (ReplayFast.packedGroup 6 0x3a2c78791d7004a044c10e40598176131c01a84c920fe132c0039035007a473436b859d1fc6143c8288061114e04d468f8138806b00d42878511092604643a58692804b016474691d7004a421c088906c8233132c05d8007098e13240a186e3223e04647f84143817604d67e68fa51ff100d625880bb0996001c0ea815b0db61bfc36b859d092614440d7874b0a1e04d401a82190b4e414c4538fe4826b326c0f88216820f132c05d8007098e13242878511092604d40d7874b210640f47f3900d20b204640ea80610dae1b842ce8107211104e60f88c9b20f904d605d85110356469409a410382063fc209ac1652079046601e824f239a402c0ea907e822719d4867410f82a245c207bc0f7206902e605c9036820f229c0f88c9a800b001480f41039cca040c7fc40f7a0a2040c74540bb8a1e0104288812a8173040c08c9052815702ac82a8e8f020640e2055c0ab2056043c73a40ab823203da053c69b034a10ea04ac225066e0512039c04f00a501c609c800300e2003c0394071812a02ac05380bb052e3ba409a81610d1601c40dd920d2586427a038c0a701760a5c7748107028604d41128bfb0d16178c1518041017201c4302861b022603fc3e284030d9a1b3c23890a70d3e107c31f85b10ca901c6326822509f60aa48b6843b095e01c40c88709025e417a05cc107026a320c02040a7820e0a8c0a181350082190c0b982a9052208540de80ab052a08940c090a50dea33e438287330172044c30d80a70e11060629e86ef0f3a101c6888656826b041c0078073009e02e41b080aa822f041408b8139000604a409b85470a7a038c299853b026a02b46ce86c1214a3f040bccf99028105d626a8222821334c4084416b8aea01b40788f4682cb3a4c081905882a309b48fc414da076415c0818e9081ef3a0c07b8e8e8293023c06140c1818203620a3c147029207dc0f98f5882933b440fa8ed8828f3d547b181f91da504f6059813d0dee07fa026c7b702ca013405a80da828b06d419e413b85e2472a012c30f004904ae1bd8024823b1044012411986160092087c2ff0049040e17c802481ef0bcc01240f38a060092076c6471f7903ae15881be81cf0a5411d40d9842a07f203bc28100ed016602c80f6818f008c17640a388a2116405140c18dee051205bc1070082036c02f870b00220a543d286f3001e08940ac840702ae114c031408182920f241e38f6680fb3d6c0a483cb1ffd012e0c586c700961b1c2d485af2031009e040807d004d024e0a8873c8037024c00d4017802e0ccc01240999ebe3dcc2d68f808127045c08e81191c89022e04581ac81230b64012408b887e054a041c083083615d4078817d00da3d1a03cc0e309b604d202ec32d039a0092015c2b5056e0a2a012c12b016e043c001805d001e00940158295044a20ac245406d81ce02aa034c2250552051a032c1591a16016a031c2951db5015e22c82650169011e00181288083018c00180ed020601940078225052a053441586cd00d1008602380fc801f010406880410022003c0208ee501c9003e0c4800f055647c40b5861900423ba435c86750196082c0db81af09960972010c18923e209c435781810a0a032c2888020809740542d29016801f003c020929501a1003e1578041001e0ae4137825503120342023c0e90a7a03b2007c06d008e0adc0074047855e494a007c00300da0104023800f00ae012c03340758182031c04a84db012501b610181ee8097012c357804101a1012e023800f04b6015c00180410196081c0368359035e14cc02580c103960252036c175036e10f41ac40578aee0abc02081c1025e05442a790bf03ca1adc1a5818301e602cc0cc909701c9011e020804704fe08ac013841500ae1abc03681510d9501b6001806781d203f405584db01f5011e0238577055e010412a8257040603e4145864d002233f40724041808a0a54001807501be010421d806d00f2010421d819700ce042a020c07501be000c1128295008a0abc020819504a2022c174809101ba02ec66085e32276009c0ce839301b1022e020818900ea037c0018295008a01e610180790bc6076203cc189032a089411e8bf90715010603a80030efa089414a8045055e361403c80990cea01048fe920b022a08f434586750b86187c0db849702f1010633a82af1b0a000c1f483e70d16170c04580cb008208240e3866c8133089403a806700f313c430e90a3231901d614a8045055e03ac03a84f109f2083406584eb00f101d614a822501d608fc2ec8e99033e000c157827d04ba026403a91c480f3089430e84f91b0a06dc03c40eb852a3b6c0cf843b021606540cb813b034e080c033c003044a428c14a804501d6067c76d823f013204ec21d9295034e019c7618201019d03ae001822521460a5415782e901be463433680eb227601042f181d7252a07660608cc10129075e12883e907ce0f04045c32f01150246001822521460a5402282af05d21a6c0858783032e075c0488099012a037c2a38cc10a66178c1ba85c881330894157819f1db608fc74c9223027617c413e40918d36065c1128783055e0a5404a80911bda14f404c80290726411c189802683af000c06040f789c24752073c0e701ed02d62bd928519fa425c05a87ae807711dc01d41bf836a09520a5c00300be052c0df41d38562) (ReplayFast.packedGroup 6 0xa5408480df00e208f40058177000a01dc00c80130c5e18ec7c140198016000c00bccc10251004e20b839b0012001427780130642002c0bb80530356006400b862f1cad0066002800b02ee014c0d4862f1ea5005e261802f02be1b748cf8713185604ec02a8f6a8017000c005805300e200140d4806301be089414a823d0bc633040c480490006014c0028189001601c400481a900c6037c1128295047a178c660815300be0a8c3be868b09de4864154818f000e008c0bf812f034e031c0dd85f10c2645b425780f9237e1c242bb813d0889002e0298005031206a4038807b00ca002c00885df0915002e0328053000a0624001807b001213bc0098071016e0a8c00b800b08260084077921f10e1002e004800509de004c1908053035206ac00180f100da05f42ba8e491e723d0c79a800b1e56015419440178006001402981ab002e03c4036817d0aea0b14724401780e2000c1cf8066802714740038514801701c40518012800b001400580cd0e2a032c00b800900061e7c28b849d09d6006400f870903a606cc2138433056e0d5c0278628803f083400480030d16007c21d807a80330024002800b019a1c5400b851709d6032c3cf820d0a3a0c9c001801905921a2c0354019841a00240208177021a02640a3840300dd005e0058087000e0024001851509d2005c345807500321df403d80cb003d005e00380090016021c28a84e9093a0244164841905a6005c03c805701d5005e004804102ee043404c4005801600240208003000a005c00380870a2a024427484ed034200d403a82c902ee043420c82d31efe169c7c040758012000c34580cb021e01ae00f8140806b00240208003006a0b24345901d203e16948064035821a106401a40178016005c99b800300e90016005800900d601e428e8325064e00240208003001e1a6c03d81b10022020406a83f10c361a2c002408181fe100c7af40798012001c04380a680d7002c004800300f21a2c1588081000e021c7788091059201aa040c009011e034200cc00b0012001c04385150122006203cc0f900120104001800f0efa01ec05b80c101f900d601a816680d7095402bc22b22d10136001804980d6017a021c0090082031406b80c900ae027a005c00b05560ab41548047018606bc0ab804324be04da021c07100120104026814080170124029800b1b0a03e400181af0012058405b800f00e2010423a804301be01ac8ee8547054614f40ae406b80120104001808a80b314cc29480292419010e02480530016361421d82ef000600243be81af00b219dc00381b521a6089414a8001047e488c2f1804308b60ce4195848725860ec2021c049001610ec302800900a606bc112829502c2003c03884ff000605a40a5854710561e4c091863e8017012402981af00b247c4007800900160a5c0b180430bfe01ac384866d09d20294346406b80f60024008804100d611cc2be80bd00f213a407680fa80f33b2c08f8e3e8087002c14b82b90092003c03d80090022014c0d7805923e2001c020825304b21a640aa83a7086a11cc07d400b8092003c02981af2522002c0214059801e002402080030d160ae43be8297002201ec948859b001612a2024c053035e002400180590d160ae414b8295252201248cb835480b3016409b4065800603a202cc04700a606bc0b080090082016402dc53d01c5016603880091bda014c0d781610006339c04b80590ae2419c29391450241016600480710a8e037c6f68053035e0584092810d08f2020c09090bd00f1014e004814901a1013e004808f04b204548dd403b8012010407182150281005e00480031f41002600b818d001100ce0bc81048013005c0938017020a005c09b8071054e04b400b80470526116402780e300b21ebc3668053250619c4629913901620aac2bb8605001202cc107827f0392016c299854719ce21c406980330f3a1e9c6a6803a80b7011c22c8293052a009405f84ef019e025c95e844f015e1b242f087a91971016614982950c861b0c853844f10e2074413582211055014e366819318a5013e00b804702e201e48d48081028100c625a853302e9005e0018017001e014c0188071052a005c112800f10561ebc027826700c9013e0188225052a01c400b882b0d9a003c0c2805a8063003c03d80170022013c0724017806201640388361001e01ec00b80a901560a8c07787330d9a03f43618841067e03ea055c361002102a641b80a9001e01c405584d30f5e019403884d30d9a003c15f81848157000c029c05f00a6013c0a940a981ca0044007804f00f5004e009876a810302040824049835e06dc0249290800b166c0024013a19a004a053c09101521452048c51d000e434a041c4df000e1472040c04f024d01f6048905a80c305f420b8060802f01643298017082e0d840be8061849605aa02cc00306c203a200bc0170062011a00bc3610ca611e415686870cfa020c0688513010e01741f18016807b1e6c0534035810201f2012c5c900960102003c0bb098e143c28880070356469408180f7004a3efc01a40258176144400391a50356131c07b8103020e143c012814d0cea00d601a85a7008100d605c8e8c804b13242888007234a06ac31780aa800f041c26580bb000e131c264850f0a22124c01a903520fe3f8c01e91cd0dae167402c874b048a))) (q (ReplayFast.packedGroup 5 0xa6c00480030a660164014856b029e038200bc6790cea022200ac00d0016001400a80cd01861a6c3f8805c802b001c142800d055a00540b68017029e08940614017800e00540b7800d055a0a6c0f581c5006e030a00ac001000e0a6c004800303d2061c07086bc801b0004006800705360014004800302c2308c06680270b3e3454698839301e90006006800b000e0a6c0028003015a000485c81611a2a09e461182b9004e167c69883931cba042c24f8e168003001c0568285001a002c14d80050012000c000802d01861df411282a919da1a2c0158cdf007e1c2400a817b05a600f420c905b211a0db478a4015800e02b40028009008204cc025918d0135004e0058007008e134c36680328003001c00081c504f2002c004800301861df4034869b22da1a2c0cd8613036a191c0b793348003001c0568285001a002c14d8005001201040f581e5000205b40d38013055a0b5411b81e1022e0ae41198019002e00548d8801b1f1218bc7c5401b801201040bd85b500fe077a00cc0051ec218e47b24017800a002402085ad0b563dd200ac005001201047b18f870b6a3de2009c00b00e2010c023400d802a0074003829b001a024c00081310386069c05290b90185002e0228007800e003c0018129000e003c0388009001621c43ce90a50f4a1e342a380df19ce025c0098041022e00140018475027e030c09b80b3088a03cc09585b70aee0db47dd820d039209348d290af20c1004e003800f0209002e00180070016003c094400b8012010429e8007001e038a003c013001201040ac80070006054c29e80711bda046c26d80850a8e037c064801901e6005c08e870b0f4a1e34005805100f60014095803b0b6e15dc384841900de00f403e4019800a021c85e81b70f0e017200bc013000e01c40ac80c90006054c0048ded0236002c02880410a7a01ec14a8005202a06840a080590129004e0048041000e08540388005009a1edc0ab8013002e031404381b8802f002403880410e161e7437a80d88027001c0048071008214f4079812b0345002e1488009008214f4096809c800f057406d800301ba3e6436686c3214e01c43b58d9d01fa178c06f875b01c50016002800b026d00160058053000a01c402382230062025c24640058026001406f80090082002c038800700b6151a003c00b008d001600280530352002c14a81090356001c27780090006039c120801b21d6104c90c4013800a014c0d4800b052a04240d581770026077c00b8f1b023e393200bc00500a606ac0048041000616b42d98125087a395408f8f22802701c4005800301be004c2f180168027001402981a90016) (q (ReplayFast.packedGroup 3 0x3a400480050002001c8d480e48013000403d80090006017c0028072801300240008010801301c40028001000e073c0048041020202d40724005802600040048041000601c4007807b000a0184008800d01de1f1436690a709560cfc005400d80020192002c013001e0014001800100f601c40748011001a15cc4384005800200140048041000603c42ba817d00da3d2c79885b51e85004e0008136801b0004004801100e2001c02085330a76002c05680390d2e116c142807b014215f4095808c801703ec000c0010012000c0ee801300e1000600680c3002a0034156800b000a1df400b8709022a00941128001000e) (ReplayFast.packedGroup 0 0xe2000400880010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36812 : (runProg 6 (evenMask 217) (s36812,get4 s36812 0) p36812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h39 h60 h64 h72 h76 h80 h88 h96 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u72 Z811 72) 80) 96)
  have u78 := (R u96 (R u80 (R u72 Z817 72) 80) 96)
  have u112 := (R u96 (R u80 (R u72 Z823 72) 80) 96)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4219 u79 79),(R (R Z7659 u64 64) u88 88),(R u1 Z3 1)⟩,⟨Z1186,(R (R Z5252 u27 27) u79 79),Z1186,Z1186⟩,⟨(R u12 Z2249 12),Z5956,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2996 u124 124),(R Z6650 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z4422 u26 26) u27 27),(R Z7810 u104 104),(R u72 Z179 72)⟩,⟨(R u93 Z1494 93),(R Z5380 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6120,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3263,Z6852,Z3263,Z3263⟩⟩,⟨⟨(R u12 Z521 12),Z4720,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1826,Z5505,Z1826,Z1826⟩,⟨(R u60 Z2639 60),Z6284,(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3559,(R Z7131 u98 98),Z3559,Z3559⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R Z5156 u78 78),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z2042,(R Z5641 u26 26),Z2042,Z2042⟩,⟨(R u39 Z2804 39),(R Z6482 u88 88),(R u39 Z2804 39),(R u39 Z2804 39)⟩,⟨Z3813,Z7379,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4276 u20 20),(R (R Z7733 u98 98) u104 104),(R u65 Z30 65)⟩,⟨Z1254,(R (R Z5293 u79 79) u112 112),Z1254,Z1254⟩,⟨(R u45 Z2299 45),(R Z6000 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3047 u124 124),(R Z6686 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z267,(R Z4465 u26 26),Z267,Z267⟩,⟨Z1553,(R (R Z5410 u20 20) u112 112),Z1553,Z1553⟩,⟨(R u113 Z2513 113),Z6160,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3335,(R Z6951 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z580 12),(R (R (R Z5075 u20 20) u26 26) u78 78),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1852,(R Z5530 u27 27),Z1852,Z1852⟩,⟨Z2681,Z6374,Z2681,Z2681⟩,⟨Z3656,Z7183,Z3656,Z3656⟩⟩,⟨⟨Z985,(R (R Z5186 u78 78) u112 112),Z985,Z985⟩,⟨Z2146,(R Z5678 u27 27),Z2146,Z2146⟩,⟨Z2840,(R Z6554 u98 98),Z2840,Z2840⟩,⟨Z3875,(R Z7524 u98 98),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4314,(R Z7749 u98 98),(R u65 Z63 65)⟩,⟨(R Z1357 u92 92),(R Z5317 u20 20),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2326 109),Z6034,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3105,Z6748,Z3105,Z3105⟩⟩,⟨⟨(R u72 Z329 72),Z4568,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5436 u26 26),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6202 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3451,Z7017,Z3451,Z3451⟩⟩,⟨⟨(R Z747 u16 16),(R Z5098 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1924,Z5573,Z1924,Z1924⟩,⟨Z2751,Z6414,Z2751,Z2751⟩,⟨Z3708,(R Z7268 u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5208 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2187 u98 98),Z5757,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2868,Z6584,Z2868,Z2868⟩,⟨(R Z4130 u78 78),(R (R Z7545 u64 64) u104 104),(R Z4130 u78 78),(R Z4130 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4364,Z7782,(R u1 Z104 1)⟩,⟨(R u29 Z1472 29),(R (R Z5345 u20 20) u26 26),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6076,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3196,(R (R Z6819 u88 88) u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u12 Z460 12),Z4620,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1799,Z5472,Z1799,Z1799⟩,⟨(R u49 Z2588 49),Z6242,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3498,Z7086,Z3498,Z3498⟩⟩,⟨⟨Z920,(R (R (R Z5122 u26 26) u78 78) u112 112),Z920,Z920⟩,⟨(R u39 Z1978 39),(R (R Z5612 u26 26) u112 112),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2776,(R Z6446 u64 64),Z2776,Z2776⟩,⟨Z3759,(R Z7337 u88 88),Z3759,Z3759⟩⟩,⟨⟨Z1139,(R (R Z5230 u79 79) u112 112),Z1139,Z1139⟩,⟨Z2222,(R Z5838 u112 112),Z2222,Z2222⟩,⟨Z2942,(R Z6610 u104 104),Z2942,Z2942⟩,⟨(R (R Z4172 u78 78) u112 112),(R Z7606 u104 104),(R (R Z4172 u78 78) u112 112),(R (R Z4172 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4236 u79 79) u112 112),(R (R Z7663 u88 88) u104 104),(R u1 Z18 1)⟩,⟨(R Z1195 u88 88),(R (R Z5257 u27 27) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u12 Z2255 12),Z5966,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u60 Z3004 60),Z6656,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4441 u26 26),(R (R Z7814 u64 64) u104 104),(R Z191 u76 76)⟩,⟨(R u93 Z1498 93),(R (R Z5385 u20 20) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2490 49),(R Z6132 u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u96 Z3305 96),(R Z6857 u104 104),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5059 u78 78) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1830,(R Z5514 u26 26),Z1830,Z1830⟩,⟨Z2661,(R Z6292 u64 64),Z2661,Z2661⟩,⟨Z3613,Z7139,Z3613,Z3613⟩⟩,⟨⟨Z967,(R Z5164 u78 78),Z967,Z967⟩,⟨(R u45 Z2084 45),(R (R Z5646 u26 26) u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2817,(R (R Z6490 u64 64) u88 88),Z2817,Z2817⟩,⟨Z3826,Z7385,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z35,(R Z4288 u20 20),(R Z7737 u98 98),Z35⟩,⟨(R u93 Z1287 93),(R Z5299 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2314 109),Z6008,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3051,Z6694,Z3051,Z3051⟩⟩,⟨⟨(R u72 Z285 72),(R Z4476 u27 27),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5418 u26 26),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2517 113),(R Z6168 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3351,(R Z6992 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z618,(R (R Z5082 u20 20) u78 78),Z618,Z618⟩,⟨(R (R Z1865 u98 98) u104 104),Z5547,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u113 Z2714 113),Z6382,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3680,(R Z7207 u104 104),Z3680,Z3680⟩⟩,⟨⟨Z1019,(R (R Z5193 u20 20) u79 79),Z1019,Z1019⟩,⟨Z2156,(R Z5691 u27 27),Z2156,Z2156⟩,⟨Z2846,(R Z6564 u98 98),Z2846,Z2846⟩,⟨Z3879,Z7533,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4320 u26 26),(R (R Z7762 u64 64) u98 98),(R u65 Z69 65)⟩,⟨Z1401,(R Z5323 u20 20),Z1401,Z1401⟩,⟨(R u45 Z2331 45),Z6048,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6761,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4576,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5441 u26 26),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),Z6210,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3458,(R Z7045 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5103 u27 27) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1937,(R Z5579 u112 112),Z1937,Z1937⟩,⟨Z2757,Z6422,Z2757,Z2757⟩,⟨Z3718,(R Z7277 u64 64),Z3718,Z3718⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5213 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2198,Z5785,Z2198,Z2198⟩,⟨(R (R Z2889 u88 88) u104 104),Z6592,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,⟨(R (R Z4137 u26 26) u78 78),Z7559,(R (R Z4137 u26 26) u78 78),(R (R Z4137 u26 26) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4373 u27 27),(R Z7797 u104 104),(R u65 Z118 65)⟩,⟨(R u29 Z1477 29),(R (R Z5353 u20 20) u27 27),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),Z6084,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3209,(R Z6823 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z495,Z4668,Z495,Z495⟩,⟨(R Z1813 u103 103),Z5479,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2602 113),(R Z6256 u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3505,Z7090,Z3505,Z3505⟩⟩,⟨⟨Z924,(R (R Z5128 u27 27) u78 78),Z924,Z924⟩,⟨(R u39 Z1987 39),(R Z5619 u26 26),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2780,(R Z6458 u88 88),Z2780,Z2780⟩,⟨Z3763,(R (R Z7342 u64 64) u88 88),Z3763,Z3763⟩⟩,⟨⟨(R Z1144 u88 88),(R (R (R Z5235 u26 26) u27 27) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2235,(R Z5856 u112 112),Z2235,Z2235⟩,⟨(R u60 Z2957 60),(R Z6618 u104 104),(R u60 Z2957 60),(R u60 Z2957 60)⟩,⟨(R Z4184 u78 78),Z7614,(R Z4184 u78 78),(R Z4184 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4251 u79 79),(R Z7671 u88 88),(R u65 Z22 65)⟩,⟨(R Z1199 u88 88),(R Z5276 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z5980,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3037,Z6666,Z3037,Z3037⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4449 u26 26) u112 112),Z7825,(R u65 Z227 65)⟩,⟨(R u29 Z1509 29),(R (R Z5398 u20 20) u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),(R Z6140 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,(R Z6861 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z5066 u78 78) u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1834,(R Z5519 u26 26),Z1834,Z1834⟩,⟨Z2670,(R Z6362 u98 98),Z2670,Z2670⟩,⟨Z3635,(R Z7148 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z971,(R Z5176 u78 78),Z971,Z971⟩,⟨(R u109 Z2115 109),(R Z5666 u27 27),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2828,(R (R Z6538 u98 98) u104 104),Z2828,Z2828⟩,⟨Z3854,Z7492,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4296 u20 20) u112 112),(R (R Z7741 u98 98) u104 104),(R u1 Z39 1)⟩,⟨Z1341,(R (R Z5305 u79 79) u112 112),Z1341,Z1341⟩,⟨(R u109 Z2318 109),Z6016,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3060 60),(R Z6706 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4496 u27 27) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1592 93),Z5425,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,Z6182,Z2522,Z2522⟩,⟨Z3359,(R Z7001 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5087 u20 20) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1869 u104 104),(R Z5554 u112 112),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2731,Z6390,Z2731,Z2731⟩,⟨Z3689,(R Z7235 u88 88),Z3689,Z3689⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5198 u20 20) u79 79),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2165,(R Z5696 u27 27),Z2165,Z2165⟩,⟨Z2853,(R (R Z6568 u64 64) u98 98),Z2853,Z2853⟩,⟨Z3884,Z7537,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4344,(R Z7771 u104 104),(R u1 Z90 1)⟩,⟨Z1406,(R Z5330 u20 20),Z1406,Z1406⟩,⟨(R u45 Z2335 45),(R Z6056 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6772,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z406,Z4588,Z406,Z406⟩,⟨Z1735,(R Z5448 u27 27),Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z6218,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3464,Z7055,Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5109 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1948,Z5586,Z1948,Z1948⟩,⟨Z2768,Z6430,Z2768,Z2768⟩,⟨Z3733,(R Z7312 u104 104),Z3733,Z3733⟩⟩,⟨⟨Z1105,(R Z5218 u79 79),Z1105,Z1105⟩,⟨Z2209,Z5803,Z2209,Z2209⟩,⟨Z2893,(R Z6599 u64 64),Z2893,Z2893⟩,⟨(R (R Z4144 u27 27) u78 78),(R (R Z7577 u64 64) u88 88),(R (R Z4144 u27 27) u78 78),(R (R Z4144 u27 27) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4386,(R Z7801 u104 104),(R u65 Z128 65)⟩,⟨(R u93 Z1486 93),(R (R (R Z5358 u20 20) u27 27) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z6094,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3234 u64 64),(R Z6842 u98 98),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4694 u112 112),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1818,Z5493,Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R Z6264 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3528,(R Z7094 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z928,(R (R (R Z5133 u27 27) u78 78) u112 112),Z928,Z928⟩,⟨(R u39 Z2001 39),(R Z5624 u26 26),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2784,(R Z6466 u88 88),Z2784,Z2784⟩,⟨Z3773,Z7363,Z3773,Z3773⟩⟩,⟨⟨Z1148,(R (R Z5241 u26 26) u79 79),Z1148,Z1148⟩,⟨Z2239,(R Z5864 u112 112),Z2239,Z2239⟩,⟨Z2982,(R (R Z6626 u64 64) u104 104),Z2982,Z2982⟩,⟨(R (R Z4192 u20 20) u79 79),(R (R (R Z7644 u88 88) u98 98) u104 104),(R (R Z4192 u20 20) u79 79),(R (R Z4192 u20 20) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4258 u20 20),(R Z7678 u88 88),(R u65 Z26 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5281 u79 79),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),(R Z5992 u98 98),(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨Z3043,Z6676,Z3043,Z3043⟩⟩,⟨⟨Z255,(R Z4453 u26 26),Z7846,Z255⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5404 u20 20),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2509 113),Z6148,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3327,Z6887,Z3327,Z3327⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z5071 u78 78) u79 79),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1838,(R Z5525 u27 27),Z1838,Z1838⟩,⟨Z2677,(R Z6369 u104 104),Z2677,Z2677⟩,⟨Z3644,(R Z7169 u64 64),Z3644,Z3644⟩⟩,⟨⟨Z981,(R Z5181 u78 78),Z981,Z981⟩,⟨(R u109 Z2128 109),(R Z5673 u27 27),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2836 u103 103),(R Z6546 u98 98),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3866,(R (R Z7504 u88 88) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4306 u20 20),(R (R Z7745 u98 98) u104 104),(R u1 Z43 1)⟩,⟨Z1353,(R Z5312 u79 79),Z1353,Z1353⟩,⟨(R u109 Z2322 109),Z6024,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 (R u28 Z3067 28) 60),(R Z6723 u104 104),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨Z317,(R Z4512 u27 27),Z317,Z317⟩,⟨(R u96 (R (R Z1654 u88 88) u92 92) 96),Z5430,(R u96 (R (R Z1654 u88 88) u92 92) 96),(R u96 (R (R Z1654 u88 88) u92 92) 96)⟩,⟨(R u49 Z2526 49),(R Z6194 u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3378,(R Z7009 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z695 u16 16),(R Z5093 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u109 Z1905 109),(R Z5567 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2743,(R Z6402 u88 88),Z2743,Z2743⟩,⟨Z3703,Z7262,Z3703,Z3703⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R (R Z5203 u20 20) u79 79) u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2178,(R (R Z5701 u27 27) u112 112),Z2178,Z2178⟩,⟨(R Z2864 u64 64),Z6576,(R Z2864 u64 64),(R Z2864 u64 64)⟩,⟨(R (R Z4123 u78 78) u79 79),(R Z7541 u104 104),(R (R Z4123 u78 78) u79 79),(R (R Z4123 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4351 u112 112),(R (R Z7775 u64 64) u104 104),(R u1 Z100 1)⟩,⟨(R Z1410 u92 92),(R Z5339 u20 20),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2339 45),Z6068,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3181 u64 64),(R Z6778 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4603 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u39 Z1770 39),(R Z5453 u27 27),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2578 49),(R Z6230 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3489,Z7064,Z3489,Z3489⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z5114 u78 78),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5594 u26 26) u27 27),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2772,Z6438,Z2772,Z2772⟩,⟨Z3739,Z7328,Z3739,Z3739⟩⟩,⟨⟨Z1114,(R (R Z5223 u27 27) u79 79),Z1114,Z1114⟩,⟨Z2214,(R Z5809 u112 112),Z2214,Z2214⟩,⟨(R u113 Z2921 113),(R Z6603 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨(R Z4164 u78 78),Z7598,(R Z4164 u78 78),(R Z4164 u78 78)⟩⟩⟩,⟨⟨⟨Z141,Z4408,(R Z7806 u104 104),Z141⟩,⟨(R u93 Z1490 93),(R Z5375 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),Z6108,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3245,(R Z6848 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z512,(R Z4704 u112 112),Z512,Z512⟩,⟨Z1822,(R Z5499 u112 112),Z1822,Z1822⟩,⟨(R u113 Z2616 113),Z6274,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3543,(R (R Z7110 u88 88) u104 104),Z3543,Z3543⟩⟩,⟨⟨Z932,(R Z5148 u78 78),Z932,Z932⟩,⟨(R u39 Z2035 39),(R Z5636 u26 26),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u39 Z2795 39),(R Z6474 u88 88),(R u39 Z2795 39),(R u39 Z2795 39)⟩,⟨Z3799,(R Z7373 u104 104),Z3799,Z3799⟩⟩,⟨⟨Z1167,(R (R Z5246 u26 26) u79 79),Z1167,Z1167⟩,⟨Z2243,Z5935,Z2243,Z2243⟩,⟨Z2992,Z6638,Z2992,Z2992⟩,⟨(R (R Z4204 u26 26) u79 79),(R (R Z7652 u88 88) u104 104),(R (R Z4204 u26 26) u79 79),(R (R Z4204 u26 26) u79 79)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4220 u79 79),(R (R Z7660 u88 88) u104 104),(R u1 Z8 1)⟩,⟨Z1187,(R (R (R Z5253 u27 27) u79 79) u112 112),Z1187,Z1187⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5958,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R Z2998 u124 124),(R Z6651 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4430 u26 26),(R (R Z7811 u64 64) u104 104),(R u72 Z180 72)⟩,⟨(R u93 Z1495 93),(R Z5381 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6122 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3292,Z6853,Z3292,Z3292⟩⟩,⟨⟨(R Z538 u27 27),Z4732,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨Z1827,Z5508,Z1827,Z1827⟩,⟨(R u60 Z2645 60),Z6286,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3561,(R (R Z7136 u64 64) u98 98),Z3561,Z3561⟩⟩,⟨⟨(R (R Z958 u20 20) u27 27),(R Z5159 u78 78),(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z2044,(R Z5642 u26 26),Z2044,Z2044⟩,⟨(R u39 Z2807 39),(R Z6484 u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩,⟨Z3816,Z7381,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4277 u20 20),(R Z7734 u98 98),(R u65 Z31 65)⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5294 u79 79),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u45 Z2303 45),Z6002,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3048 u124 124),(R Z6688 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4466 u26 26),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1567 29),(R (R Z5411 u20 20) u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2514 113),Z6162,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3337,(R Z6958 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R (R (R Z5076 u20 20) u27 27) u78 78),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1853,(R Z5531 u27 27),Z1853,Z1853⟩,⟨(R u49 Z2682 49),Z6376,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3672,Z7184,Z3672,Z3672⟩⟩,⟨⟨Z986,(R Z5188 u78 78),Z986,Z986⟩,⟨Z2150,(R Z5679 u27 27),Z2150,Z2150⟩,⟨Z2841,(R Z6556 u98 98),Z2841,Z2841⟩,⟨Z3876,(R Z7525 u98 98),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4316,(R Z7750 u98 98),(R u65 Z64 65)⟩,⟨Z1358,(R Z5318 u20 20),Z1358,Z1358⟩,⟨(R u109 Z2328 109),Z6036,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6756 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4570 u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5437 u26 26),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6204 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3452,Z7029,Z3452,Z3452⟩⟩,⟨⟨(R Z748 u16 16),(R Z5100 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1931,Z5575,Z1931,Z1931⟩,⟨Z2752,Z6416,Z2752,Z2752⟩,⟨Z3710,(R Z7269 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5209 u26 26) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2188 u98 98),(R Z5769 u112 112),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2871,Z6586,Z2871,Z2871⟩,⟨(R Z4132 u78 78),Z7546,(R Z4132 u78 78),(R Z4132 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4368,Z7783,(R u65 Z115 65)⟩,⟨(R u29 Z1473 29),(R (R (R Z5347 u20 20) u26 26) u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,Z6078,Z2382,Z2382⟩,⟨Z3206,(R Z6820 u88 88),Z3206,Z3206⟩⟩,⟨⟨Z466,(R Z4655 u112 112),Z466,Z466⟩,⟨Z1800,Z5475,Z1800,Z1800⟩,⟨(R u49 Z2589 49),Z6244,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3500,(R Z7087 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z921,(R (R Z5123 u26 26) u78 78),Z921,Z921⟩,⟨(R u39 Z1982 39),(R Z5615 u26 26),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2777,(R Z6448 u64 64),Z2777,Z2777⟩,⟨Z3760,(R Z7339 u88 88),Z3760,Z3760⟩⟩,⟨⟨Z1140,(R Z5231 u79 79),Z1140,Z1140⟩,⟨Z2223,(R Z5843 u112 112),Z2223,Z2223⟩,⟨Z2946,(R Z6612 u104 104),Z2946,Z2946⟩,⟨(R Z4175 u78 78),(R Z7607 u104 104),(R Z4175 u78 78),(R Z4175 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4240 u79 79),(R (R Z7664 u88 88) u104 104),(R u65 Z19 65)⟩,⟨(R Z1196 u88 88),(R (R Z5272 u79 79) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z5974,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u60 Z3005 60),Z6658,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4444 u26 26),(R (R Z7816 u64 64) u104 104),(R u1 Z195 1)⟩,⟨(R u93 Z1499 93),(R Z5386 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2493 49),Z6134,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z6858 u104 104),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R (R Z5060 u26 26) u78 78) u79 79),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1831,(R Z5515 u26 26),Z1831,Z1831⟩,⟨Z2664,Z6350,Z2664,Z2664⟩,⟨Z3620,(R Z7144 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z968,(R Z5172 u78 78),Z968,Z968⟩,⟨(R u45 Z2095 45),(R Z5648 u26 26),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2818,(R (R Z6492 u64 64) u88 88),Z2818,Z2818⟩,⟨Z3827,Z7386,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4292 u20 20),(R Z7738 u98 98),(R u1 Z36 1)⟩,⟨(R u93 Z1292 93),(R Z5301 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2315 109),Z6010,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3054 60),Z6696,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4477 u27 27),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5419 u27 27),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2518 113),Z6170,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3352,(R (R Z6993 u98 98) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5083 u20 20) u78 78) u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5549,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u113 Z2719 113),Z6384,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3682,Z7212,Z3682,Z3682⟩⟩,⟨⟨Z1025,(R (R Z5194 u20 20) u79 79),Z1025,Z1025⟩,⟨Z2158,(R Z5692 u27 27),Z2158,Z2158⟩,⟨Z2847,(R (R Z6565 u64 64) u98 98),Z2847,Z2847⟩,⟨Z3880,Z7534,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4332,(R (R Z7765 u64 64) u98 98),(R Z87 u98 98)⟩,⟨Z1402,(R Z5325 u20 20),Z1402,Z1402⟩,⟨(R u45 Z2332 45),Z6050,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6763 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4582,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1723,(R Z5442 u26 26),Z1723,Z1723⟩,⟨(R u113 Z2552 113),Z6212,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3460,Z7049,Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5105 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1940,(R Z5580 u112 112),Z1940,Z1940⟩,⟨Z2762,Z6424,Z2762,Z2762⟩,⟨Z3719,Z7280,Z3719,Z3719⟩⟩,⟨⟨(R u93 Z1088 93),(R Z5215 u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2199,(R Z5797 u112 112),Z2199,Z2199⟩,⟨(R (R Z2890 u88 88) u104 104),Z6594,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,⟨(R (R Z4138 u26 26) u78 78),Z7562,(R (R Z4138 u26 26) u78 78),(R (R Z4138 u26 26) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4376 u27 27),(R Z7798 u104 104),(R u65 Z125 65)⟩,⟨(R u29 Z1483 29),(R (R Z5354 u20 20) u27 27),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2386 45),Z6086,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3211,(R Z6839 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z505,(R Z4675 u112 112),Z505,Z505⟩,⟨(R Z1814 u103 103),Z5480,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),Z6258,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3506,Z7091,Z3506,Z3506⟩⟩,⟨⟨Z925,(R (R Z5129 u27 27) u78 78),Z925,Z925⟩,⟨(R u39 Z1993 39),(R (R Z5620 u26 26) u112 112),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2781,(R Z6460 u88 88),Z2781,Z2781⟩,⟨Z3765,(R Z7353 u98 98),Z3765,Z3765⟩⟩,⟨⟨(R Z1145 u88 88),(R (R Z5237 u26 26) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2236,Z5858,Z2236,Z2236⟩,⟨(R u60 Z2958 60),(R Z6620 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩,⟨(R Z4187 u78 78),Z7625,(R Z4187 u78 78),(R Z4187 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4252 u79 79),(R (R Z7672 u64 64) u88 88),(R u65 Z23 65)⟩,⟨Z1200,(R Z5278 u79 79),Z1200,Z1200⟩,⟨Z2270,(R Z5982 u88 88),Z2270,Z2270⟩,⟨Z3038,Z6668,Z3038,Z3038⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4450 u26 26) u112 112),Z7833,(R u65 Z232 65)⟩,⟨(R u29 Z1510 29),(R Z5399 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2506 113),Z6142,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3320,(R (R Z6862 u64 64) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z5067 u78 78) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1835,(R Z5520 u26 26),Z1835,Z1835⟩,⟨Z2673,(R Z6364 u98 98),Z2673,Z2673⟩,⟨Z3639,(R (R Z7151 u64 64) u104 104),Z3639,Z3639⟩⟩,⟨⟨Z972,(R Z5177 u78 78),Z972,Z972⟩,⟨(R u109 Z2116 109),(R (R Z5667 u27 27) u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2831,(R (R Z6540 u98 98) u104 104),Z2831,Z2831⟩,⟨Z3859,(R Z7493 u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4297 u20 20),(R (R Z7742 u98 98) u104 104),(R u1 Z40 1)⟩,⟨Z1342,(R (R Z5306 u79 79) u112 112),Z1342,Z1342⟩,⟨(R u109 Z2319 109),Z6018,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 (R u28 Z3061 28) 60),(R Z6708 u64 64),(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨Z300,(R Z4505 u27 27),Z300,Z300⟩,⟨(R u93 Z1594 93),(R Z5426 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z6184,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3372,Z7002,Z3372,Z3372⟩⟩,⟨⟨(R Z692 u16 16),(R Z5088 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5555,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2734,Z6394,Z2734,Z2734⟩,⟨Z3690,(R (R Z7249 u98 98) u104 104),Z3690,Z3690⟩⟩,⟨⟨(R Z1038 u88 88),(R (R Z5199 u20 20) u79 79),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2166,(R Z5697 u27 27),Z2166,Z2166⟩,⟨Z2856,(R Z6570 u104 104),Z2856,Z2856⟩,⟨Z3885,(R Z7538 u64 64),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4345,(R Z7772 u104 104),(R u1 Z91 1)⟩,⟨(R Z1407 u92 92),(R Z5331 u20 20),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2336 45),(R Z6062 u98 98),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3158,Z6774,Z3158,Z3158⟩⟩,⟨⟨(R u1 Z408 1),Z4596,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1736,(R (R Z5449 u27 27) u112 112),Z1736,Z1736⟩,⟨Z2575,Z6220,Z2575,Z2575⟩,⟨Z3465,(R Z7056 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5110 u78 78) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1960,(R (R Z5589 u26 26) u27 27),Z1960,Z1960⟩,⟨Z2769,Z6432,Z2769,Z2769⟩,⟨Z3735,Z7318,Z3735,Z3735⟩⟩,⟨⟨Z1107,(R Z5220 u79 79),Z1107,Z1107⟩,⟨Z2210,Z5805,Z2210,Z2210⟩,⟨(R u49 Z2895 49),(R Z6600 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨(R Z4152 u78 78),(R Z7588 u98 98),(R Z4152 u78 78),(R Z4152 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4388,(R (R Z7802 u64 64) u104 104),(R u65 Z129 65)⟩,⟨(R u93 Z1487 93),(R (R Z5361 u20 20) u27 27),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6098 u64 64),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R Z3235 u64 64),(R Z6844 u98 98),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4695 u112 112),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1819,Z5495,Z1819,Z1819⟩,⟨(R u113 Z2613 113),Z6268,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3531,(R Z7099 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z929,(R (R Z5134 u27 27) u78 78),Z929,Z929⟩,⟨(R u39 Z2031 39),(R Z5632 u26 26),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2785,(R Z6468 u88 88),Z2785,Z2785⟩,⟨Z3774,(R Z7370 u104 104),Z3774,Z3774⟩⟩,⟨⟨Z1154,(R (R (R Z5242 u26 26) u79 79) u112 112),Z1154,Z1154⟩,⟨Z2240,(R Z5865 u112 112),Z2240,Z2240⟩,⟨Z2989,(R (R Z6628 u64 64) u104 104),Z2989,Z2989⟩,⟨(R Z4196 u79 79),(R (R Z7645 u88 88) u98 98),(R Z4196 u79 79),(R Z4196 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4262 u20 20) u26 26),(R Z7680 u88 88),(R u65 Z27 65)⟩,⟨(R (R Z1225 u8 8) u32 32),(R Z5283 u79 79),(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),Z5994,(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,⟨Z3044,Z6680,Z3044,Z3044⟩⟩,⟨⟨Z256,(R Z4456 u26 26),Z256,Z256⟩,⟨(R u93 Z1531 93),(R Z5406 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z6150,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3328,(R Z6907 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z5072 u78 78) u79 79),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1839,(R Z5526 u27 27),Z1839,Z1839⟩,⟨(R Z2678 u124 124),(R Z6370 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3649,(R Z7176 u88 88),Z3649,Z3649⟩⟩,⟨⟨Z982,(R Z5182 u78 78),Z982,Z982⟩,⟨Z2136,(R Z5674 u27 27),Z2136,Z2136⟩,⟨(R Z2837 u103 103),(R Z6548 u98 98),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3868,(R (R Z7511 u64 64) u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4308 u20 20),(R (R Z7746 u98 98) u104 104),(R u1 Z44 1)⟩,⟨(R Z1354 u92 92),(R Z5313 u20 20),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2323 109),(R Z6026 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 (R u28 Z3068 28) 60),Z6739,(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩,⟨⟨(R u39 Z318 39),Z4553,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1659,(R (R Z5431 u26 26) u27 27),Z1659,Z1659⟩,⟨(R u49 Z2527 49),(R Z6196 u98 98),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3385,(R Z7010 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z696,(R Z5095 u78 78),Z696,Z696⟩,⟨(R u109 Z1906 109),Z5568,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,(R Z6404 u88 88),Z2748,Z2748⟩,⟨Z3704,(R Z7264 u64 64),Z3704,Z3704⟩⟩,⟨⟨Z1042,(R (R Z5204 u20 20) u79 79),Z1042,Z1042⟩,⟨(R Z2183 u98 98),(R Z5703 u27 27),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2865 u64 64),Z6578,(R Z2865 u64 64),(R Z2865 u64 64)⟩,⟨(R (R Z4124 u78 78) u79 79),(R Z7542 u104 104),(R (R Z4124 u78 78) u79 79),(R (R Z4124 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4352 u112 112),Z7776,(R u1 Z101 1)⟩,⟨(R Z1411 u92 92),(R (R (R Z5340 u20 20) u26 26) u27 27),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2360 109),(R Z6070 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3182 u64 64),Z6797,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4604 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u39 Z1782 39),Z5464,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2579 49),(R Z6231 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3491,Z7082,Z3491,Z3491⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R (R (R Z5115 u26 26) u27 27) u78 78),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R Z1974 u104 104),(R (R Z5596 u26 26) u27 27),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2773,Z6440,Z2773,Z2773⟩,⟨Z3741,(R Z7334 u88 88),Z3741,Z3741⟩⟩,⟨⟨Z1117,(R Z5226 u79 79),Z1117,Z1117⟩,⟨Z2215,Z5812,Z2215,Z2215⟩,⟨(R u113 Z2933 113),(R Z6604 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R Z4167 u78 78),Z7599,(R Z4167 u78 78),(R Z4167 u78 78)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4413,(R (R Z7807 u64 64) u104 104),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1491 93),(R Z5376 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z6114,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3259,Z6849,Z3259,Z3259⟩⟩,⟨⟨(R u12 Z513 12),(R Z4707 u112 112),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1823,(R Z5501 u112 112),Z1823,Z1823⟩,⟨(R u113 Z2617 113),Z6276,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3545,(R (R Z7117 u64 64) u88 88),Z3545,Z3545⟩⟩,⟨⟨Z933,(R Z5150 u78 78),Z933,Z933⟩,⟨(R u39 Z2036 39),(R Z5637 u26 26),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2796,(R Z6476 u88 88),Z2796,Z2796⟩,⟨Z3800,(R (R Z7376 u64 64) u104 104),Z3800,Z3800⟩⟩,⟨⟨Z1170,(R (R Z5248 u27 27) u79 79),Z1170,Z1170⟩,⟨(R u60 Z2245 60),Z5939,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z2993 u124 124),Z6640,(R Z2993 u124 124),(R Z2993 u124 124)⟩,⟨(R (R Z4205 u27 27) u79 79),(R Z7653 u88 88),(R (R Z4205 u27 27) u79 79),(R (R Z4205 u27 27) u79 79)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4227 u79 79),(R (R Z7661 u88 88) u104 104),(R u1 Z11 1)⟩,⟨Z1190,(R (R Z5254 u27 27) u79 79),Z1190,Z1190⟩,⟨Z2253,Z5960,Z2253,Z2253⟩,⟨Z2999,(R Z6652 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z183,(R Z4432 u26 26),(R Z7812 u104 104),Z183⟩,⟨(R u93 Z1496 93),(R Z5383 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6124 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u96 Z3294 96),(R Z6855 u64 64),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z554,(R (R (R Z5057 u20 20) u78 78) u79 79),Z554,Z554⟩,⟨Z1828,(R (R Z5509 u26 26) u27 27),Z1828,Z1828⟩,⟨(R Z2651 u20 20),Z6288,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3589,(R Z7137 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R Z959 u20 20),(R Z5161 u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2047,(R (R Z5643 u26 26) u112 112),Z2047,Z2047⟩,⟨Z2809,(R Z6486 u88 88),Z2809,Z2809⟩,⟨Z3823,(R Z7382 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4278 u20 20),(R Z7735 u98 98),(R u65 Z32 65)⟩,⟨(R u93 Z1281 93),(R Z5296 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2312 45),Z6004,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3049 u124 124),Z6690,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4468 u26 26),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1568 29),(R Z5413 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2515 113),Z6164,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3339,(R (R Z6974 u88 88) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R (R Z5078 u20 20) u78 78),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1854,Z5542,Z1854,Z1854⟩,⟨(R u113 Z2708 113),Z6378,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3675,(R Z7187 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z988,(R Z5189 u78 78),Z988,Z988⟩,⟨Z2151,(R (R Z5688 u27 27) u112 112),Z2151,Z2151⟩,⟨Z2843,(R Z6558 u98 98),Z2843,Z2843⟩,⟨Z3877,(R Z7531 u104 104),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4317 u26 26),(R (R Z7753 u64 64) u98 98),(R u65 Z66 65)⟩,⟨(R Z1359 u92 92),(R Z5320 u20 20),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2329,Z6038,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6757,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4571 u112 112),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5438 u26 26) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z6206,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3455,(R Z7030 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z750,(R Z5101 u78 78),Z750,Z750⟩,⟨Z1934,Z5576,Z1934,Z1934⟩,⟨Z2754,(R Z6418 u104 104),Z2754,Z2754⟩,⟨Z3715,(R (R Z7271 u64 64) u104 104),Z3715,Z3715⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5210 u27 27) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2189,(R Z5774 u112 112),Z2189,Z2189⟩,⟨Z2877,Z6588,Z2877,Z2877⟩,⟨(R Z4134 u78 78),Z7548,(R Z4134 u78 78),(R Z4134 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4369 u26 26),(R Z7786 u64 64),(R u65 Z116 65)⟩,⟨(R u29 Z1475 29),(R (R Z5350 u20 20) u26 26),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2383 45),Z6080,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3207,(R (R Z6821 u88 88) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u12 Z470 12),(R Z4656 u112 112),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1811,(R Z5476 u112 112),Z1811,Z1811⟩,⟨(R u49 Z2590 49),(R Z6246 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3501,Z7088,Z3501,Z3501⟩⟩,⟨⟨Z922,(R (R Z5125 u26 26) u78 78),Z922,Z922⟩,⟨(R u39 Z1983 39),(R Z5616 u26 26),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2778,(R (R Z6454 u88 88) u98 98),Z2778,Z2778⟩,⟨Z3761,(R Z7340 u88 88),Z3761,Z3761⟩⟩,⟨⟨(R Z1142 u88 88),(R Z5233 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2224,(R Z5846 u112 112),Z2224,Z2224⟩,⟨(R u60 Z2947 60),(R Z6614 u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩,⟨(R Z4176 u78 78),(R Z7608 u104 104),(R Z4176 u78 78),(R Z4176 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4247 u79 79),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u65 Z20 65)⟩,⟨(R Z1197 u88 88),(R Z5273 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u12 Z2260 12),Z5976,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u60 Z3007 60),Z6660,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4445 u26 26),Z7819,(R u65 Z221 65)⟩,⟨Z1500,(R Z5388 u20 20),Z1500,Z1500⟩,⟨(R u49 Z2494 49),Z6136,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3317,(R Z6859 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R (R Z5061 u27 27) u78 78) u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1832,(R (R Z5516 u26 26) u112 112),Z1832,Z1832⟩,⟨Z2666,(R Z6354 u88 88),Z2666,Z2666⟩,⟨Z3632,(R Z7145 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z969,(R (R Z5173 u78 78) u112 112),Z969,Z969⟩,⟨Z2107,(R Z5649 u26 26),Z2107,Z2107⟩,⟨Z2820,(R Z6534 u98 98),Z2820,Z2820⟩,⟨Z3829,Z7390,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4293 u20 20) u112 112),(R Z7739 u98 98),(R u1 Z37 1)⟩,⟨(R u93 Z1293 93),(R Z5302 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2316 109),Z6012,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3055 60),(R Z6700 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4492 u27 27),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5422,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 Z2519 113),Z6172,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3353,(R Z6994 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5084 u20 20) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5550,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u113 Z2720 113),Z6386,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3684,(R Z7219 u104 104),Z3684,Z3684⟩⟩,⟨⟨Z1031,(R (R (R Z5195 u20 20) u26 26) u79 79),Z1031,Z1031⟩,⟨Z2159,(R (R Z5693 u27 27) u112 112),Z2159,Z2159⟩,⟨Z2850,(R (R Z6566 u64 64) u98 98),Z2850,Z2850⟩,⟨Z3881,Z7535,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z88,Z4334,(R Z7769 u104 104),Z88⟩,⟨Z1403,(R Z5326 u20 20),Z1403,Z1403⟩,⟨(R u45 Z2333 45),Z6052,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6767 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4584,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1733,(R Z5445 u27 27),Z1733,Z1733⟩,⟨(R u113 Z2553 113),Z6214,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3462,(R Z7052 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5106 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1943,Z5582,Z1943,Z1943⟩,⟨Z2763,Z6426,Z2763,Z2763⟩,⟨Z3722,Z7285,Z3722,Z3722⟩⟩,⟨⟨Z1091,(R Z5216 u79 79),Z1091,Z1091⟩,⟨Z2203,Z5798,Z2203,Z2203⟩,⟨(R (R Z2891 u88 88) u104 104),Z6596,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,⟨(R (R Z4140 u26 26) u78 78),(R (R Z7570 u88 88) u104 104),(R (R Z4140 u26 26) u78 78),(R (R Z4140 u26 26) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4382,(R Z7799 u104 104),(R u65 Z126 65)⟩,⟨(R u93 Z1484 93),(R (R Z5356 u20 20) u27 27),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6088,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R Z3232 u64 64),(R (R Z6840 u98 98) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4676 u112 112),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1815,(R Z5489 u112 112),Z1815,Z1815⟩,⟨(R u113 Z2604 113),Z6260,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3521,Z7092,Z3521,Z3521⟩⟩,⟨⟨Z926,(R (R Z5131 u27 27) u78 78),Z926,Z926⟩,⟨(R u39 Z1996 39),(R Z5621 u26 26),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2782,(R (R Z6462 u88 88) u104 104),Z2782,Z2782⟩,⟨Z3767,(R (R Z7354 u98 98) u104 104),Z3767,Z3767⟩⟩,⟨⟨Z1146,(R (R Z5238 u26 26) u79 79),Z1146,Z1146⟩,⟨Z2237,Z5859,Z2237,Z2237⟩,⟨Z2978,(R Z6622 u104 104),Z2978,Z2978⟩,⟨(R Z4188 u78 78),(R Z7629 u64 64),(R Z4188 u78 78),(R Z4188 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4254 u20 20),(R Z7673 u88 88),(R u65 Z24 65)⟩,⟨Z1205,(R Z5279 u79 79),Z1205,Z1205⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z5984 u88 88),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3041,(R Z6672 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z244,(R (R Z4451 u26 26) u112 112),Z7835,Z244⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5401 u20 20),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u113 Z2507 113),Z6144,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3323,Z6863,Z3323,Z3323⟩⟩,⟨⟨(R u12 Z567 12),(R (R (R Z5068 u78 78) u79 79) u112 112),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1836,(R Z5522 u27 27),Z1836,Z1836⟩,⟨(R Z2675 u124 124),Z6366,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3641,Z7152,Z3641,Z3641⟩⟩,⟨⟨Z979,(R (R Z5178 u78 78) u112 112),Z979,Z979⟩,⟨(R u109 Z2121 109),(R Z5668 u27 27),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2834 u103 103),(R Z6542 u98 98),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3860,Z7497,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4298 u20 20),(R (R Z7743 u98 98) u104 104),(R u1 Z41 1)⟩,⟨Z1343,(R Z5308 u79 79),Z1343,Z1343⟩,⟨(R u109 Z2320 109),Z6020,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 (R u28 Z3062 28) 60),(R Z6712 u64 64),(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩⟩,⟨⟨Z314,(R Z4506 u27 27),Z314,Z314⟩,⟨(R u96 (R u80 Z1642 80) 96),Z5427,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u49 Z2524 49),(R Z6186 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,Z7003,Z3373,Z3373⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5089 u26 26) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1871,Z5557,Z1871,Z1871⟩,⟨Z2736,(R Z6398 u64 64),Z2736,Z2736⟩,⟨Z3697,(R Z7254 u98 98),Z3697,Z3697⟩⟩,⟨⟨(R Z1039 u92 92),(R (R Z5201 u20 20) u79 79),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2174,(R (R Z5698 u27 27) u112 112),Z2174,Z2174⟩,⟨Z2859,(R Z6572 u104 104),Z2859,Z2859⟩,⟨(R Z3910 u20 20),(R Z7539 u104 104),(R Z3910 u20 20),(R Z3910 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4349 u112 112),(R Z7773 u104 104),(R u1 Z92 1)⟩,⟨(R Z1408 u92 92),(R (R Z5335 u20 20) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2337 45),(R Z6064 u98 98),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3179 u64 64),Z6775,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u1 Z415 1),Z4600,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1737,(R Z5450 u27 27),Z1737,Z1737⟩,⟨(R u49 Z2576 49),Z6228,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3467,(R Z7060 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5111 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5592 u26 26) u27 27),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2770,Z6434,Z2770,Z2770⟩,⟨Z3737,(R Z7320 u88 88),Z3737,Z3737⟩⟩,⟨⟨Z1108,(R Z5221 u79 79),Z1108,Z1108⟩,⟨Z2211,Z5806,Z2211,Z2211⟩,⟨(R u49 Z2901 49),(R Z6601 u104 104),(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨(R Z4155 u78 78),(R (R Z7589 u98 98) u104 104),(R Z4155 u78 78),(R Z4155 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4403 u112 112),(R Z7803 u104 104),(R u65 Z130 65)⟩,⟨(R u93 Z1488 93),(R (R Z5362 u20 20) u27 27),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6102,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3242,(R Z6845 u98 98),Z3242,Z3242⟩⟩,⟨⟨(R Z510 u78 78),(R Z4696 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1820,Z5497,Z1820,Z1820⟩,⟨(R u113 Z2614 113),Z6270,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3536,Z7103,Z3536,Z3536⟩⟩,⟨⟨Z930,(R (R Z5136 u27 27) u78 78),Z930,Z930⟩,⟨(R u39 Z2032 39),(R (R Z5633 u26 26) u112 112),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2786,(R Z6470 u88 88),Z2786,Z2786⟩,⟨Z3793,(R Z7371 u104 104),Z3793,Z3793⟩⟩,⟨⟨Z1155,(R (R Z5243 u26 26) u79 79),Z1155,Z1155⟩,⟨Z2241,(R Z5868 u112 112),Z2241,Z2241⟩,⟨Z2990,Z6632,Z2990,Z2990⟩,⟨(R Z4200 u79 79),(R (R Z7646 u88 88) u98 98),(R Z4200 u79 79),(R Z4200 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4268 u20 20) u27 27),(R (R Z7681 u64 64) u88 88),(R u65 Z28 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u32 32),(R Z5284 u79 79),(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨(R u45 Z2297 45),Z5996,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3045,Z6682,Z3045,Z3045⟩⟩,⟨⟨Z264,(R Z4462 u26 26),Z264,Z264⟩,⟨(R u93 Z1533 93),(R Z5407 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),Z6154,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3331,(R Z6916 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z5073 u20 20) u78 78),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1840,(R (R Z5527 u27 27) u112 112),Z1840,Z1840⟩,⟨(R Z2679 u124 124),(R Z6371 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3651,(R Z7180 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z983,(R (R Z5183 u78 78) u112 112),Z983,Z983⟩,⟨Z2144,(R (R Z5675 u27 27) u112 112),Z2144,Z2144⟩,⟨(R Z2838 u103 103),(R Z6550 u98 98),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3873,(R Z7522 u98 98),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4310 u20 20),(R (R (R Z7747 u64 64) u98 98) u104 104),(R u1 Z45 1)⟩,⟨(R Z1355 u92 92),(R (R Z5314 u20 20) u26 26),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2324 109),(R Z6028 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 (R u28 Z3072 28) 60),(R Z6740 u104 104),(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩⟩,⟨⟨(R u39 Z320 39),Z4556,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5433 u26 26),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),Z6198,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3427,(R Z7011 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R Z745 u16 16),(R Z5096 u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u109 Z1917 109),Z5571,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2749,(R Z6410 u98 98),Z2749,Z2749⟩,⟨Z3706,(R Z7265 u104 104),Z3706,Z3706⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5206 u20 20) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2184 u98 98),(R Z5707 u27 27),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z2866 u64 64),Z6580,(R Z2866 u64 64),(R Z2866 u64 64)⟩,⟨(R (R Z4126 u20 20) u78 78),(R Z7543 u104 104),(R (R Z4126 u20 20) u78 78),(R (R Z4126 u20 20) u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4356,Z7777,(R u1 Z102 1)⟩,⟨Z1412,(R (R Z5342 u20 20) u26 26),Z1412,Z1412⟩,⟨(R u109 Z2361 109),(R Z6072 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3183,(R Z6798 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z455,Z4608,Z455,Z455⟩,⟨(R u39 Z1783 39),(R Z5468 u112 112),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2586 49),(R Z6232 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3495,(R Z7083 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z5118 u26 26) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1975 u98 98),(R (R Z5597 u26 26) u27 27),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2774,Z6442,Z2774,Z2774⟩,⟨Z3756,(R (R Z7335 u88 88) u104 104),Z3756,Z3756⟩⟩,⟨⟨Z1128,(R Z5228 u79 79),Z1128,Z1128⟩,⟨Z2219,Z5813,Z2219,Z2219⟩,⟨(R u113 Z2934 113),(R Z6606 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨(R Z4168 u78 78),(R Z7604 u64 64),(R Z4168 u78 78),(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4416,(R Z7808 u104 104),(R u72 Z173 72)⟩,⟨(R u93 Z1492 93),(R (R Z5377 u20 20) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2456 u64 64),Z6116,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3260,Z6850,Z3260,Z3260⟩⟩,⟨⟨(R u12 Z517 12),(R Z4708 u112 112),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1824,(R Z5502 u112 112),Z1824,Z1824⟩,⟨Z2626,Z6278,Z2626,Z2626⟩,⟨Z3546,(R Z7128 u98 98),Z3546,Z3546⟩⟩,⟨⟨Z934,(R (R Z5152 u78 78) u112 112),Z934,Z934⟩,⟨(R u39 Z2038 39),(R (R Z5638 u26 26) u112 112),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u39 Z2797 39),(R Z6478 u88 88),(R u39 Z2797 39),(R u39 Z2797 39)⟩,⟨Z3810,Z7377,Z3810,Z3810⟩⟩,⟨⟨Z1172,(R (R Z5249 u27 27) u79 79),Z1172,Z1172⟩,⟨(R u12 Z2246 12),Z5942,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2994 u124 124),Z6644,(R Z2994 u124 124),(R Z2994 u124 124)⟩,⟨(R (R Z4208 u27 27) u79 79),(R Z7654 u88 88),(R (R Z4208 u27 27) u79 79),(R (R Z4208 u27 27) u79 79)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4235 u79 79) u112 112),(R (R Z7662 u88 88) u104 104),(R u1 Z12 1)⟩,⟨Z1193,(R (R Z5256 u27 27) u79 79),Z1193,Z1193⟩,⟨(R u60 Z2254 60),Z5962,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3000 60),Z6654,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4436 u26 26),(R Z7813 u104 104),(R u72 Z186 72)⟩,⟨(R u93 Z1497 93),(R Z5384 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6130 u98 98),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u96 Z3299 96),(R Z6856 u104 104),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z558,(R (R Z5058 u78 78) u79 79),Z558,Z558⟩,⟨Z1829,(R Z5512 u26 26),Z1829,Z1829⟩,⟨Z2660,(R Z6290 u64 64),Z2660,Z2660⟩,⟨Z3591,Z7138,Z3591,Z3591⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z5163 u78 78),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R Z2056 u8 8),(R (R Z5645 u26 26) u112 112),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2815,(R Z6488 u88 88),Z2815,Z2815⟩,⟨Z3825,Z7384,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4280 u20 20),(R Z7736 u98 98),(R u65 Z34 65)⟩,⟨(R u93 Z1286 93),(R Z5297 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2313 109),Z6006,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3050 u124 124),Z6692,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4474 u27 27),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1569 29),(R Z5414 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2516 113),(R Z6166 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3341,(R (R Z6981 u64 64) u88 88),Z3341,Z3341⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5079 u20 20) u78 78),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1864,(R Z5546 u112 112),Z1864,Z1864⟩,⟨(R u113 Z2713 113),Z6380,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3677,Z7206,Z3677,Z3677⟩⟩,⟨⟨Z1018,(R Z5192 u78 78),Z1018,Z1018⟩,⟨Z2154,(R Z5689 u27 27),Z2154,Z2154⟩,⟨Z2844,(R Z6560 u98 98),Z2844,Z2844⟩,⟨Z3878,Z7532,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4318 u26 26),(R Z7761 u98 98),(R u65 Z67 65)⟩,⟨Z1400,(R (R Z5322 u20 20) u112 112),Z1400,Z1400⟩,⟨(R u45 Z2330 45),Z6046,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6759,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4572 u112 112),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5439 u26 26),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z6208,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3456,Z7039,Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5102 u26 26) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1936,(R Z5577 u112 112),Z1936,Z1936⟩,⟨Z2755,(R Z6420 u104 104),Z2755,Z2755⟩,⟨Z3716,Z7275,Z3716,Z3716⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5212 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2197,(R Z5781 u112 112),Z2197,Z2197⟩,⟨(R Z2887 u104 104),Z6590,(R Z2887 u104 104),(R Z2887 u104 104)⟩,⟨(R Z4136 u78 78),Z7553,(R Z4136 u78 78),(R Z4136 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4372 u26 26),Z7789,(R u65 Z117 65)⟩,⟨(R u29 Z1476 29),(R (R Z5351 u20 20) u26 26),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6082,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3208,(R Z6822 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u12 Z472 12),Z4660,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R Z1812 u103 103),Z5477,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2591 49),(R Z6254 u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3503,Z7089,Z3503,Z3503⟩⟩,⟨⟨Z923,(R (R Z5126 u26 26) u78 78),Z923,Z923⟩,⟨(R u39 Z1984 39),(R Z5618 u26 26),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2779,(R (R Z6456 u88 88) u98 98),Z2779,Z2779⟩,⟨Z3762,(R Z7341 u88 88),Z3762,Z3762⟩⟩,⟨⟨(R Z1143 u88 88),(R Z5234 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2225,Z5852,Z2225,Z2225⟩,⟨Z2952,(R Z6616 u104 104),Z2952,Z2952⟩,⟨(R Z4183 u78 78),(R (R Z7611 u64 64) u104 104),(R Z4183 u78 78),(R Z4183 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4248 u79 79),(R Z7669 u88 88),(R u65 Z21 65)⟩,⟨(R Z1198 u88 88),(R Z5275 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z5978,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3011,Z6664,Z3011,Z3011⟩⟩,⟨⟨(R u65 Z226 65),(R Z4448 u26 26),Z7823,(R u65 Z226 65)⟩,⟨(R u29 Z1508 29),(R Z5389 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2495 49),(R Z6138 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3318,(R Z6860 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5064 u78 78) u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1833,(R Z5517 u26 26),Z1833,Z1833⟩,⟨Z2667,(R Z6356 u88 88),Z2667,Z2667⟩,⟨Z3633,(R Z7147 u104 104),Z3633,Z3633⟩⟩,⟨⟨Z970,(R Z5174 u78 78),Z970,Z970⟩,⟨(R u109 Z2110 109),(R Z5652 u26 26),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2822,(R Z6536 u98 98),Z2822,Z2822⟩,⟨Z3830,(R Z7394 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4294 u20 20) u112 112),(R (R Z7740 u64 64) u98 98),(R u1 Z38 1)⟩,⟨Z1304,(R (R Z5303 u79 79) u112 112),Z1304,Z1304⟩,⟨(R u109 Z2317 109),Z6014,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 (R u28 Z3056 28) 60),Z6704,(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨Z292,(R (R Z4495 u27 27) u112 112),Z292,Z292⟩,⟨(R u93 Z1590 93),Z5424,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),Z6178,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3357,(R (R Z7000 u64 64) u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5086 u20 20) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1868 u98 98),Z5553,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2726 113),Z6388,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3688,(R (R Z7230 u88 88) u104 104),Z3688,Z3688⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R (R Z5196 u20 20) u27 27) u79 79),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2162,(R Z5694 u27 27),Z2162,Z2162⟩,⟨Z2852,(R (R Z6567 u64 64) u98 98),Z2852,Z2852⟩,⟨Z3882,Z7536,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4336,(R Z7770 u104 104),(R u1 Z89 1)⟩,⟨Z1404,(R (R Z5328 u20 20) u27 27),Z1404,Z1404⟩,⟨(R u45 Z2334 45),(R Z6054 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6771 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4586,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1734,(R Z5447 u27 27),Z1734,Z1734⟩,⟨(R u113 Z2555 113),Z6216,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3463,Z7054,Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5108 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1945,Z5583,Z1945,Z1945⟩,⟨Z2764,Z6428,Z2764,Z2764⟩,⟨Z3724,Z7311,Z3724,Z3724⟩⟩,⟨⟨Z1095,(R (R Z5217 u79 79) u112 112),Z1095,Z1095⟩,⟨Z2205,Z5801,Z2205,Z2205⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6598 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,⟨(R (R Z4142 u27 27) u78 78),(R Z7571 u88 88),(R (R Z4142 u27 27) u78 78),(R (R Z4142 u27 27) u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4384,(R Z7800 u104 104),(R u65 Z127 65)⟩,⟨(R u93 Z1485 93),(R (R Z5357 u20 20) u27 27),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),Z6092,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3233 u64 64),(R Z6841 u98 98),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4688,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1817 u103 103),Z5492,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),(R Z6262 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3527,Z7093,Z3527,Z3527⟩⟩,⟨⟨Z927,(R (R Z5132 u27 27) u78 78),Z927,Z927⟩,⟨(R u39 Z1998 39),(R Z5623 u26 26),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2783,(R (R Z6464 u88 88) u104 104),Z2783,Z2783⟩,⟨Z3771,(R (R Z7361 u64 64) u98 98),Z3771,Z3771⟩⟩,⟨⟨(R Z1147 u88 88),(R (R Z5240 u26 26) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2238,Z5862,Z2238,Z2238⟩,⟨Z2979,(R Z6624 u104 104),Z2979,Z2979⟩,⟨(R (R Z4190 u20 20) u79 79),(R (R Z7643 u88 88) u98 98),(R (R Z4190 u20 20) u79 79),(R (R Z4190 u20 20) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4256 u20 20),(R Z7674 u88 88),(R u65 Z25 65)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R Z5280 u79 79) u112 112),(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32)⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),(R Z5990 u98 98),(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨Z3042,Z6674,Z3042,Z3042⟩⟩,⟨⟨Z247,(R (R Z4452 u26 26) u112 112),Z7844,Z247⟩,⟨(R u96 (R u93 Z1528 93) 96),(R (R Z5403 u20 20) u112 112),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2508 113),Z6146,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3325,Z6876,Z3325,Z3325⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5069 u78 78) u79 79),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1837,(R Z5523 u27 27),Z1837,Z1837⟩,⟨(R Z2676 u124 124),Z6368,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3642,Z7165,Z3642,Z3642⟩⟩,⟨⟨Z980,(R Z5179 u78 78),Z980,Z980⟩,⟨(R u109 Z2122 109),(R Z5671 u27 27),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2835,(R Z6544 u98 98),Z2835,Z2835⟩,⟨Z3861,(R Z7503 u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4300 u20 20),(R (R Z7744 u98 98) u104 104),(R u1 Z42 1)⟩,⟨Z1350,(R Z5309 u79 79),Z1350,Z1350⟩,⟨(R u109 Z2321 109),Z6022,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3066 60),Z6722,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u39 Z315 39),(R Z4508 u27 27),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u96 (R u80 Z1648 80) 96),Z5429,(R u96 (R u80 Z1648 80) 96),(R u96 (R u80 Z1648 80) 96)⟩,⟨(R u49 Z2525 49),(R Z6188 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3375,(R Z7008 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5090 u27 27) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5558,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2742,(R Z6400 u64 64),Z2742,Z2742⟩,⟨Z3701,(R (R Z7256 u64 64) u98 98),Z3701,Z3701⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R Z5202 u20 20) u79 79),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2175,(R (R Z5700 u27 27) u112 112),Z2175,Z2175⟩,⟨(R Z2861 u64 64),Z6574,(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z3938,(R Z7540 u104 104),Z3938,Z3938⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4350 u112 112),(R Z7774 u104 104),(R u1 Z99 1)⟩,⟨(R Z1409 u92 92),(R Z5338 u20 20),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2338 45),Z6066,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3180 u64 64),Z6777,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4602 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1765,(R Z5452 u27 27),Z1765,Z1765⟩,⟨(R u49 Z2577 49),(R Z6229 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3488,Z7061,Z3488,Z3488⟩⟩,⟨⟨Z883,(R Z5113 u78 78),Z883,Z883⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R (R Z5593 u26 26) u27 27) u112 112),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2771,Z6436,Z2771,Z2771⟩,⟨Z3738,(R Z7324 u104 104),Z3738,Z3738⟩⟩,⟨⟨Z1111,(R (R Z5222 u26 26) u79 79),Z1111,Z1111⟩,⟨Z2212,(R Z5807 u112 112),Z2212,Z2212⟩,⟨(R u49 Z2907 49),(R Z6602 u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨(R Z4156 u78 78),(R Z7597 u104 104),(R Z4156 u78 78),(R Z4156 u78 78)⟩⟩⟩,⟨⟨⟨Z139,(R Z4404 u112 112),(R Z7804 u104 104),Z139⟩,⟨(R u93 Z1489 93),(R Z5373 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),Z6106,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3243,(R (R Z6847 u64 64) u98 98),Z3243,Z3243⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4703 u112 112),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1821,Z5498,Z1821,Z1821⟩,⟨(R u113 Z2615 113),Z6272,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3542,(R Z7106 u64 64),Z3542,Z3542⟩⟩,⟨⟨Z931,(R (R Z5137 u27 27) u78 78),Z931,Z931⟩,⟨(R u39 Z2033 39),(R Z5634 u26 26),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2787,(R Z6472 u88 88),Z2787,Z2787⟩,⟨Z3794,(R Z7372 u104 104),Z3794,Z3794⟩⟩,⟨⟨Z1158,(R (R Z5245 u26 26) u79 79),Z1158,Z1158⟩,⟨Z2242,Z5899,Z2242,Z2242⟩,⟨Z2991,Z6636,Z2991,Z2991⟩,⟨(R (R Z4202 u26 26) u79 79),(R (R (R Z7651 u64 64) u88 88) u98 98),(R (R Z4202 u26 26) u79 79),(R (R Z4202 u26 26) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4273 u20 20),(R (R Z7684 u64 64) u88 88),(R u65 Z29 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u32 32),(R Z5292 u79 79),(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨(R u45 Z2298 45),(R Z5998 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3046 u124 124),Z6684,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z265,(R Z4464 u26 26),Z265,Z265⟩,⟨(R u93 Z1535 93),(R (R Z5408 u20 20) u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),Z6156,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3333,Z6950,Z3333,Z3333⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z5074 u20 20) u78 78),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1844,(R Z5528 u27 27),Z1844,Z1844⟩,⟨(R Z2680 u124 124),(R Z6372 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3654,Z7181,Z3654,Z3654⟩⟩,⟨⟨Z984,(R (R Z5185 u78 78) u112 112),Z984,Z984⟩,⟨Z2145,(R Z5676 u27 27),Z2145,Z2145⟩,⟨(R Z2839 u103 103),(R Z6552 u98 98),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3874,(R (R Z7523 u98 98) u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4312 u20 20),(R Z7748 u98 98),(R u65 Z62 65)⟩,⟨(R Z1356 u92 92),(R (R Z5315 u20 20) u27 27),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2325 109),Z6030,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6744,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z321 u8 8),Z4564,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5434 u26 26),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z6200,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3434,(R (R Z7015 u64 64) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5097 u78 78) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1920 u103 103),(R Z5572 u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2750,(R Z6412 u98 98),Z2750,Z2750⟩,⟨Z3707,(R Z7266 u104 104),Z3707,Z3707⟩⟩,⟨⟨Z1065,(R (R Z5207 u20 20) u79 79),Z1065,Z1065⟩,⟨(R Z2186 u98 98),Z5754,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2867,Z6582,Z2867,Z2867⟩,⟨(R (R Z4128 u20 20) u78 78),(R Z7544 u104 104),(R (R Z4128 u20 20) u78 78),(R (R Z4128 u20 20) u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4362,(R Z7781 u64 64),(R u1 Z103 1)⟩,⟨(R u29 Z1468 29),(R (R Z5343 u20 20) u26 26),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),Z6074,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3195,Z6809,Z3195,Z3195⟩⟩,⟨⟨Z459,Z4616,Z459,Z459⟩,⟨Z1789,Z5471,Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z6238,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3496,(R Z7085 u98 98),Z3496,Z3496⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R Z5121 u26 26) u78 78),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5608 u26 26),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2775,Z6444,Z2775,Z2775⟩,⟨Z3758,(R Z7336 u88 88),Z3758,Z3758⟩⟩,⟨⟨Z1131,(R Z5229 u79 79),Z1131,Z1131⟩,⟨Z2221,Z5816,Z2221,Z2221⟩,⟨(R u113 Z2939 113),(R Z6608 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨(R (R Z4171 u78 78) u112 112),(R Z7605 u104 104),(R (R Z4171 u78 78) u112 112),(R (R Z4171 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4420,(R Z7809 u104 104),(R u72 Z174 72)⟩,⟨(R u93 Z1493 93),(R Z5378 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2457 u16 16),Z6118,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3261,Z6851,Z3261,Z3261⟩⟩,⟨⟨(R u12 Z519 12),Z4716,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1825,Z5504,Z1825,Z1825⟩,⟨Z2628,Z6280,Z2628,Z2628⟩,⟨Z3547,(R (R Z7129 u98 98) u104 104),Z3547,Z3547⟩⟩,⟨⟨Z936,(R Z5155 u78 78),Z936,Z936⟩,⟨Z2041,(R Z5639 u26 26),Z2041,Z2041⟩,⟨(R u39 Z2801 39),(R Z6480 u88 88),(R u39 Z2801 39),(R u39 Z2801 39)⟩,⟨Z3811,Z7378,Z3811,Z3811⟩⟩,⟨⟨Z1174,(R (R Z5251 u27 27) u79 79),Z1174,Z1174⟩,⟨(R u60 Z2248 60),Z5954,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z2995 u124 124),Z6648,(R Z2995 u124 124),(R Z2995 u124 124)⟩,⟨(R Z4214 u79 79),(R Z7658 u88 88),(R Z4214 u79 79),(R Z4214 u79 79)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36812 ok36812)
