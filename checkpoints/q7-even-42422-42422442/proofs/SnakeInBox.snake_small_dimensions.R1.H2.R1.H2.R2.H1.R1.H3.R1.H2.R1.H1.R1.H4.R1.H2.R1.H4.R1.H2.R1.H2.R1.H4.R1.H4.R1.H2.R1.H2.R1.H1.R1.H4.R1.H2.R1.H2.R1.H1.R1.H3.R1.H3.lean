import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s15854 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 891803990382395424) (lf 57349) (lf 57349)) (lf 101716705222793) (lf 12322920488879004368910) (lf 3522875)) (node (lf 92918464454791) (lf 97318390276241) (lf 1892581) (lf 116559172534356)) (node (lf 10134659219) (lf 9076653869361651925158) (lf 8523735087) (lf 139653010292862)) (node (lf 14899724438) (lf 12819292335) (lf 140204310388959) (lf 1008923977160769600))) (node (node (node (lf 872488965) (lf 1108013059601661984) (lf 872488965) (lf 872488965)) (lf 1417261) (lf 48934106587207) (lf 3260743)) (node (lf 1006739467) (lf 12282388627) (lf 7852564549) (lf 109962437615656)) (node (lf 99516071190661) (lf 12416639145) (lf 16443662547) (lf 1008900885000323100)) (node (lf 99517413531813) (lf 565315) (lf 3482023) (lf 747672307484590088))) (node (node (node (lf 13221601413) (lf 9076689887159191650340) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488486540) (lf 1007699) (lf 3178857)) (node (lf 95118293082253) (lf 134702322573461) (lf 7449927719) (lf 109964049014848)) (node (lf 10268893319) (lf 1548459) (lf 17114783987) (lf 963880282695057448)) (node (lf 6715398561535624495238) (lf 1630279) (lf 3277079) (lf 1071933684510359564))) (node (node (node (lf 11208302727) (lf 8781695115361749106744) (lf 11208302727) (lf 11208302727)) (lf 131404458762415) (lf 1810589) (lf 3408255)) (node (lf 11745239183) (lf 31339772698647) (lf 16040960235) (lf 756690508969213980)) (node (lf 101165338640520) (lf 12685058205) (lf 17248886969) (lf 123158993944622)) (node (lf 97318121824421) (lf 127556839325832) (lf 3359023) (lf 1071953478270435348)))) (node (node (node (node (lf 1106053) (lf 127555160834080) (lf 1106053) (lf 1106053)) (lf 8560081976655523119240) (lf 16309215443) (lf 3440961)) (node (lf 92919001325701) (lf 864788446912544936) (lf 1925351) (lf 15033630787)) (node (lf 945853788350218387) (lf 1515577) (lf 140203773452463) (lf 123156577845288)) (node (lf 19327877153) (lf 2089151) (lf 1148553160883421374) (lf 139653010784382))) (node (node (node (lf 1409392645) (lf 140753998102560) (lf 1409392645) (lf 1409392645)) (lf 11068316684945203691532) (lf 65426780905495) (lf 3424599)) (node (lf 1155085) (lf 31339638579237) (lf 15638241477) (lf 864786796906020910)) (node (lf 7822230220957885309074) (lf 12416622761) (lf 2007157) (lf 1008911880116764700)) (node (lf 125906229502117) (lf 1614019) (lf 3227913) (lf 1044909887320227848))) (node (node (node (lf 1105927) (lf 1044931881714122790) (lf 1105927) (lf 1105927)) (lf 25841409253391) (lf 1810635) (lf 3285391)) (node (lf 112710479093893) (lf 103915996881045) (lf 15638257863) (lf 1144019869408149568)) (node (lf 118207768879239) (lf 104466222563498) (lf 17114783959) (lf 1008905284120641580)) (node (lf 8486322024707295297670) (lf 1035945575462789314) (lf 3277089) (lf 891790796242812942))) (node (node (node (lf 13355835527) (lf 9076861041537218084932) (lf 13355835527) (lf 13355835527)) (lf 131403384938639) (lf 1040479) (lf 3539327)) (node (lf 79724190736521) (lf 93694038668630720082395158) (lf 1071986469458493610) (lf 112161461501992)) (node (lf 18143888187405) (lf 1548445) (lf 140753864851676) (lf 1008911881727377460)) (node (lf 101716705222823) (lf 130305886822541) (lf 3391797) (lf 891795194289324054)))) (node (node (node (node (lf 1138823) (lf 1044936275599491104) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 64327403610181) (lf 3178821)) (node (lf 110512261177481) (lf 1466419) (lf 8929278100447367282850) (lf 774708756574732316)) (node (lf 10182836931262867980292) (lf 35737953542185) (lf 139654017663150) (lf 109963377836086)) (node (lf 1368227) (lf 1441187619047702584) (lf 2105569) (lf 101163324604448))) (node (node (node (lf 4630683653) (lf 1044931881579905060) (lf 4630683653) (lf 4630683653)) (lf 130304007577771) (lf 1108003719927611542) (lf 3211609)) (node (lf 1206988890263601156) (lf 31339638464533) (lf 15906676901) (lf 819754099167117364)) (node (lf 1237015) (lf 12953526425) (lf 2007269) (lf 1008900885805629480)) (node (lf 8412526037914533249156) (lf 1613893) (lf 3195149) (lf 8781388844198808289288))) (node (node (node (lf 4764803079) (lf 9002839861568947552294) (lf 4764803079) (lf 4764803079)) (lf 11142328842320922066958) (lf 122060556353738) (lf 3195253)) (node (lf 1171471) (lf 6936804533563976614036) (lf 16040911015) (lf 123159664312387)) (node (lf 14429905047) (lf 4094074925) (lf 140204310192311) (lf 123158725492780)) (node (lf 57727112241189) (lf 1035945575395639430) (lf 3260709) (lf 9076861011850404134926))) (node (node (node (lf 7305658333200028598407) (lf 9076870070726705397868) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8781505959783715651726) (lf 1827031) (lf 15033720976)) (node (lf 792713258540826760) (lf 101717107957927) (lf 15906726093) (lf 123157383086132)) (node (lf 121506572181645) (lf 8523358271) (lf 134156258083004) (lf 1144037462735044660)) (node (lf 128105521160359) (lf 8707854107422429315212) (lf 3178809) (lf 7305649325995941199894)))) (node (node (node (node (lf 1335443) (lf 1044943972181000224) (lf 1335443) (lf 1335443)) (lf 15772000427) (lf 134704470204565) (lf 3293509)) (node (lf 7379454313395251101828) (lf 3691405331) (lf 7047258181) (lf 963859940924637212)) (node (lf 99516071190675) (lf 101717107974297) (lf 909417) (lf 15034056856)) (node (lf 29140078370853) (lf 1153027620231151800) (lf 3285391) (lf 1071957874639224888))) (node (node (node (lf 11074084997) (lf 140749300858916) (lf 11074084997) (lf 11074084997)) (lf 130304007577765) (lf 23086178388) (lf 3490139)) (node (lf 95118293049483) (lf 93091568025198314593337364) (lf 1892455) (lf 864791194952532022)) (node (lf 1252047979033059334) (lf 417835) (lf 16443416757) (lf 7896026211044618059816)) (node (lf 88859811084653856798556166) (lf 125907840344261) (lf 3490067) (lf 1098975075229401096))) (node (node (node (lf 4764917767) (lf 1071957878195994680) (lf 4764917767) (lf 4764917767)) (lf 97318524510351) (lf 14832804045) (lf 3219847)) (node (lf 9731956875) (lf 9002857885867424645268) (lf 1908841) (lf 92369178460200)) (node (lf 101715094446217) (lf 12953559213) (lf 17249001657) (lf 1008905284254859310)) (node (lf 31338833158153) (lf 128106595131529) (lf 3211559) (lf 792723704303091732))) (node (node (lf 1188972292462395396) (lf 97318524526737) (lf 843877) (lf 89620667891740)) (node (lf 1204243) (lf 100617327796375) (lf 15906480301) (lf 15034024080)) (node (lf 120958896808076) (lf 12953575607) (lf 14093884496544902398014) (lf 1144037462869262390)) (node (lf 128104984289445) (lf 909383) (lf 3391803) (lf 1071946878649925664))))) (node (node (node (node (node (lf 155653) (lf 1044926379994693664) (lf 155653) (lf 155653)) (lf 128105521225897) (lf 5839167571) (lf 3350935)) (node (lf 92919001325703) (lf 106114751766673) (lf 1925349) (lf 117658684162134)) (node (lf 12013707411) (lf 9076653869361651925142) (lf 909359) (lf 123155772538908)) (node (lf 14899724430) (lf 1564855) (lf 1153061708850118878) (lf 1144037463540351040))) (node (node (node (lf 1409359877) (lf 1108015258624950304) (lf 1409359877) (lf 1409359877)) (lf 24741897609229) (lf 65426915254343) (lf 3293511)) (node (lf 9597722763) (lf 16308953267) (lf 7852564517) (lf 123156577935400)) (node (lf 117110136316053) (lf 12416639129) (lf 16443662515) (lf 1008901984511967260)) (node (lf 95119098552453) (lf 581699) (lf 3547567) (lf 96766150311944))) (node (node (node (lf 11074183301) (lf 1107975676206186532) (lf 11074183301) (lf 11074183301)) (lf 8707709974640019669132) (lf 104576584825608356753915930) (lf 3211625)) (node (lf 112710479126669) (lf 103916265447589) (lf 7986798631) (lf 123158187737123)) (node (lf 12282175639) (lf 1564851) (lf 16577880279) (lf 123158993895464)) (node (lf 8486322024707362447522) (lf 6912925767) (lf 3391773) (lf 1107962482066194444))) (node (node (node (lf 13355786375) (lf 8781713129760258621496) (lf 13355786375) (lf 13355786375)) (lf 131403519221903) (lf 1826911) (lf 3441023)) (node (lf 11745222795) (lf 65424767508519) (lf 15906726059) (lf 963856091828633628)) (node (lf 101165338624136) (lf 1548469) (lf 135256306679992) (lf 1008923975952810030)) (node (lf 101716168335525) (lf 15772262603) (lf 3408175) (lf 9076626827968315326484)))) (node (node (node (node (lf 1138821) (lf 130853695766560) (lf 1138821) (lf 1138821)) (lf 8560118005452542083208) (lf 14430134419) (lf 3473729)) (node (lf 110512261111941) (lf 797232803100295312) (lf 1892515) (lf 15033983128)) (node (lf 1220629) (lf 35737953558581) (lf 139654017663206) (lf 123156846280748)) (node (lf 303139) (lf 1581121) (lf 2105599) (lf 1144037464882528340))) (node (node (node (lf 2483134469) (lf 792724804888477732) (lf 2483134469) (lf 2483134469)) (lf 11068532865973856059428) (lf 103367511432038389123694614) (lf 3473751)) (node (lf 24740957888523) (lf 31339638579221) (lf 15638241445) (lf 123156980588590)) (node (lf 7822230218758660702340) (lf 12416622745) (lf 13724904574675183108148) (lf 123158993797148)) (node (lf 6641602578041397330052) (lf 1630403) (lf 3260681) (lf 1071931485487104008))) (node (node (node (lf 1006706695) (lf 1071953479478394918) (lf 1006706695) (lf 1006706695)) (lf 61026049810471) (lf 1827027) (lf 3375473)) (node (lf 112711552835717) (lf 134702859460773) (lf 15638257831) (lf 15034024131)) (node (lf 12282159251) (lf 4362575925) (lf 17114783927) (lf 1008906383632285740)) (node (lf 1384489) (lf 963880284776317062) (lf 3178789) (lf 1107963581577822222))) (node (node (node (lf 11208417415) (lf 9076861042636729712710) (lf 11208417415) (lf 11208417415)) (lf 7010555477762724118670) (lf 15101321431) (lf 92369916657704)) (node (lf 97316511015053) (lf 93696104730989123407855654) (lf 1941613) (lf 123156577779752)) (node (lf 85835946946058649289785356) (lf 1564735) (lf 140753864851644) (lf 963880283500363828)) (node (lf 97318121824393) (lf 990904631520952460) (lf 3359031) (lf 1071939182068498454)))) (node (node (node (node (lf 1204359) (lf 1071957873766367264) (lf 1204359) (lf 1204359)) (lf 3154485291) (lf 48933972254741) (lf 3195205)) (node (lf 110512261243017) (lf 3691421747) (lf 1876069) (lf 783715955829489692)) (node (lf 10182981046450943836164) (lf 1405154423445291048) (lf 139654017630382) (lf 123157517369398)) (node (lf 1400995) (lf 1441187619047702560) (lf 2105537) (lf 130850138996768))) (node (node (node (lf 4630814725) (lf 1071953479344177188) (lf 4630814725) (lf 4630814725)) (lf 95119232770189) (lf 1108007568553853078) (lf 3277145)) (node (lf 86321394720907) (lf 64325255864357) (lf 16443547845) (lf 864790095440904244)) (node (lf 1252030384766599174) (lf 12416524441) (lf 2007253) (lf 1008901985317273640)) (node (lf 8412526040113556504708) (lf 1459212463387459588) (lf 3244301) (lf 792724803009429512))) (node (node (node (lf 1543626759) (lf 9076626837863919976486) (lf 1543626759) (lf 1543626759)) (lf 11142328850567594852366) (lf 6241820701) (lf 3252619)) (node (lf 3154239499) (lf 9002857885867424759972) (lf 16577781959) (lf 139653010145315)) (node (lf 7896026202252887867526) (lf 4094074909) (lf 17249001717) (lf 123158993928236)) (node (lf 31338833174537) (lf 128106595147973) (lf 3309861) (lf 6789077440436839301140))) (node (node (node (lf 1122313) (lf 9076897092324469669996) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 2089183) (lf 15033565251)) (node (lf 79724123619464) (lf 101717107957911) (lf 15906726061) (lf 109963377770550)) (node (lf 103364630315148) (lf 4228309039) (lf 2089087) (lf 1008911881861595190)) (node (lf 128104447402121) (lf 1062970472097415308) (lf 3211577) (lf 738672808166719510)))) (node (node (node (node (lf 1597587) (lf 1071965570347876384) (lf 1597587) (lf 1597587)) (lf 11745452171) (lf 1098999269653364932) (lf 3342661)) (node (lf 7379454317793297612932) (lf 12282405043) (lf 7047258149) (lf 123156242333724)) (node (lf 117110136283283) (lf 12416639157) (lf 893033) (lf 123159530635348)) (node (lf 88253503491431971867082756) (lf 1153027620231151792) (lf 3293443) (lf 1108015258624950299))) (node (node (node (lf 13221568645) (lf 9076626836764408348708) (lf 13221568645) (lf 13221568645)) (lf 103915728511117) (lf 1007709) (lf 3318163)) (node (lf 112710479093899) (lf 101716973740197) (lf 7449944167) (lf 123157517459510)) (node (lf 10268893331) (lf 94905178124558540946620442) (lf 16443547861) (lf 1008906383363850280)) (node (lf 88859811120682653817520134) (lf 8412634141899923931268) (lf 3195157) (lf 140749300629512))) (node (node (node (lf 4765048839) (lf 1099005864239333480) (lf 4765048839) (lf 4765048839)) (lf 105015240155303) (lf 1810645) (lf 3416479)) (node (lf 96216999387275) (lf 1499191) (lf 1621353597059760168) (lf 13423018128)) (node (lf 828746454143238280) (lf 12953559197) (lf 17248985321) (lf 1008906383766503470)) (node (lf 57728185999397) (lf 127556839325892) (lf 3309863) (lf 792724803814735892))) (node (node (lf 1188972292462395396) (lf 97318524493969) (lf 827427) (lf 95668451606574)) (node (lf 1543675923) (lf 135801968418967) (lf 1067481769849749676) (lf 117661435560022)) (node (lf 12819030159) (lf 12953575599) (lf 14093884496544365527102) (lf 123158725656640)) (node (lf 101716168319113) (lf 581647) (lf 3440955) (lf 1107975676205760544))))) (node (node (node (node (node (lf 155659) (lf 1107976775717404704) (lf 155659) (lf 155659)) (lf 128104984289417) (lf 14430150867) (lf 3375425)) (node (lf 84122371432581) (lf 106114751733905) (lf 1990885) (lf 15033630755)) (node (lf 12013723795) (lf 9076626847213796245654) (lf 8523735087) (lf 109962438311976)) (node (lf 122058542596238) (lf 17114325175) (lf 1153061708849987774) (lf 139653010751614))) (node (node (node (lf 2483101701) (lf 1108016358136594464) (lf 2483101701) (lf 2483101701)) (lf 33538124849165) (lf 48934106488855) (lf 3457359)) (node (lf 11476787339) (lf 8929043885775664726162) (lf 6778560549) (lf 123156845584428)) (node (lf 6641530511650192507012) (lf 12953526453) (lf 16577880243) (lf 1008905283046899740)) (node (lf 99517145063557) (lf 614467) (lf 3178761) (lf 828737101985218568))) (node (node (node (lf 13221666949) (lf 9076861023945032040484) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488437388) (lf 1827037) (lf 3309929)) (node (lf 112711552868493) (lf 101716973625493) (lf 6912794663) (lf 123158188548160)) (node (lf 14429659287) (lf 1564843) (lf 16577880247) (lf 1144037461929738280)) (node (lf 8486285992611741450374) (lf 5839052807) (lf 3211553) (lf 9076861010750892507148))) (node (node (node (lf 10134610055) (lf 9076861034940148318264) (lf 10134610055) (lf 10134610055)) (lf 96218744414351) (lf 778327) (lf 3473791)) (node (lf 11745222791) (lf 65424633258023) (lf 16040943819) (lf 123155772473372)) (node (lf 237595) (lf 12684992669) (lf 1040507) (lf 1144037462332391470)) (node (lf 92919941079177) (lf 13758980235) (lf 3440943) (lf 1153022669609173012)))) (node (node (node (node (lf 1204357) (lf 135251742343200) (lf 1204357) (lf 1204357)) (lf 8560118009301034123400) (lf 8929188018558074372242) (lf 3522881)) (node (lf 92919001391241) (lf 864788446912544912) (lf 1990891) (lf 139648916717694)) (node (lf 46731190509587) (lf 31339772813353) (lf 1144045712696983726) (lf 123156980498478)) (node (lf 319523) (lf 35738356228129) (lf 17249067201) (lf 1144037465016746070))) (node (node (node (lf 4630618117) (lf 6789149506826970382372) (lf 4630618117) (lf 4630618117)) (lf 11068532865973856059404) (lf 135804116066455) (lf 3490135)) (node (lf 24740957888517) (lf 64325255864371) (lf 16443613413) (lf 123156979802158)) (node (lf 7822230220957683957892) (lf 106115288604825) (lf 2007283) (lf 1008923974744850460)) (node (lf 8412526040113757855906) (lf 1663171) (lf 3293449) (lf 1107960283042938888))) (node (node (node (lf 1543577607) (lf 1098975077242667046) (lf 1543577607) (lf 1543577607)) (lf 61026049777679) (lf 1827019) (lf 3457393)) (node (lf 112711552966797) (lf 134702859460757) (lf 16577847527) (lf 15034056771)) (node (lf 14429642899) (lf 4362575917) (lf 16577781975) (lf 1008911881190506540)) (node (lf 31338833174565) (lf 1035937878814244998) (lf 3195173) (lf 828759097989333006))) (node (node (node (lf 13355901063) (lf 1108015258624950360) (lf 13355901063) (lf 13355901063)) (lf 8781505959783715651750) (lf 1843423) (lf 107213659177000)) (node (lf 97316511015049) (lf 93696104730989123407855638) (lf 7315742765) (lf 123156846215212)) (node (lf 85837127663781805736280084) (lf 4362592311) (lf 140753864720572) (lf 123158993993780)) (node (lf 128104984289447) (lf 1062962225558880396) (lf 3424567) (lf 1107967979624333334)))) (node (node (node (node (lf 1335431) (lf 1107986671322202144) (lf 1335431) (lf 1335431)) (lf 11745468587) (lf 64327403610133) (lf 3227973)) (node (lf 6198790635083801870468) (lf 3557187603) (lf 7315726437) (lf 810737553593761820)) (node (lf 10182981059645553156100) (lf 1405158271937314856) (lf 7449976937) (lf 109964048924736)) (node (lf 1466531) (lf 141300197695665) (lf 3195139) (lf 135247849324571))) (node (node (node (lf 9463472261) (lf 1098975077108449316) (lf 9463472261) (lf 9463472261)) (lf 103915728511141) (lf 189121973370964) (lf 3359067)) (node (lf 95117487743115) (lf 64324987297813) (lf 16443547813) (lf 123157383241780)) (node (lf 1252047976952643590) (lf 499763) (lf 2007221) (lf 1008905283852206120)) (node (lf 1368103) (lf 1459221259480481796) (lf 3260685) (lf 828759097586679816))) (node (node (node (lf 2617368583) (lf 9076861025044543668262) (lf 2617368583) (lf 2617368583)) (lf 11142328850567594819598) (lf 1843421) (lf 3449251)) (node (lf 3154239495) (lf 9002857885867424759956) (lf 16577781927) (lf 139653010448510)) (node (lf 84122774184073) (lf 4094009373) (lf 16577896633) (lf 1008923975818592300)) (node (lf 57728185999399) (lf 110514274869385) (lf 3326245) (lf 1071938082556870676))) (node (node (node (lf 1188972292462395396) (lf 1153056760375722092) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 8781505959233624260750) (lf 15101313244) (lf 15033983120)) (node (lf 96766755192968) (lf 105015777091751) (lf 15906676941) (lf 123157517303862)) (node (lf 120956816359564) (lf 8523341879) (lf 14093884496544902529118) (lf 123158994010166)) (node (lf 101716705222821) (lf 614471) (lf 3277113) (lf 9076536757075279380502)))) (node (node (node (node (lf 7158066364012550996100) (lf 1107994367903711264) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 15772016811) (lf 1098999269653364884) (lf 3162439)) (node (lf 7379454317793767399558) (lf 12148170899) (lf 7315693637) (lf 123155771842588)) (node (lf 86321931657349) (lf 12953526455) (lf 202317522370664) (lf 123159664853078)) (node (lf 88255274378863047984037892) (lf 1153027620231119024) (lf 3350935) (lf 1108015258960576620))) (node (node (node (lf 10000375941) (lf 891802892078989348) (lf 10000375941) (lf 10000375941)) (lf 6936768500368374268044) (lf 1007711) (lf 3514795)) (node (lf 95117487743109) (lf 99517816152213) (lf 7047274567) (lf 123157516673078)) (node (lf 100615582834835) (lf 1564861) (lf 2023543) (lf 1008911880922071080)) (node (lf 100617059377319) (lf 8412670170696942895236) (lf 3277077) (lf 9076861008551869251592))) (node (node (node (lf 9597689991) (lf 140753059053672) (lf 9597689991) (lf 9597689991)) (lf 97318524477583) (lf 1810637) (lf 3359103)) (node (lf 9731956871) (lf 31339772796967) (lf 15638012073) (lf 117657945899094)) (node (lf 84122707067016) (lf 1581245) (lf 17248985273) (lf 1008911881324724270)) (node (lf 57727112224777) (lf 110514207752328) (lf 3375405) (lf 6789149498030877360148))) (node (node (lf 145138219294726) (lf 106114751783057) (lf 942183) (lf 98966986489908)) (node (lf 3422740499) (lf 135801968320663) (lf 1957999) (lf 15034056848)) (node (lf 12751913102) (lf 1581247) (lf 115457101795695841518534718) (lf 123158994092096)) (node (lf 128105521160357) (lf 909327) (lf 3473723) (lf 96768163627040))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 108863462883360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 6789194545579406164104) (lf 14295916691) (lf 3408193)) (node (lf 110510650499205) (lf 7084346957107568115856) (lf 1876131) (lf 15033720984)) (node (lf 14161207443) (lf 9076653869361651826838) (lf 140203773485231) (lf 112161461567528)) (node (lf 19327623196) (lf 1564847) (lf 1153061708313116862) (lf 123159665279062))) (node (node (node (lf 4630585349) (lf 1108019656671526944) (lf 4630585349) (lf 4630585349)) (lf 59926403915789) (lf 65426915254295) (lf 3359063)) (node (lf 909820592747806859) (lf 1482805) (lf 15906709733) (lf 819750800632234030)) (node (lf 7822122132367603810436) (lf 101716973658265) (lf 1108019665060905138) (lf 1008906382558543900)) (node (lf 99517413499013) (lf 680003) (lf 3211529) (lf 891787497707929608))) (node (node (node (lf 13221798021) (lf 828759099599945766) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 1810643) (lf 3342697)) (node (lf 95118293049477) (lf 134702591025317) (lf 16040927463) (lf 123158187761728)) (node (lf 100615582834823) (lf 1466539) (lf 17114783975) (lf 1008901985585709100)) (node (lf 8486322021408760414342) (lf 12027736550504384708614) (lf 3244321) (lf 828740400520101902))) (node (node (node (lf 11208351879) (lf 9076897063737167347768) (lf 11208351879) (lf 11208351879)) (lf 131403384971407) (lf 8523604055) (lf 3506559)) (node (lf 783705509597364358) (lf 65424633159703) (lf 16040943787) (lf 109962438246440)) (node (lf 221203) (lf 1548461) (lf 17248985325) (lf 1008906384169156660)) (node (lf 128104447402149) (lf 112713566560397) (lf 3457327) (lf 9076861015148939018260)))) (node (node (node (node (lf 1335429) (lf 891813885987192864) (lf 1335429) (lf 1335429)) (lf 8560118009301034107016) (lf 1744981) (lf 3547567)) (node (lf 110511187435657) (lf 864788446912512144) (lf 1925283) (lf 756694358065217564)) (node (lf 46732801187861) (lf 35737953558569) (lf 131407344877742) (lf 123157383151668)) (node (lf 1351843) (lf 11806208975238779568160) (lf 17249067201) (lf 11812167712))) (node (node (node (lf 2483200005) (lf 828759099465728036) (lf 2483200005) (lf 2483200005)) (lf 97318390292645) (lf 1108007568553951382) (lf 3178841)) (node (lf 1206980094170578948) (lf 64324987412517) (lf 15906676933) (lf 1144009973803499566)) (node (lf 7822230220957885309060) (lf 12953526441) (lf 16443662517) (lf 1144037461124431900)) (node (lf 8412490009117514285188) (lf 1728707) (lf 3326217) (lf 792723703497785352))) (node (node (node (lf 2617319431) (lf 140749300875302) (lf 2617319431) (lf 2617319431)) (lf 11142328850567594852390) (lf 1728715) (lf 3482023)) (node (lf 7527046280383705464964) (lf 134702322458773) (lf 16040911047) (lf 123159530078275)) (node (lf 12282159239) (lf 4362575901) (lf 16577781943) (lf 963880282963492908)) (node (lf 22542605918217) (lf 8486466154191170060422) (lf 3227941) (lf 8781478919489890746382))) (node (node (node (lf 13356032135) (lf 9076861061328427384936) (lf 13356032135) (lf 13356032135)) (lf 8781442908838841073806) (lf 17114587351) (lf 105564056191040)) (node (lf 97316510998665) (lf 93696104730988573316399126) (lf 7315693613) (lf 123156980432942)) (node (lf 103914386137229) (lf 4362592303) (lf 140753327849660) (lf 1008923976355463220)) (node (lf 101716168335497) (lf 1062970472097464460) (lf 3473719) (lf 792723704437309462)))) (node (node (node (node (lf 1204363) (lf 1107993268392067104) (lf 1204363) (lf 1204363)) (lf 11611234443) (lf 64327135043605) (lf 3260741)) (node (lf 7379382255801213173892) (lf 7717953587) (lf 7852597349) (lf 819744752848519196)) (node (lf 86321931657363) (lf 101717107974313) (lf 909421) (lf 123158188458048)) (node (lf 1351717) (lf 869299194305118384) (lf 3219847) (lf 135248185573408))) (node (node (node (lf 10000343173) (lf 1107982276363206692) (lf 10000343173) (lf 10000343173)) (lf 97318390243469) (lf 23086178390) (lf 3391835)) (node (lf 112709673787531) (lf 93089501971846011145191444) (lf 15369543845) (lf 123157382455348)) (node (lf 10256777044238822162438) (lf 516139) (lf 16443547829) (lf 900819992306958376)) (node (lf 30239724216359) (lf 11953940565910645915652) (lf 3162383) (lf 1044931879700856840))) (node (node (node (lf 2617434119) (lf 1044936280431722552) (lf 2617434119) (lf 2617434119)) (lf 97318524510375) (lf 15101304989) (lf 3187075)) (node (lf 1215997189164187654) (lf 9002839869819446395028) (lf 15503777959) (lf 139653010145347)) (node (lf 101715094462601) (lf 12953559221) (lf 17249001705) (lf 1144037462198173740)) (node (lf 57727112241161) (lf 128106595147913) (lf 3162407) (lf 1107966880112705556))) (node (node (lf 145136138895364) (lf 97318524526761) (lf 140752589668572) (lf 139648916652158)) (node (lf 96766755176584) (lf 101717107859607) (lf 15906676909) (lf 123158188392512)) (node (lf 120958896808084) (lf 8523341871) (lf 14093884496544902529086) (lf 1008923976489680950)) (node (lf 97318121808009) (lf 614415) (lf 3359035) (lf 9076861016248450646038)))) (node (node (node (node (lf 1089541) (lf 135247849783328) (lf 1089541) (lf 1089541)) (lf 8633859947400709554314) (lf 1761367) (lf 3211591)) (node (lf 1138699) (lf 16308936883) (lf 7315693605) (lf 1144003926019784732)) (node (lf 99516339658901) (lf 101717107875993) (lf 16577896691) (lf 139653010358398)) (node (lf 88255274414891845003001860) (lf 1153027620096901296) (lf 3449251) (lf 8781316786604770230280))) (node (node (node (lf 11074117765) (lf 8781541981979301953572) (lf 11074117765) (lf 11074117765)) (lf 8707655931444491223180) (lf 778267) (lf 3309923)) (node (lf 112709673787525) (lf 134702322573477) (lf 7047274535) (lf 1144014371850010678)) (node (lf 118207768879251) (lf 1548467) (lf 69826975031351) (lf 112163609182248)) (node (lf 100617059360903) (lf 8412670172895966150788) (lf 3162391) (lf 9003083039456151584776))) (node (node (node (lf 10134560903) (lf 1108015262517346412) (lf 10134560903) (lf 10134560903)) (lf 131403519221927) (lf 14832738461) (lf 3383707)) (node (lf 96216999387271) (lf 34638441930791) (lf 1049465172316979368) (lf 15033630864)) (node (lf 101165338640532) (lf 12685058221) (lf 16443580601) (lf 123158725509166)) (node (lf 57728185999369) (lf 1044945627757707400) (lf 3391789) (lf 1044931880506163220))) (node (node (lf 145138219294724) (lf 106114751766697) (lf 106994141370981130044981282) (lf 105564056256576)) (node (lf 82814444134824463330082835) (lf 7010591510958326464662) (lf 1040495) (lf 123159664787542)) (node (lf 14899396750) (lf 17114341567) (lf 141304358887615) (lf 1008922877649125440)) (node (lf 128104447385737) (lf 7449665551) (lf 3506491) (lf 828753594659684384))))))
set_option maxRecDepth 524288 in
private def p15854 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x110e31a84428bfb18e422145fb8c6e110a19dc5ff067517e62fd833a8b7317f419d459b8bf20cea07fc5b901fd001e2cd800691b7016c48a449f831e24020cec49f0339231e0ed88da881b063c463421f8326087a0e2c1910389070e0c881c28367063c0d941b1831e06c20d6c18f035906be0c781ae838306440e043bf87520efa1e7c3ab079d0a960ca82a4875f0ebc20641ab831e06aa1ddc3a90775235603588d48463064c118492180ce24822a8c3850aa122a603788a891770ea445d489788ba225a4acc347068a0c0204ec1eb01da02724abc191028607024aac13b0039254e0f580ed01312546100894f81de0252474c0d900390d060ab8201013906ee25f818d11d206ea122c061032207ac12e81c4847f08fc1a0824491470f5445844398866228c21c4891840203b404a488580622212319c4cf1161175e25e85d70c66241230ec381112104ae153812a85fb075417e45d7831a0e8c2eb861d03760f1c16d841f02a525361c3818292970bc41a4494982d202ba4a3c16902210c561c58314914300c446c88a1110923a647484da928b025400580e6838f06440e381c505e2095a442c3a109322212323c04f09b6191c4a0493f874624fa290c52108a2041c2064943882e0ede1d083b68c6306340dd42fd831a12fc318423189c608c20e4c06b03220bf40e44941804601ea49fc425078d24f601e801c9277125c482493991422412323c6470b5d24de475807a92670564499493588b210721e6c4c90756018c1e648d7898e137a32bc20509bd01fe17188d700fd16de32b85b6926700dc04d4005800a04ca2fbc65f0bee0cea498c4e70a1d249e21283a3124d24be1be817c924f074c2628927125b0b8448a492b875613241eb83cc8c5b0644316492982aa026a089c02d01f6104c0b48112877b0ea41de492784b20f1a492c4830a1d04de018841301f60edc09b86110b7f195c2df492388f611e4318c2e1037501fe0c6807e8c27184c20986590c6210e2490c25d1199176e12380e684b3176c311423184b208c4052821e923f1504248491d87a6137a2bfc191038d130e05180eb01cd01fe261857e80fb138427d400180fa000403f491b89c2143a48cc21d069123ae4758612922f009c2194915831a13140dd48d589962352477c18d05c223bc03e491384be2332488c38908e60602487c64509b5176e31d85da921b125426d490b82f60d22219c3a1094210441db44318862112c219464f80de193a202c405085d221620983b685b30ea4442413587460f1c09a82d90c4116b648280510c8a01ec183c63b0b590c161828343060d23f601a80e911f9236e0c588da921306340e981b90b8323b403d43c987560f2216cc6490b810b5e16c833f05ad18b6037862c920f0514238842e920b12f426d49038426094a480c4b7036523fe1c082fe9107094c2b288828c8f180c323419d831600ac113819c91fb028c06748958aba15c2307c89508a1072626a81c888eb11b422a84748c0319a419d860f0c0123ee17686558cc617b632a85ec91f30cbc1cb46518cb2194247bc193042e00722bfc2e303750986130857f0a1923d61d1805b078d23ce14d834891e30644268849091df06ec476c5130b49173603c85cd11d719642d348e98a261902473c61d0cae1692472c36f07210ed61d083b491c7195c30e48e18316067246fc1690dc123761d0849907691486290845091b70ac424d802f033d236624c84da91af0c4c2eb86570be1221e08081268b0f11cc1c485868b2f0e0c443455188de15442c2459588b614cc2b8451f86fe161a1cfc45d0add04be2b6856f0a3e12b424841298252003409741fb831e00e425a82c703f606c21cec39f067a0e7204ec05f0139134e2d3842d800e165c2ca43d180da0eac21684d307a123560c882f703e2071a469c49b0339234613488a909ae233e1d5815107a123360c884cb03da0712465c45907dd232614d8300918f12cc0238235059606ca462c8b90be518ce32b86408b331664319843491870d3443d45f58c9217d2460c3a9031e011c00e48bf857e0b2c1a448b587a622d245ec8bd09b516ee32c85ba917b22e432148bb896e011c1dd48b98cb2173245bc41f086922d626488b08bab010c167812a8b3b16742ea425784b6095c1a448b38c9218ca1e5c3ab079522c61d583cc8c9f0eac45846258c9e1892458c4d7079922be0c881c8915b0eac1e848ab8756135c1e848a98322135c0e448a78c2a16ce32985b28b7b19242de48a58cb2184a316c4d7038d189e32f86268b43168431245df8cb6177a314c63d0c59167e2cf862886b7117c1ad81788c33186431d85d29147184c32c8630819b117c066489f88c2227a450c6130cb2190a44fc36902f122762cf85ed05d919362d0864c865b0cb41cb489b832606541a44899842a090243dc56509fe21ea44bc36709f215c2445c36d1115170e32d85c2912b041c0c048938c0e17a632d85e8875b0eb41d7845091230a6c447c21506be0d22446c361023e05da445c29305d922260918162910f050c0c0488589660ef22e5c5cb0a27195c2eb45118a221224289460d8cd20e442d1c5a30c19220e43f857a8c9f193c332488184a621fe33285e78c9e179a2f0c65f0bc121f6080801c8cbb197c32e487b86e211a42bd88798726197432f8604819b033443bc36502f1) (q (ReplayFast.packedGroup 6 0x7ac10081f7050a21bc42a8865108a015425f849b00561c1c38a81bb0c860c2c45c819e810f022c3e883d507ae21bc043817485fb022c04b809507aa0f5c0f5886f010e2152048c09105fa21ba2dec06307ae026217ec08b0fa20fec17bc86b0227018c495409181161f440898091022b0fec43540918122022c3e8811502eb215446983fd10e10456031811502730f540434115836a04c401b893301361bcc4324091826207ac100808d01222154182886505c21c42089c08b0fa204c401b895302b221941fd886b0226107c08a81eb01261bcc42a411580c6022c04c83d5010e22ac42a411380c6022c3e88053086e18bc28985bf05fa04e442a82db03d6135c2bf408b80ba03b404581cb022621a401d88a70132025443783d512ba21b443581150fce055431e87f6822b0174076808b0396044c43488a710de184c3e2803b01320f54435886d022a1fdc21884251046042c0b486ff02ea1b8a08ac05d01da022c0e5811310d2229c437803b012a055c43281d510aa097432c41138116072c076805d0b961b8443282f710aa1bec04a815902ae208c3f3886d0fee1ce430f81150c2e16f408987c50c2621bc1eb886b098a24fa08ac6e110ca017404581cb01da1bec04a81590fce21b42098031110a0edc43784a5022a211239cc6e110ca017404581cb01da1bec04a886d02b21f9c45289388df70bdc42a85cb011603b402e800b007221140e8886f07ae21ac1fc80e704c621c217bc6e110ca022c0e580ed00ba2484122825d10de135c0e0849910d60b6c17b87f7128a01641d081590fce21b421281368dc3022c0e5805d0dc2211401c811510de075442a824504ba12040e081af03620a6c11a822f07630e0c1a4411580ba022c0e580ed007202542e583b107ae12ac436886b035e06c411b82a70f8a0fb408a87e702aa1fdc21884250df5045601684131272045430b45cb8116072c076805d0132007c01c8037006a21143f387c5094a172c43286e183b60734437892110a9172e1a0886d0fee208c20989648117172c43489630115172e04581f7108a0814437849b12ba080443281eb10aa03b402e85cb01260f54435870700b606ec32082e10bb61fdc00b85d68b9700ec04581f7108a081443786130f8a00ac24d820110ca07ac42a80ed00ba025c37087e705b2055443987f70566015c0cf85cb05f91b86045820110ca081443781f7108a25742e8c8c71172253a045c0ed00ba21b439c87e70dc221bc4908855114e21a401884130116002c01c8035108a1f14252890112ce2194158819f0ba204562de89690229259e252841300620d043fb882312cb044c2de8617076d240602e83d7076e259443548a780760f6404c46e18c261f1443687390fce03b441181690dc205d4375473981da017401b8099012a055404587f710d20f541ec886b10de12f431ec901127d022e076805d12ce022c4378921040a215404c83d710d621b431e80a30bb6184449c87e702aa1fdc2188425114e0c2418282e10e7118f61d8863c8117022c4aec4b9097e091442a408b8c261f144ae808a92d305a4411496781da017404a8963840a258c43749658bb618424b1c6130f8a07ac42a84bf12bb210c452894f8c861c1a379c3050de5249e08f836108be05da453c15910c91c1e0fb86e9908a126c26d461380ba217c28c8871094f098c261408b87620fb442f80ed0dd1021e43688690c26129c0458087006a18f61f686e8894f21a443686130fa2217c02a8499097e129c43289271142136c17087e70c861fdc0aa88a51172040442187c5129e07dc422812b80660edc0cf840f0255129e100863d02ae023c25386ea8c7b080431e83ed0e0d184e0e581d103aa217c42288650072184c3f38159058a18f431d81ab0f8a1f44110802d0142210c45380b0889312fc0eb81b887e7013c0eb894087db0fb422483f2927300c44ae45db898a016c28985db037123a624c8939108522be13484d1115d1fce08088e88cb709a432d44298fe61094214413381f604ca49fc059127d25862968490908310641df47f190821fc24afc4c71235257620983b292b7091c1454957872a0a3a4a9c4a70dbd2406212890085e70bcc0a9495180ae0bf24a7c035129d184e3098884925b0e242398182924f12640dd4923914a190c46c491582360422484c49709b5210e01688dc8feb12841db44298852210a3f9c7f308461fd2480c62111df22cc21b41f383e6018404c488b911620ba469c1eb00c2197a420c425084e2102379c2e103aa1cdc04686f291230c8c18244a788da05fa16cc41905b1115e03183ce8837129c26f42cd859a106a0bac45702e9222e41881d51055197e12f865b89a207121e7c4c9079d14861d685208cb301944ab41c783d2071a09ac0590269195e02789088ca7074c477464980b6249a31fc06712a518f601a89508c7701744484639898e195a31bc057124518d602d892c8c47062c469416d82ca05b20cdc18b0335067e0c5819e82d705940b543b387420eca301c30b11150f1e1d183c6837306340dc45778aca15da2bec5650af915e62b285788aeb15942ba457b8aca15ea2fec63d0bf903fe31e80fe8b5f180c2d740078c76001a2ffc63b0c4517ee32d85fa8b37196c2cd44438cbe110a2f5c65f0bd5172632485c88b8f194c2e345b18cb216c223fc63f08fd) (ReplayFast.packedGroup 6 0x236443484b7008e0c1c32284db092e21d44398535036523661c2885500521ef4147886503a61f9c01187d1009601d42dfc3070c8a2362099c5a50b7e04ca4a2c4bf11b121d601487bd0fce008c1c28855051e21940e987d1009601d42d385b1044208dc3e280a10161066e158819a8dd301d418386450c2712fc26d428f80521ef43f38023070a21543e8804b0de621bc0eb885f07e6169c2d288b90a2611241238875072a0a3c42f8875072a0e1442a80290f7a1f4402587e70de621bc25f81d707e616942898449048e0c1c32285a71172217c01180f30c260a240fa86e8851f0a3c14681f50442188c42249438926126c24b884510e6011c45e48ab896e22aa1c2c38510bd24f602181fc82571294095492588e2060a489c3490a47148c15249018b4e22e4479c3ed0cd504561e9811485ef12dc02382f68e73124c25b84b50e7221a2466c043096a0b3c0d843bf896e011c1df4385870a2332370c4e7043d0e16002825f09a22494002825f09a2072c0e28009038600a43de838510de077c0ee8865108a0bd417886e0870b072c01487bd000a1bcc43281d9108a06bc0d88235045e0a6c1a483850a21233600287d1119a21bc489806f022923363e888f300521ef402588cd0f8a2404422890f804a01e2480c0290f7a078411b803f035e12dc434802700f523ce002825f09a2240442281e1038a070c00485110a1e0e1424184e7035e06c411a88f29203001412f84d1093623b443588a900de154600288ad0a22162c2a848ed860e191448248df804201e2466c021118b012c03c48bd83ea0b1c0d848ab808e0ef2438c5a511c624fc4364087860e243a002c871000a021a450c419127621ca002c00510bd1cfe023834085b3011416c4715916a21a2336c73710d10d060f38340877712a41dd465380521ef400f8025004621143f381fd83fa12ac320c2c50361130603788b487db0acc329425d8ab621d2045c02900ea1ef2002c3ed03da215401487bd000a1f14010808b10e2130412e80290f7a01e42d285130cd90fb612e80050c820fb4254887107f21c52329c4a3033d0fb61f6873e8c83190442280290f7a00143e280210116097443880790b4e229439b865310d11cde25283b48cdb140c0dc46418c8221a401487bd000a1f14010808b04ba01e42d388a5076a1284335c8750ab621ca320c4ab10e2190426f865387a62282320c87109922282274c3e309d10c1614d8302850f169403d4091918a0c4a045c0290f7a013c025885512421f42002c871000a07b442a84c100521ef402781f9108a0094101886504ba23343e8808b00f6169428986170fee0194261408b80521ef41238656800b21c400288ab10e2022c43884c104ba024211dc30505c21cda048c0eb0db219b433580a300521ef402788650ca61fdc0328163027624f2002c005072a21d2002c871000a08ec143885509962484048428780521ef40028237108a0094110825d009e01e401487bd004a169c45c88e10083128c45e4005800a010446f8641050e215246fc0290f7a007c01281af10890106002825d10e200a43de848109562114012890110d6237c020885491bf01bc0e3400590e200a43de80050df621140128287115722ac42a428784ba21c401487bd0083013c26088cd0fa203ac143824700812336260804f049a010603c88ed0371001612e80290f7a002400f8041007e00f443488450fce1294480886b0992001442a804f11be01ea002c0290f7a2484466857f11aa1f4412382db0fee012c03d80050b4924061fc887091bf169c45285b510d922f62af88729157248404548a187f221aa39cc94310e5097612e88708e2b21ac26484de8e2301ac1a047078df6071c24081b1035e0aec117825706920bd40e0425d87f221ac12e808a8df708d416181aa87770f4c1dd425d80521ef412e886f10be248442a81d310ca1bce2b0887484bb01a40e580290f7a075c42a885f04ba1b8e26b81c48dc306c40d782c30cb308bc1a446419242132c4388091838e1f4403780908c7b018404d461d80620ac40cf461780ae0b8431845d185360e041814109827e04222e4c05f02ae026a2dbc1ff007201841a040d7895606ba002c0530b6e16fc00280d68b3b00cc25285b50562186c2ce819e805300a442f45b588260eda1a0c4cb09560bde2bf81c5036218740d74175896e06c209cc6010aed022e1fe87d0810f1464437402981161f440ba80870fce04e407788230f8a05a401485b50b92061a014c0870fce04e407787c50052022c3e880a11292208a09cc08b0fa204e443782f707ae045217bc2f700be174404c83410072219442281cd0dcd0bde09c886f0fee0bdc04387e710da03ec2628425026904e62e8886d010e1f9c04584bf0c2e07540e88865108a07ec01c8873082a04e4435862f0fee166649f84250b321882317c05f02ae025209cc0630272026230bc4bf0ba221b404587d1010e1f9c30b88450072228443484b7035e08dc11a87c50fce208c0b988de8c2f12fc02a802f0936185c311822109b61904289895b0371185e25f88bc8ba3021c3f381cb040a08040fb886f10ca211425f85d08c27088411b884503a2188a2e5c4bf05fb231c24d88bc82670b84099409187fe21aa043c86d01161f4401b80910fee055408a805f01161f4417e80ef0f8a021c04d81cb040a))) (q (ReplayFast.packedGroup 6 0x133c00085ab116622b4436841f086d03e609a884510de00a43de83c101f2007c013802310d21f9c25b81fd02d20f841de41fd80521ef414781fd0c8905a614788a081f304d4422800301f2082442a40f9826a211404585a501f2144c001828f0c6a05a443240f9826a211404585a50fee083c2d385bb0b52171c183864501f22194001816983ea217a07cc28f0a26215446d82db022a0194014886f097a04d44228003000a0c24484820d10e6129c25a87c501f205ec41181690fce010c16781b3045e08d4489416982d2061a07cc11500ca000c1478017001a03e408085db0fce0a040d98823054e251a107c135108a000c104c1e110bd041e24d80250b4e169445c85130c46067c22483510426041a09ac86f026a21ac01487bd051e000424d828f11d904d60cb8003022a001401484cf00d222b409a87c5094e083c10488af04ba0bd4238818084bb0544457408b851e022a09ac0290f7a0a3c09a82258ba607f61838000826b217c09a8855022a001403488af04c6133c2a8413590de00a43de8025051e188c11182250936067c002811501a213f43cd879d009e1704083c4bf009e112412e863080070a3c08a80d1000a13f401487bd0f361e741c28855009e000c4228025020e01a403c85a70b4a22e4289813510be130c3e281fd10de12fc24d8623089218c40cf8225044609761498373022107f60028115020e00a43de838510aa013c1478003108a009403c85a7114a006c1e9866c826b001408a826310bd04462cd85e304a5041e4358107000a04541c28855098a00a43de8003108a0094027828f0f361e7443680790b4e169418388b90a26238c32288e1033e236c0dc893f06a20a4c1b982130bf217b417683ed09b621cc12e886e820f000c422849b10de128c335401b80d218ca001c1070fce233443980290f7a001408a838510aa013c00d886b000618cc088886f092e12fc021828f10da136c32188a5122e21a425b81b1058a158a088c28f00521ef41e9886910da009c49b8432820f000c00d886b000a133c08a88ad083e00a43de838510aa013c147886d128223bc2d5401b8006001408a838510aa00a43de813510de12ac0fe87e70046044400d81070fee0b2415d82c7058621cc15f81af059608cc43483a911ee242a165c0290f7a008c027828f126d0afe01487bd0046013c1478047057e21a2164c11100521ef40fe87e7004604d443784ab000a04541c28855009e0a3c0d8804710d2157c43982bf926e08ca083c0290f7a07f43f38023000a04541c2865b10a9006e08880290f7a07f43f38023026a21bc2558005098e04541c28855098a063c027828f001a06c415d82c70586006c2da87f68037006c08385270922139c485411180521ef40fe87e7004604d443784ab000a04541c28855009e0a3c1df807b0b4e16ec15f800d01f204140d881af02f60a9c1af8110857f001408a838510aa131401487bd009e07f43f38023051e01ec2d288e3078e107c28988db05b60efc001816302a508ce20b87f483fb04d443784ab000a131c00180290f7a04541c28855009e0a3c02181fd03620efc15e82c9020208cc2d286f300f508ce0028115070a215426280290f7a013c14785130372091c0bd8931069104d601487bd051e08cc15f87e70086233416288730362125c09a42bf8466001408a838510aa00a43de804f051e008c03d85a7057e0b1c43984970b590afe01487bd0046229439c81b1008e00fc43488430f8908ce0028115070a2154262800300521ef4027828f077e1c543f3802300f6169c18388a50b76191439c890910e621c424c8869008e06c40d782a7057e0b2c119817b0fa108ce01487bd00460454460817b01f204464118349022208cc0b487c490e30a3c01487bd077e1c543f380230b591f4600580a5117e06c238ac003051e045401487bd119a040443984970b5a1bce013802110d21f1405188c0826b12dc43480270b59000e0028115070a2154034886b098a01943fb86f3000604d4212886c8de700a43de865b898a013c14785b590e201ea1dfc005022a0e1442a87f700521ef4432864910d90a3e08a800503960e141478854870b019c32d428f80521ef40e981d710ca1bcc437411580521ef41c28855022a0a3c0e783bf00862112147c86d070a2154147886900521ef43e8804b004e01e41838645128a21bc2d388a5086619aa147c115008a0efc147886c877f04541c2885500521ef40e781d303ae211443281fd10dd0a3e147802900021ef2147c38510aa00a43de87d10096169418385130c8a16d443784bf077e18c442f8943051e21922dac5ab1166045402287d1000a131c25483fb10d60f4c1de840f116e0f221dfc3070c8a0e143098854851f0e1442a84bf00521ef40eb8115008a0b843fb84db0202124c24d8497108a21cc167841903660efc066812c822b0e1442a80290f7a1f4402587e700460a3c43281d300ea169c09988a50fee045423c84c5097e21ac437806d10da1c5401185b4822b1f4401487bd00960e1442a87e700460a3c43281d300ea169c452811510d224e44364115870a215401487bd051e21940e987e700461f44025807510be21d443785a7117204544798844822b12a400284c703f2045426f487580521ef43e887e7051e21941c2885503a6012c011807510be169c45c88c7108a) (q (ReplayFast.packedGroup 6 0x15fc035826a8aff09c413584d10afd1b8622e83b386c614d41d940a5814a1b823d0c45d073e13c43d047b789d61eca1c9c34d07250ec614d83b08f670b4c1a48197042208aa3d4c2d3096221f22fcc4690bf10b961bb85e105c91e9609088be85d70dcc32e85eb05d617da30cc3770c31134e269807a89ab076c42441c5838a0c0a171c2e30f4a1ffc0eb88108797135441883cb0f6d135626a81d703ba20aa0dfc8e10e2d051e0a381be8f4321bc2c38473099a233a297c7bb109e073c41c44d58f5e07443d9440986fa0e6205cc44d0172029a14fc4090a8614bc14f4451830201940c1413985ba04e20e2c4d500ce0712171c2e303aa074c3d442e39006077c3d0413986e60b8c1248138875f0ebc22848ef80c215fa476c1510e392386389830f0e111cc618787308e430d3c1a6872091b3119c39b457788a605b2175c2eb0aed234629c812305ad233e1d6812e917f069416b48bd82420b42164c4690591182e305838e8a6f065443a43ef888a0fba0d4c35f035214dc16942e585ca093a45bc14112a90bae19c824b05d5183e072860e834f069c09082d6909706dc42548af80d60712450c4730b2d072610581c902c1220610c83488c1f038c00e45278302183c0a9429f853e149a43ec2d305aa010c0d74875853a007201fc03f01ad21c61b7836d0eb521ae00b81528e0f029410f458990de1fdc2c3454f88e60e242c445098a1212422a5c54b10dd09d61c382748a8b15142a784908267015c09941e383c61c1a12cc4c504b11e6e027879a8e23079c388473786ee0b222f1c37d10e1037e1ae85e28103037c040419b805e066a179c02b0e6d059e08282f281ff059c07f420f86ea083a420c36310d51bee0198736883707b420d41fd80b607f22dcc35d0b7108ce0188232858307d437d41038582040a259c4b3108118d62308634809307fc024449f808e127a439c37d0cd510fe0de88fe841f119c10742e58cba15ec2bb843f05ca17da438c283073504561c0811490df11cc1c4858490db111422584378a7210da17fc14307060bfa435c5350ad5117e1ae837d0bc50de6136827101460de20bcc45f02f121a627c839e90cb151c48f485f80c207ac04c41f7807207dc2d44523804a126c2d641038206148a224c04f089104ae45288b9025521060228840879b0f641e6461d80be04040aa815284b324fc12c861683770b840dd45cd8b9a187200fc4a5003d1876252861c90ab011c2d44845807a03ca421c4d104be246a411c15501291fde266850e8b5308e42d444b5896a22f2096c419025900a6264802880f3073c03c46e380de1b8a3fac42501151f9e2c9839a8837132c20d47d1811e137a1d9c58b0ad90436452842d021a0eca296c52d0ad906ce02181b28f8b169c03a412d859e04b23dec4e111e11e760ec807a8f37074c03d4225844a067239cc4cb03891c562be82e5049d139626b806f05ed114627284508de7227c01e862883670b3c0d94151870611c40a881808cdb0e0c0a1817c8c5711c40a2817e8b431684315466b88e205140c0465b86ee141444146558706053c0be40818102194e13d80f48c6b0da42b644c388c2130a314c4610c51131e1a684c6836712d40d945b588c22232139c54908de1612137c273068a09ba1b0c3610b69110e20184428c67030c44f462986d205da30cc50504a517e628288810af9178e19885d38b260e622e0c35d0add16ee10981b7049d16e61bf858d073116d608f81728b5312c40d745798caa15f22a8c53505a50836197820c89cf12c40d6435b81860d6a12ec35d0b260972263c2130459130e1b4856e80fb12b403e44af8722181432e83c6837f06fc47f43c788d20f1a251c0bd0945129e1888390894702d400e43ef889a0fba22bc4af077910de091841c882f13440e143cb839e21221e3c4ff0af50e5e19883968183030444f437980ce0072120c0c504810c761bc831d072d0efe14981b70b720e762f3824e84d3159429f829304d10bb61bc831d07310b2e1ae825c859314142bd41f183e215f2162c5350ad90afe2fe8666851f14cc2b642698c0215f212ec27d06f60e6a107c53f0af10836142839c83e318a433341b9896a06b20b4c53d060504560de826a81f301b41e5408b809e131403d88e7078d01262558039035d01061eb8456805312a448e401f844a1872002c03307da18642194003800a045400180f902d2006c435801f098a21540f6885e803f007c01487f6803f0104106801f000a04540b4801b10d6012407c8003051e034427e879b0f3a019404585a70b4a22e428988e1033e0d4442f89210406129c42a88650f8a236c0dc82a904460b7c088408b803e022a020c20f10ca083402080f88053001408a8169003621ac00180f9041e21940f88855098a007c024828f005216d43de420f841a007c02480f9051e00a43de890100f5083607c8003108a07e442f401f800a04540b4801b10d603e400180290f7a007c012802700460084329884510d21f9c3e28865031e079c1d480a310aa21b432487f70413019443e41fd898a06e20b4c0f909ba000a045c08b0093001407c84c7022a00a43de8049009a013c02887f710aa05a443540f9822a001401487bd01f20124026804f00a21fdc42a88d110d505a613488cf115104d608182a481f303e443580290f7a0a3c002811500d2) (ReplayFast.packedGroup 6 0x81e1ae889a834702240d18206885f06f4464440b870e03840be43f588d6164423b412f825e16120a6c40b029a10ba138c56507ea0fe42fd86610ae908f610a827104f209ac44c87bd0479128e23084c30c6a11bc25643b78ada11142c2889b058d00b601683b68923028c01e820888df0d9c296831f0ade13cc08d412f899a15bc270812e83e30dc423381f1085511661ae87e68753134412f879d038508261d48208830b0ea40c2444f875214da0bcc3a902f1053e1d4814e87cf0ea445b439f87520e7a1f2c3a912150f261d4850686f30ea430742e387520de2163c3a910c90a7e1d48544853b0ea4251417587521e82097c3a9025d046e1d48490803b0ea400e4087897e013c0ec802500f6126c0434107809e041c03c40f988de15242c140f7889e22ec4558175053a03dc4448123058e24d207bc11b053e0a7445d83e70e0a1b6c07c80f701e62484400411b853a22ec1f2844d008e22ac0ba84b708b218dc091811b11820b8c1e4870485c722ec1f384e500d20b8c07986d888b322ac45d844f02ea14e449a429d9176113c4558459008e05d414e844d00be01740bf43c98f4e20640ef81d7100e203c40081e300ce01ac0bf40f9836a22ec2278047115605d425b80f90f4a194c14f87a703a6203c403893d096a24d214fc3a911760f8c0ba84b7031e1324248829f07911e9622c829d00c6017440c87c9100e18e43fe429d886e026a07cc3a9036a0f94227818f09b2075432987f30136007414e810902ae03e4407465385c6194c25a87a48fe7018c3f9880e90eb018c451434180860d02435c1e109c9115601c8454825704040aa8037025521a62ad82d288fb0bcc47588de80f3013c03c40bf90d2181a05bc3a9016e02fa059c3a908fa007405981248f7b0ea425887bc90af0d2c253484581c219b2411c65d059109c610a827904e1206e23883ac864307641904283850608fa408c58d0b0d147e2c6851e8d97164c420416782ce0d2226ac88b0d96073426a460186ee1802404c35d11f11ff61fe881a8d97211c0e88856875b03844a642ed8b260bb21d4c3ad07511a2e070892c8ceb0e24139450f818603043fe43a98d1619d4365808f07510eae496850f0b0d0ea61d583a907ba1b2a3ffc37d06f51ff627d84c286530e24335415b811a056a0d0c32903420b5a287c0e10a1d11560ff81b0875b11541d647e986fa24922ebc3870cd505de222817688db163c2eb439b87f220921abc35707350eb623683ac8f3b0bd44a5442780c224ca212c04d004a1e72211c4230fd2109c40e4423884a108c3f6458187f61f2a285c5810a151fce0fd87a58c6e24d239ac05f104510ce49184328ca30b6c20f861c8c8301444a046378086190218ac315051904b6023812c8c2f126448245f3895607e411c81ac8be30e54144447d806e211212cc1cd04b10c4e02f8037125108de17083130be208dc2898636846f17cc2f886510a2611f201fc1f9007d01e60128078807f08dc01f452b898a23d223ec52b08fa185a21cc411087117062c985c08a4b14d439a41858b160614292886e8a770c2c1c844e989e213a227ac4f50a7615c2300c5650426180439b456b80ce1ce2291c1dd0a450c7e1b3856a84cf0c7c13347a381de20422f1c3270f490b261bb82c88baf0d642f1410783ae041a1d0c05b0bad04361d0810c86f31ffc1bc47a180ca1fca09bc3a1026d1cf619588d082130464084473b8216056a39ac3630ae1101e2308570853b101c14e46538f4620240eb87fc8213102c084420b831e064410541bb831e06ea05fc0bf00390a7614e891482130a7408441bb8322081a02bc057037505e644d88750691030e06181788ba7004443545cd87121e8222dc08d0ca5061622d88ce82e705cc0c2407d8c6a01f426144ad895a13ea1dfc37506a215941df4321804e173217dc321037a256408a4173820a0d2208ec5d30e761cd4185873c818f031c08e8172820b0bec082456b89ee14c42b547a191361e82292c4f111e5041608285250549242e3148117121619b2257c34d095d247e068866c84cf04f4133460d8c1a083a43fc87f04a1139e109826888130cc4204440586ea10120dcc1b909ce15aa18ec35d06390efe2808213077d24761a582b8887f0a8421f490b8de6183a480c75906161d6a47fc60511fb197442f486984260d442cd443f864210fa157c5df0b360abc115432f865e0e622bcc36710d114b61b3852c81cf0d9c1a44017802e004c07342ef86ea15e417748fb870e122c247850b0ffd1eee245848f0a15101623387ba872f11c4202428f88b60a3a11fc37d072d032e0d180cb047d0cb61be832c91ef0db41b8877891e7238443248f1898a195a470c45d09ea14c42b4439f88ba0e7c2b684f109ea2582467c5330ad1152e2c5854a917f21ec3b248bd86161de2133c2a1087d029613380a484d30dcc280846704d108a619c82a904510cde1ba853f11f6083a0e2c66d0286071417f4255895606c2128c255066e094243ec35308a6043c0b64175808e05d22e9c5d30ece0c443b945d3861a0c3c3b442c586c60b121bdc363064a174a06fc37b01bd217e1b883c68a130d3411545078a0e1422424c3630f5215c2418c2d500860b4a0d2c1a51179204601a885e900711140c188fd02c51ffe0c9819104d91eee29f857c829f053c0a5801c8aff)))) (q (q (ReplayFast.packedGroup 6 0x144c2498497092a209c001840d10aa08e40f0880503fa091c281882509c2144427d85670b9900ee0388821097a1f5c40f802f0f5a008c40685230ff6011c25a8827092e10542d6859903ae1fb4402806b03c500be40f819d0ff600bc40e8071104212f424d880d0fae014c04c8815007617fc32284db03a203be40288d301371464412403b80e2208425e803b101a24fc3f6862f01da160204cc1db05f9014e0e5820105fa2052017c19d0ff6203403888210fae00bc0e581eb040220142e58814805f06743fd87d700e22084406803b07aa00bc40a81db05fa12e443a402f80c6026407787c301da1f2c050809b093600bc0c585c90fda03ec02981f903a207fe327880483f31a84191842d0c5a190c3098804833b20340fb800300e205ee28d8820820f193c40e4071901a041c3e584a900e21eb41e683d90c7205ea099c7cb079a207425483d90c7201d2038c10700e204ca0bdc82502bb0ffc40e41338f960fec1434071820e1f2c03887ed00da05e203ac3ff104901c63eb8023020e1f2c02580730262057403881cb040607b440a8805026601d2038c07301ee1fec0bd880500e2073c1e9870482f71f2c037817987f6207207bc00900e6207c01f80f70862108c07986dc81ef00fc2d483c107a60eec45580f71195041e3eb810700ba01a403387ad103a2014011881f067e07fc473852a820f207c08387fb116a207439f8805008e1f5c0ce87ad004620340fc803f01ae09543e18221046a08bc0ff85a70b4a16c4471852b084602c404f817b02f107fe0278076833b07fc1e6881d07b212a41fc88d71049041e083880503372484406410780f220741e9847d079d01e640680970f5a073c08380eb00f20fe43e185a7104a22e4131895f033a000a083c0571042203404b87ad020e080c40a81cf004a013c03d85a70b4a22e428983ed104e066c3eb82d907a6089440e419b80ae208440681070406205404b87ad004a013c0e7807b0b5617d42d388b90562066c0cf822108f2195c123831488fb203404b87ad004a073c027807b0b4a238c20f852b050f22d440e4107901a015c41080970f5a073c012804f050e203402b8821012e1eb40e7810707a6207428982258bb607f4051824707f21f0c412822512be000a083c0571042203404b87ad039e1b9a04bc05d01da0814453405781a21e543cb80570f5a1464083405783a212fc24d880d00ba03b401d8057103a0fe44128263012e207c23e863b102a096417e87ed0fae04041d0447d903e2074406809308fa20544ab8828812f00ec4068099012e080440a881f08fb074425f825905fa11f202bc03b101a03b402e81d1097e126c1ea8099012e080440a82fd00ae11f63eb81550fd904ae2ce881e80b7131402d812b0bb2187c31886510a55101e46983db8a2a2092122c4d907b6091440281d10ff607dc1fec51b0005091646984d7104a09141fe87ca864311f419087c309221f5a19fc06500d2108a0a9c369080d0036006800902a50a8e01c863c847b0e0419f82a105460a7411e44ab899a142a235c36308d5109e01b8734829b11c40a641ef83de109a22ac45d09e90abe2558454849b0d441574139849a04e2253c4510a4d0b962b282e4821b00c4086433586a2139a114c3350451123e1bb85f8803f076400f41a5864e0692097c58d025e147a139c37f0b1e09ca120c36709f20902130c193032a0984073446b832a063c2a84261801e141c23a846b04c21a8a007c00f06a711d4343848b0396121c1a984df0a0e06440c7808f0a5d0d4e0c88353109e074442e400f867a141c2478487001e129c23080c1018613ec44a44a7801e15842c5846b040e141c0c8818f0796023c360850706120dac247848b03220c8c093850d08ea09ac34984a710961a5a135c34f072209ac302400f867a081c2838191032a063c26a855b0b160b4c21483830492072c19e828f001d10a623080c1085114b623a86a28757123c24583aa8a1f141c24784870a1d141e23a867089cb0c2c149891c899314d444b424984921acc18786b0895b0dc41b786ae894f1a4c280869e885f11d436a4317862e10ba23bc191032a0c8c17f41bb88ea11ac19981bb0ce111ae23a86868853123c24383690ae2030c27d426b8d56208c36a41278322064c1c3826a80331594109850105c9003e247848b11f6143400c800f024a064c0ca818f06920e0c09386b10d4e1afc28088330fc20ac442c42eb85d61eba1cbc835109a073c3dc426b81c209aa1a9c18f10710c362ab830085d7074c41542e9905e1ed40e78846840f0df410342d186e223fc253428f8916121c0c8818f09aa20bc42384df039e023c3da4261866606ee04681ba849710a43f8883c84930c3418886b8824f0924093867c8493226c235867f06da19e41a9816505260b4400c800f024e049414783890d1a15941c3867b05d604c40bd88e50c0a17ac2fb82e9091e122c124824b0f9a09843e742eb8cf615941a98165052611dc1cb853d05d618144724397831e0e5c3f1883b021e0ad4340853310cd0e5e29f82e70d061f4c08783970d0111de0c8818f0fba20b408782b50d0221442a98853072e14fc341428f8cf20b4400c800f024e04941478681021e1f92168c12705a211ae1be889a85a319f4185867e824f003c00c8195031e0b4c1688539024d02461588091118d) (q (ReplayFast.packedGroup 6 0x14ac30f8621114a22cc01887d7119a04042138827053a1284208802d0f8500c620984348053004c40b80290fae00c40228439104d00a60028805003e1eb40108113103a131402482af06be004c40b88cd104e10442cc87ed0c3a25641d84023803e1eb4089881d00ba1602010c01f00461eb200fc053000a20140098817004e007c014861a803f007c3fd8013102e009c40f8917104e00d424e800300420b3c49c87d6806b004c1da8816805316bc3cd40218be6203200fc013102e007c2d388a50df5007e00288050026205c013879a800b021c40680050fae004c40b80210f5a00a440a801f0ff600c4490803f0f961f0c02580a100ee169c45285b1076a02bc23d810c805300843d688d50fda01340098817000a1f5c01880770b4e2294119804e8043004c40b80050fae00c42db87fb00421f0c0cd87cb014220344698825005202c4113800308360f5c0ae40298b66185417940218026205c2db87fb094a018439c84cb11de0e0416d80050fae00d40108921070a099407482e30b7a025440e813d103e1fb402c802880431f2c030802112562072014c423026d008640683ff11a62092002c4cb0322004c002841f00421eb403088ef006e010440f87390702108c0808155084e0be400e81750306086c2258445089a0d24053816f01660b3444340218026205c01380210fda013402887fb119a209c250802900ed014601087ed00a2014e012881480a3004c40b84a5004e1094014c5a7114a0ed2010c005083e132c0358021115a2072010c06b06821fec46a8815099622bc0148013102e01cc0c883c100a20c843e583dd0041013e2af8826800b0014012c5611051008606880730dce03d420d825f0006145c412400580421eb440a8025103a01bc371881f068200a43fd8013102e001441380458ab620a2012c4cb004a15ac39c8655038500960cd80250f9500a60ec87fb101a010c06b825504b60af4447402587fe209412f880c8043064403080370e7200841898101084e0f5c00e80db00e900860308739099623bc1c085d1060600841eb80791039008601b819100c2132c47782a1003a1ce42db87fb03e6036c11e8107078210c43a0876b03321d3a009c0211042004c3d6880d012e04ca011c2051019008600987ad101a03bc01085ff0c8a00943fd849b03a2184a010c02900261eb440f8021103a12f4011893f07f61fb43e5842701da2032014c0250ff6004c3d68021103a0fec3e58057100a07ac406402580a6004c3d68023004a209c20c84b303660b3c46680cd012604a2012c021103a12f440f80250fda24fc2ff86451276146c0e5800310aa2032012c0130f5a008440e805f004a20140f282f709a20e6a012c0130f5a008c0808155004a209c24b805f004220741d081cb03aa01c440a402588321752010c0130f5a0f341ea80531041004e031882100261fb4010881d00da22d2010c02300c6208401287fb127a205402280130fda1c4440281d3009e063440f818f02161e543cb83a307f61f2c24882090f86027c010800109a623c404585a70b4a10842d8851311b60b7c16e80ff015e02c41aa82130675004e01180631042207c01287fb127a2054039813102c2004c40e8649100a0d040f3806701ee2032009c02300c6208401287fb127a01cc0988161102a12a402283d3116a13041dd82d9077a004c4028827081e074c11b82a7093e033409240258046018c4108065103a1304402880d009e073c1e982d9104e009403d85a7117200a41f6820310290196031882100ca073c048406580c62084032809180f22012043c1ed101901e60cd858080cb00940318821103e1fd43f683fb0f96019403c406380c60264402406380a6048c1dc80870046024403187fa8123048c04885a50a26112412385a71172021c0eb8073004a188c02b880d0442146c4148003072a0fa4079828c82470244183864503ae008c2598827092e184a048c04f03ae024448787fa8123021c048802280c7018c31b408783ae205404387fb000212fc01185a5060e144c322895112121fb44138101096606cc066812c8133026404d40fb8396197c4064099901a210c1fe405380a60c2426c802305b2158a029c023102a014c3fd809180e2018e0fa880c80a720540318053100a07a44064053902a018c029802305b2209c24b880d04021eb4012809080c7026440280630f5a03ec029870481f7148c191862d1039026603187ad004a014c01182d9104e125c048c04f0dd1018e011893300ba018c03ac1790f95014e01181cb00a6205403887fb03ba07443d681ef100901c625b863680a7072c011804503be076c0ea87ad0ff6201415184b71156048c0d84047875201d2017c06302f1008e406807110421f5c01787ad004620740298815012202643fd8047096a21ac4138805092e075c323409980e220844068023103a014c40a8091005e1eb43eb849b03ba02643238804813301c4410880d00462074029881500de07a432f809a812312fc25d8805104a01bc0f4865e80a7008c40e8071104200bc3d6880d0fae077c02987fb010e0bf4048880509760b6c412825f1151014e0388821005e1eb40ef8023103a20343eb886b100a12fc1f983070c8a24244868827000600ee2b3882880471f5c01787ad00e22084011880d097a00ec40a81df0c820bf42d285ad0ff6) (ReplayFast.packedGroup 6 0xd401e86c700921b5c1b8856502ca0e9c1d285fd0cce15ec02385050d59011e23a80490dae00d40b283870cd619cc3688845008e1af2031c475009211a436b404988ea01843688911026211cc1c4818301a2162c23283a707460e9443785870a7a13f4024842a80c3162c33a405b89ee15c201ac4750d3a227c23a80350d8e00f623a845f0d1100d623a868908ea1a740308171111a1adc03185970d7a0a4c02d8117007a00e436b84750b2e1af401a8131028a0cdc3684035806a05fa031c4750d3a01840b8888d0d6e0d2c08b803d08e211cc36886d706e200d433686bd06161832030c4750c521a7202cc08904ce020c007403588d211d41d183a501a2007402c86ac8053162c07c84c3099e0da42c580f90052138401a405f8292227c02ec0bb0192003a02dc47506161a242cb86bc80b3141416486250801015e29e858b10dd014606e805080a719b4025805181b2003a027c387003a05f2025c0dd0ca900ee239803a8073244444f8629007224b2024c5a10801011e2b283a7074a119c15f820e808b14fc0f8404184ee045201fc34d072100ee1bf835d08ba00ea002c0e104dd000e0028002807700140974039800a124201bc00508dd00d600284a28067001405b4031800a0612017c005029d00b600283e6805300141cf4027800a0f92010c005079100760028378803700141634015800a0a7a009c00505390046002811a801f0074002c4750d0e004c00783630009003e28380110042003c0e5828e800b004c19e8005071600440c88021031e003c26a8029032a0052009c5070052001400881910042063c00784d503960654147855b06220c3c16984770d610016103801b002600440c88021031e003c26a80290396122c24386b30ab61f4401080110322063c002839705660baa00dc01b00220644010818f001e1354014819510d1006e1b1833d0022081c00981910042063c00784d50052072c2438193032a155c18082490d72001404788d704da211c0db86a8802b0c341244013840e19ba007c32b040e00a42b0800f0d6600a42ae8013004200440c8818f0796009c0ab8015056a1564191882b0fde20dc17386b8802b00840088191031e20d442681d110b5004e0148021002206440c781590025003e0148021002206440c7800f002715841e5400f82b218a4008826102ae0e2c18480290042072c2458015031e11d42c585590026003c283866b011e049c458826b0d32006c1254029804200441a94027804200440c8818f0fb21f6c0e887de804b15242a7402386ee220a010c52d002206ea009c01100260dc425681270ced004e008866f0d920ddc09386a88023081c009801080371a3c34a81990d21004e283858b0755004623a8687002211d43624011802211d421783710d36217c1a786690b460e4423b83090d7611ac18586b48023141c06087bb00360a2400880130ab610a2008c08d0021006e0c8819301c209d2009c3690a1d0046199820a8013042c20e40058322063c174400381ca038c00e814f087d00060048001002600141ef801a800320340028821000212e425f84bb100a209412f806f115205444564001800600243d680010026205c00180050b7e2082005c17703010026406800510420ff40fb87fb001220944698805000a208425f8013102e00cc001803b104e10cc40f4009800a146441040038012000c00580210f59002e00888050396001441081df03ba203440a800b0ff5008600d80051042004c122880c8023001441081d703a21eb401487fa8013203400d8013000a2084004880503ae09143d64009800a208400487fb03ba101c3d640098396001441080090cbe0f6a004c1cb000a2084008800900ce018403787cb0f5a20740ef881505820084117804680430b040d581af0576120424182570386087c3ce401b80421eb400d81cb000a208440681df102a075c40281dd0ff6002c00185151052209407d825f082e00242f882f105ea0b0432c400b896208e42d481ad0016002416182bb038e095c244821f0f3a070200dc02500462074009881700421eb4013800510421914183801a8047004c40b80210f5a009c00288210c2e008c321401b918a1f2c00d809a804b004c40b80051042126448284db103a001441084bf03fd0086406802d004a207401088050f461f0c0028821002623a440b402d903e00844028005104200b43fd81db102a07bc3eb880d11a62094012881d097a004c40b88850c22238c49f83ff0fda1f2c0ab809c805b009440e8021100a203401c863f0b0100960ff802180421fec0128003005307dc4064025800a05ea010c005104207440128643004100960098817006600144108023914a2372010c013128a205a00fc48d09f5001600f87ad0042203401287d7006e00140ac863b0f96008c01789328047203400f87ad004a1f5c01b800502b218ec3e583d702f1001601287d700461fec00f87ad000a20140098817102a073440f802907ae207412c805b0fd900a601187fb000a201440a81cd004a1f5c010801f0f5a0c4c11d87ec804b001440280230ff6004c40b8025102a07340954023903e007c3d68113103a00e400288050026205c011893d03f61f5c41382330c22238c29583fb08461f2c0ab863b1019008e011801f0f5a0084089881d0092063c00288050026205c014841f0862))) (q (ReplayFast.packedGroup 6 0x181c32e85e10bbe01cc10988fd0e5e1de40b2850301121d140258363064e1e642fb85250a6a0a44022404b8e5e05943bc8771052617dc199879880331c0c386871f0e26059410980190bba1814031830906161c3c1b185250a6a13ac284819705a60a442348600800f0134004808b0e42001c33683830096050c06c80690632003c0ad806680d319b406880690c0a018c1c6866d01a201a430283230286027c3ac885701321cca04fc59708c619b406882130cb60c8c0a1877110ae1d1404cc08d02c101a632e85e100e60dbc00e4063872223941b8876480c31efc3d881b30f3d001e026838b008e117404587210e061c3438f81650706012c0a8836f0426159423485010a221c74300873700460a4433086650cd2034406985df0bce168c0c1817d049e0e44226814b036a0c24019830107a2001c1b185250a6a1eda003c5df02ca1a143878297052a08a405b82a9015a13ac27684ef07e2001c24f883e809b152c030891108e60e2c023845d009a04ec2c5803111c221bc2c38541075e006a026c38908e6117425383e30b16238400d886e8013022c39080db009a0e1c004866b013d00261c5804701c2018c47b838708ba027c1d6817d0896050409d8033016600241c9860510f61cbc3c687790e8a0594187832b10da1e443e3878b08a60fdc052400991ee0e2c06b811d017e181c43d85c30e5e1de40b2887d05261e2c06385330011018e336809e809b036c1c5804708ba022c390804d11ee018c04c83930c0a178405d806911ee0e4c30385df0b86149429a84eb10f60cac3b282130a12065c39e82d70f16042c2bb409991ee035c30285e1013202ee31580bb015f034400e40998e42035c302806902ca02643c6876300321dda04cc0d70c0a1974064809912020c2c46c877881330e2c057887b0eca02643bc40af8f1e02bc3c840d791ee0e4a064c77111b21d62034c72f0192119c39640638e1a1c7c38980190c0a01a2026c7210716035c2cb81430cda118c05d851101a203241b7821300c6059436985030f26202c3f58111051203ac07680fd03961f043d580ab015a013405840d78e3e035c23388ec81b70e2c023802100c20e2c023845d07660e2c023845d01b6162c470803108e621bc2c389110a82006c09d83ae81b7022c39080db0716011c386870f06de152c389830b071e181c2e1887d00621c6a06dc7030e461c941b788a1125a140c39380d112060c2c2f3860a80f714d414d801500f50116275804505a5035e38680630e3d032639780630e45031e2f485c302da05ac15b82b90876089c111824c817f0d3443d877081770d3445f408b86d20e2c061804680e7217c3b24051821219ac3158343034a0142023c77d0027028c05d801301821d84395834f008e1e24039877510be19a42d188e506120c2c187876d0e8614d404682810342069c04580bd82320142039c0130ec21404060872b069e0dbc1b38597070619b4039846301a2084439b80710762039c33481b50eda0a842d1885700a623943a183090502068a023c04701771d4c1a680bb0f1202f42eb884501c21e1c3ba80b5061e116c3a140bd86e21d4c1a6876104261404039877505ca18141c8830b0eda16d4395816510be11a433280230bce01d412740738b2e19b4231807281771a2c496891111421d84068813110e21dd4109850304a617942f6858b10de161c29e85470c06246c420876c816b0dc4306408b81e202f405a802d805a0582009c21504f2102c422838701c204ec0a0808b002602ca05cc557039102de1a585df0b360aa428440478b160d9c02340b3811a09ec07840b180da1f12057c3330511003e08c8121001d029e45e8770814b119422140a388ea1c6204cc36f06160a4c05f8098814309e444c409f91861c7a04ec27b0229026e1428808800f0f0c1e2800681330d341b7838e808f013c1c4858710de244402387f7020a2202043c0870d95025e239838908a22444496835d102216e4052816680ef0e241af858b0a6a210418f84f300ed024614d838301ce085c1af8881012102561ae82ec81230c6c29a81a9106200540178304811703842bf840a80f701ec424408986e616ea043c3430f51017e09f805e80830854020407b87020c5a03cc46904e101de2c583b680eb159409c407381a2008a034c36f0725016e29a82d51062221a01bc3670a62016a008c4610a9a00dc2a185530022054a014c549005210c201ac0350c560514218814d120e01a4223800f014621da038c50510fe0b2200fc349020604d40a98485003d00862c5858710de2384010404f8b160c7c2c3886f00431504010401d8a06240a008c4f709e60042005c387042a0d9401a800b009e007401680b90305002e09d8117001501be1ac827f065900d61b280c6800f001c01a847e800f00d4003406d806a10b200bc88102e6005c152406b826224ba033c29b0389019623a86fe80c70dc443c8736809318a408b889f0de6013c05d802c808f133448d8840808b065c284403f81a218aa01ec359050500d623a868908ea00d4356803d0d8e012436b83a7074619cc40d840b108a1b4409886bd09fe011201ac4750d9a00d402384530d9e00f43638533112e1a94031834f00921b5c1b8856502ca1cdc28086010426199433482910046179c2d1824f007e06d409c830905fe1af2023c47500c6) (q (ReplayFast.packedGroup 6 0xfd444f86fd00be017425783090622058404186ea80270094014858b00be01f2008c00b00ca0044005803500c9002e00b832b023e004c005892706c20e1c401888c802f004c0058016802711d42da86f1002611d4377401388ea00e4380837708be1bdc46c80130cca1bf437a85e7019a19b405786ec803f050c44840078712162c2a58367009e21bc2a08473000d006e1a5836d0a75004e1a58012802f01241c386290de6227c0138369019e086c00f4013861602d2007c29b02860c640a3866d01c6003c0af400d8126137403040098b1e1022003c5890432005a002c2510672034403582ee8003001c004800d002600041b380c509f202842b98511112e15e42ad85930aba1324002811d09fe218c28d8860800b004c00088970af214c42ae8367018a13e405084c90036090c1a383450009006e46681b1010a058a009c001112e13e42bc855d011a0a040658241042e00b2006c00106ce002406284f90142001c2b985110af2164c2ca84c90e2e1c34387871b06e2141416486690b46030c42b870302521c2408782810fc1002600080a3007a011a003c009000e000438f803d0f050026000858b0af211b4023400780020d9c00380c10026132406284f9112e15e405085950a52162c438878b0ef21cbc0538771021e0d3c27288930721001e000854b00261c7c06284f907de165a002c32303890006000845f000e0004002832506ba0dec29a8086800f000412e870b00020df422c80010096001c38c835b050a1c3c381871f02ca1c2438683bf0e25001e04a8000800b00042c9820c800300140228047000203842058141027600cc006877a8003001c002874d008e18cc394835502ca117436180010eba084c00d877306e606242e286e10f061494234850109d600242ee822b045a00ac055860100460a6406a806c8037001c1b18045008e117402183b109c61492003c045008e00143b4803f000a1da43a68045008e18cc394835502ca1d74109801b0f0615941bb8501000e1dcc14982690061001e1bb85650cda050c1c180d1000d000600280010e9a117c3858001805e1ffc0178363000a01142da80470e5211740b2803b0f06149423484f100861dcc00083ad1036102c2258781026213fc21b853f080a1dfc33184530806167c03c842a8003001401d8783005e0d8c022804708ba149427880430ee60dd427585b50e520d540b2875d04261404288800910161774144822b011a065c02883270ee61e0c3c0853f058a02e40004043876219b442287068077001401786e10ef900be01d845f007600140238769005e00fe070868b10360eb420588450f061e042318131028204ec3b9853f00660a4c1ba84ff0afa02cc331811d113900be00280470c661ca40b283510eba084c00d87830aca13fc1bb851110160a240468333005e1dcc14983350063044401f8780805f19b40a1873b005d006e22e83290062162c239804312221484470886f07c6006a01dc04506ba0df438c803b08ba164c176809b08b217041cc82cb0ada06e42888555000201343f4814d0462244a026c04d0ede1d9c29f8770809b1c7c27f87f903321c22025c273012d01160028716808711742c5886f11c215a4278801a805f0ddc2b2838301a2036424781110a7a0a44181802f0faa204c02182a90ff100661ce8664801311a428285650cba178438a85f6800f0c8c088848f052205a2002c08b0e4200143a9800700121d2c34587570e160e1c070866b08161d540a0813b006602cc39880b48013001c00288450e15001e002875308ba022c390874706de001c3a580090eae140400c87490a4a13ac1e386650cd219342d1870b0ea21474031808f09b20c2429a806080331d5c18588ff00c5002600380050e961d1c3a9845d01161c84488813100120ecc3a4400980ae0dbc18586030bda18241c84007800a1d1c1b7808b0e42152c3ab83c70cd2168c03183090e1619b40a180d100e206d417f82a100a602140b0400581161c841c5804708ba013400380e1070e206c1d6840b089611340028009028204ec01980b3001a0064292843701e60fac0428456803323dc1c5811d095e1e12006c08f01e500261c5871f0e261c742e9800d041e02d43308309037e0c2c2ef870f06c6149429a84eb0f660204227400588160e1c070838b008e117404587210cda1c7c1b883c70cd2168c1c88309000a0d8c14d891900b6115403d400581c219b41d6870f06221c2413d81bd013a0bec002821d0955001e026838b008e0024045845d000e1c8400c8511008a0c2402580550eca01cc3ad84ff0cca0c3c32687330a4a14d404684eb0a3a13643af806187c205841e8856280ab0d8c153838b008e117400c80450612084c02a850111fa177432585250a6a13ac26385090a3a00ac0cb81db09360b4c0cf82910b9e11a42e3860102ca061a02ac213054e0c2447b845d0e5e1de40b2830f0a061d142928535011a13ac2f180550bba131c28480a9032e0b5c05e80f280ab17843138253049e034406a807f05c20b7431585f70f1a10f422083fb0855012e47b838b1202047404680a711fa17742348501071604740e582130e421cdc01186650bce093c0c6805500961c943b3816500e9012e109850100461c84185872702ca034c300829505520ab411482ab015a02c403040458a2223dc22e80630c0a) (ReplayFast.packedGroup 4 0x475000200140018461111a1b7a002c00f0dee000c00586de8007003400186f50dbe001c1ac887300de002411f80650dd61c0400a853f041e06dc23485010cca00642f38004800f000c37a800d0dee001c38080110de2217c33485a30035004626486fc800f01dc00340038dbe003c37b854b0e020dc400680910de21b941a783230022004c42f86690b46215c3758041037a068c00140118a961c0423486ef0e6e140433285970cda179c22280d10c32094401b8511042206d437e84e90021004e13b82d10dd5003e22f86de801b0034009800f002a0c72007c0130dde003437686f70dbe152c38083710646050c00786f1095e0c4433686eb01c601640b04013801a152c38084690dda084c32d891f0dbd0036006837d0b260d7422c8399065e005c145400d8dea1bdc1b686ed001a004c378801d095e1c0200ec36d122224b42c5813101a221bc29e86030bde179c00e86ef00421bf2006c6f50dbe1bb43ff86f7003e008c257830f0dd614d400686f880470dac1b6837306ea1bdc00a87010b1e0d5a00fc7010dc21bf200cc377003215f2006c3330019005600a827d01be1b7a00bc27d06621b7a00ac0010ddd004e37b86f506161bc2008c015003d002e00580650022118400983f50e021bc437683710c52045c005806508c2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15854 : (runProg 6 (evenMask 217) (s15854,get4 s15854 0) p15854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h40 h56 h64 h79 h80 h103 h108 h120 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u38 := (R u56 (R u40 (R u39 Z2033 39) 40) 56)
  have u36 := (R u56 (R u40 (R u39 Z2036 39) 40) 56)
  have u48 := (R u56 (R u40 (R u39 Z2038 39) 40) 56)
  have u8 := (R u56 (R u40 (R u39 Z2040 39) 40) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s15854 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7414 u80 80),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1032,(R u39 Z2003 39),Z3596⟩,⟨Z173,Z1239,(R u113 Z2506 113),(R Z4094 u12 12)⟩,⟨(R u65 Z434 65),Z1408,(R u56 Z2796 56),(R (R Z4897 u8 8) u48 48)⟩,⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R u93 Z1590 93),Z3254,(R Z5738 u48 48)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7477 u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1095,Z2191,Z3647⟩,⟨(R u1 Z195 1),(R u93 Z1292 93),(R u49 Z2530 49),(R Z4275 u36 36)⟩,⟨Z499,(R u124 Z1448 124),(R u113 Z2927 113),(R Z5097 u48 48)⟩,⟨Z920,(R u49 (R u1 Z1669 1) 49),Z3335,(R Z6780 u80 80)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7537,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1145,(R u45 Z2307 45),Z3793⟩,⟨Z287,Z1343,(R u49 Z2588 49),(R Z4514 u36 36)⟩,⟨(R u79 Z543 79),(R u93 Z1486 93),(R u124 Z3026 124),(R Z5376 u36 36)⟩,⟨Z983,Z1765,Z3427,(R Z6942 u80 80)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7719,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1183,(R u126 (R u109 Z2365 109) 126),Z3882⟩,⟨(R u79 Z334 79),Z1368,(R u113 Z2708 113),(R Z4752 u8 8)⟩,⟨(R (R Z616 u80 80) u108 108),(R u93 Z1532 93),(R u124 Z3096 124),(R (R Z5554 u38 38) u48 48)⟩,⟨Z1016,(R (R Z1869 u104 104) u108 108),Z3536,(R Z7234 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7428 u24 24) u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1038,(R u109 Z2121 109),Z3616⟩,⟨Z181,(R Z1249 u120 120),(R u113 Z2511 113),(R (R Z4103 u12 12) u48 48)⟩,⟨(R Z455 u77 77),Z1413,Z2831,(R (R Z4947 u12 12) u48 48)⟩,⟨(R (R (R (R Z802 u8 8) u12 12) u15 15) u48 48),(R u93 (R u79 Z1595 79) 93),(R Z3263 u125 125),(R (R Z5810 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7488 u64 64) u80 80),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1116 u24 24),Z2209,Z3719⟩,⟨Z247,Z1309,(R u113 Z2551 113),Z4378⟩,⟨Z508,(R u124 Z1454 124),Z2946,(R Z5143 u48 48)⟩,⟨Z927,(R u113 (R u65 Z1695 65) 113),Z3353,(R Z6787 u80 80)⟩⟩,⟨⟨⟨Z88,(R Z7572 u24 24),Z88,Z88⟩,Z1160,(R u109 Z2315 109),Z3823⟩,⟨Z291,Z1350,(R u113 Z2604 113),Z4550⟩,⟨Z547,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u124 Z3031 124),(R Z5438 u48 48)⟩,⟨Z988,(R Z1812 u103 103),Z3472,(R Z7073 u80 80)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7761,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1193,(R u45 (R u39 Z2396 39) 45),Z3886⟩,⟨Z380,Z1381,(R Z2731 u125 125),(R (R Z4790 u8 8) u38 38)⟩,⟨Z682,(R u126 (R u93 Z1536 93) 126),(R u126 (R Z3205 u125 125) 126),(R Z5603 u48 48)⟩,⟨Z1020,Z1969,Z3564,(R Z7298 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7438 u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1042,Z2150,Z3632⟩,⟨Z186,Z1254,(R u113 Z2521 113),Z4130⟩,⟨(R Z480 u12 12),Z1424,(R (R Z2837 u103 103) u120 120),(R (R Z4992 u12 12) u36 36)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z1628 u24 24) u64 64),(R u126 (R u124 Z3302 124) 126),(R Z6307 u80 80)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7506 u24 24),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1125,(R Z2239 u108 108),Z3726⟩,⟨(R (R Z270 u8 8) u38 38),Z1321,(R u113 Z2555 113),Z4422⟩,⟨Z512,(R u124 Z1458 124),(R u126 (R u124 Z2983 124) 126),(R Z5322 u48 48)⟩,⟨Z933,Z1712,Z3373,Z6802⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7585,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1171 u24 24),(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3843⟩,⟨Z300,Z1354,(R u113 Z2614 113),(R Z4675 u48 48)⟩,⟨(R u79 Z557 79),(R u29 Z1505 29),Z3044,(R (R Z5468 u36 36) u48 48)⟩,⟨Z993,(R Z1817 u103 103),Z3493,Z7165⟩⟩,⟨⟨⟨Z139,Z7844,Z139,Z139⟩,Z1198,(R u109 (R u79 Z2421 79) 109),(R (R Z4030 u8 8) u48 48)⟩,⟨(R Z400 u80 80),Z1388,(R u126 Z2768 126),(R (R Z4833 u8 8) u48 48)⟩,⟨Z715,(R u29 Z1557 29),(R u126 (R Z3209 u125 125) 126),(R Z5646 u48 48)⟩,⟨Z1024,Z1975,Z3581,Z7311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7455 u80 80),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u93 Z1077 93),Z2182,Z3639⟩,⟨Z190,(R u29 Z1266 29),(R u49 Z2525 49),Z4166⟩,⟨Z488,Z1442,(R u56 (R u40 Z2846 40) 56),(R (R (R Z5024 u12 12) u38 38) u48 48)⟩,⟨Z894,(R Z1655 u80 80),Z3324,Z6519⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7511 u24 24) u64 64),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1134,(R (R (R (R Z2268 u12 12) u36 36) u48 48) u60 60),Z3739⟩,⟨Z281,Z1330,Z2575,Z4470⟩,⟨(R (R Z537 u12 12) u15 15),(R u29 Z1477 29),(R u124 Z2988 124),Z5357⟩,⟨Z959,Z1750,Z3408,(R Z6826 u24 24)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z7639 u24 24),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1177,(R u109 Z2360 109),Z3868⟩,⟨(R u79 Z328 79),Z1359,Z2628,(R (R Z4735 u8 8) u12 12)⟩,⟨Z605,(R u93 Z1528 93),(R u124 Z3085 124),(R Z5516 u48 48)⟩,⟨Z1003,Z1860,Z3500,(R Z7203 u24 24)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z1230,(R u49 Z2490 49),(R Z4050 u12 12)⟩,⟨Z406,Z1400,(R u126 Z2780 126),(R (R (R Z4863 u8 8) u36 36) u48 48)⟩,⟨(R (R Z721 u77 77) u80 80),(R u93 Z1580 93),(R Z3234 u64 64),(R Z5701 u48 48)⟩,⟨Z1028,(R u40 (R u39 Z1983 39) 40),Z3591,(R Z7407 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7417 u80 80),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1033,(R u45 Z2084 45),Z3613⟩,⟨Z175,Z1241,(R u113 Z2507 113),(R Z4098 u12 12)⟩,⟨(R u65 Z440 65),Z1409,(R u56 (R u39 Z2797 39) 56),(R (R Z4916 u12 12) u48 48)⟩,⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R u93 (R u79 Z1591 79) 93),(R Z3258 u125 125),(R Z5746 u48 48)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7481 u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1101,Z2197,Z3649⟩,⟨(R u65 Z221 65),(R u93 Z1293 93),(R u49 Z2531 49),(R Z4294 u48 48)⟩,⟨Z501,(R u124 Z1449 124),(R u113 Z2928 113),(R Z5110 u48 48)⟩,⟨Z921,(R u49 (R u1 Z1675 1) 49),Z3339,(R (R Z6781 u24 24) u80 80)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7550 u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1146,(R u45 Z2312 45),Z3794⟩,⟨Z288,Z1344,(R u49 Z2590 49),(R Z4533 u48 48)⟩,⟨(R u79 Z544 79),(R u93 Z1489 93),(R u124 Z3028 124),(R (R Z5385 u38 38) u48 48)⟩,⟨Z984,(R u39 Z1782 39),Z3452,(R Z6944 u80 80)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7723,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1184,Z2382,Z3883⟩,⟨(R u79 Z340 79),Z1369,(R u113 Z2714 113),(R Z4762 u8 8)⟩,⟨(R (R Z617 u80 80) u108 108),(R u126 (R u93 Z1533 93) 126),(R u124 (R Z3102 u108 108) 124),(R Z5572 u48 48)⟩,⟨Z1017,(R u109 Z1905 109),Z3538,Z7246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7430 u24 24) u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1039,(R u109 Z2122 109),Z3617⟩,⟨Z183,(R Z1250 u120 120),(R u113 Z2514 113),(R (R Z4104 u12 12) u48 48)⟩,⟨Z459,Z1414,(R (R Z2834 u103 103) u120 120),(R (R Z4961 u12 12) u48 48)⟩,⟨(R u49 (R u1 Z840 1) 49),Z1606,(R u126 (R u124 Z3291 124) 126),(R Z5846 u48 48)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7489 u24 24),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1117 u24 24),Z2215,Z3721⟩,⟨Z255,Z1310,(R u113 Z2552 113),(R Z4402 u48 48)⟩,⟨Z509,(R u124 Z1455 124),(R Z2970 u60 60),(R (R Z5160 u38 38) u48 48)⟩,⟨Z930,(R u113 (R u65 Z1701 65) 113),Z3355,(R Z6789 u80 80)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7574 u24 24),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1161,(R u109 Z2318 109),Z3826⟩,⟨Z292,Z1351,(R u113 Z2605 113),(R (R Z4572 u36 36) u48 48)⟩,⟨(R u79 Z550 79),(R u29 Z1501 29),(R u124 Z3032 124),(R Z5449 u48 48)⟩,⟨Z989,(R Z1813 u103 103),Z3488,(R Z7080 u80 80)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7789,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1195,(R u109 Z2409 109),(R Z3986 u8 8)⟩,⟨Z382,Z1382,Z2734,(R (R Z4794 u8 8) u48 48)⟩,⟨Z692,Z1553,(R u126 (R Z3206 u125 125) 126),(R Z5611 u36 36)⟩,⟨Z1021,(R Z1972 u104 104),Z3572,(R Z7303 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7440 u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u29 Z1044 29),Z2151,Z3633⟩,⟨Z187,(R u29 Z1255 29),Z2522,Z4134⟩,⟨(R Z481 u12 12),(R (R Z1437 u12 12) u60 60),(R (R Z2838 u103 103) u120 120),(R (R Z4997 u12 12) u48 48)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z1630 u24 24) u64 64),(R u126 (R u124 Z3303 124) 126),(R Z6335 u80 80)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7508 u24 24),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1127,(R Z2240 u108 108),Z3729⟩,⟨Z275,Z1322,(R u113 Z2556 113),Z4426⟩,⟨(R (R Z533 u12 12) u15 15),(R u124 Z1459 124),(R u126 (R u124 Z2984 124) 126),(R Z5335 u48 48)⟩,⟨Z934,(R (R Z1734 u36 36) u38 38),Z3375,(R Z6806 u24 24)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z7586,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1172 u24 24),(R u45 Z2336 45),Z3854⟩,⟨(R u39 Z316 39),Z1355,(R u113 Z2615 113),(R Z4705 u48 48)⟩,⟨Z562,(R u29 Z1506 29),(R u124 Z3079 124),(R (R Z5476 u38 38) u48 48)⟩,⟨Z997,Z1847,Z3495,Z7177⟩⟩,⟨⟨⟨Z141,Z7846,Z141,Z141⟩,Z1199,(R u109 (R u79 Z2424 79) 109),(R (R Z4031 u8 8) u48 48)⟩,⟨(R (R Z401 u80 80) u104 104),Z1389,(R u126 Z2769 126),(R (R Z4839 u8 8) u36 36)⟩,⟨(R (R Z718 u77 77) u80 80),(R u29 Z1564 29),Z3211,(R Z5658 u48 48)⟩,⟨Z1025,(R Z1976 u104 104),Z3582,(R Z7313 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7457 u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u93 Z1082 93),(R Z2183 u108 108),Z3641⟩,⟨Z191,(R u93 Z1281 93),(R u49 Z2526 49),(R Z4170 u48 48)⟩,⟨Z495,(R u124 Z1443 124),(R u56 (R u40 Z2852 40) 56),(R (R Z5037 u12 12) u48 48)⟩,⟨Z904,(R Z1656 u80 80),Z3325,Z6681⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7520,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1135,(R u45 Z2300 45),Z3756⟩,⟨Z282,Z1335,(R u49 Z2576 49),(R Z4494 u48 48)⟩,⟨(R u79 Z539 79),(R u29 Z1483 29),(R u126 Z2989 126),(R Z5358 u48 48)⟩,⟨Z960,Z1761,Z3413,(R (R Z6828 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7675 u24 24),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1179,(R u126 (R u109 Z2361 109) 126),Z3875⟩,⟨Z329,Z1360,(R (R Z2652 u36 36) u60 60),(R (R (R Z4741 u8 8) u12 12) u36 36)⟩,⟨(R Z612 u80 80),(R u93 Z1529 93),(R u124 Z3089 124),(R Z5527 u48 48)⟩,⟨Z1004,(R (R Z1865 u104 104) u108 108),Z3505,(R Z7215 u24 24)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z1233,(R u49 Z2494 49),(R Z4066 u12 12)⟩,⟨(R u1 Z408 1),Z1402,(R Z2783 u120 120),(R (R Z4870 u8 8) u38 38)⟩,⟨(R u79 Z767 79),(R u93 Z1581 93),(R Z3235 u64 64),(R (R Z5712 u36 36) u48 48)⟩,⟨Z1029,(R u40 (R u39 Z1984 39) 40),Z3593,(R Z7409 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7421 u80 80),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1034,(R u109 Z2110 109),Z3614⟩,⟨Z178,Z1244,(R u113 Z2508 113),(R (R Z4101 u12 12) u48 48)⟩,⟨(R u65 Z446 65),Z1410,(R u39 Z2807 39),(R (R Z4942 u12 12) u36 36)⟩,⟨(R u79 (R Z776 u77 77) 79),(R u93 Z1592 93),(R Z3260 u125 125),(R (R Z5782 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7484 u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1112,Z2198,Z3684⟩,⟨(R u65 Z232 65),Z1304,(R u49 Z2532 49),(R Z4351 u48 48)⟩,⟨Z506,(R u124 Z1452 124),(R u113 Z2934 113),(R Z5122 u48 48)⟩,⟨Z923,(R u49 (R u1 Z1678 1) 49),Z3351,(R Z6782 u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7559,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1147,(R u109 Z2313 109),Z3799⟩,⟨Z289,Z1347,(R u49 Z2591 49),(R Z4534 u48 48)⟩,⟨(R u79 Z545 79),(R u93 Z1490 93),(R u124 Z3029 124),(R Z5411 u48 48)⟩,⟨Z985,(R u39 Z1783 39),Z3470,Z7029⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7725,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1186,(R u45 (R u39 Z2393 39) 45),Z3884⟩,⟨(R u79 Z343 79),Z1375,(R u113 Z2719 113),(R (R Z4763 u8 8) u48 48)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u93 Z1534 93),(R u45 (R u29 Z3121 29) 45),(R Z5580 u48 48)⟩,⟨Z1018,(R u109 Z1906 109),Z3539,(R Z7247 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7432 u24 24) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1040,Z2133,Z3619⟩,⟨Z184,(R Z1251 u120 120),(R u113 Z2515 113),(R Z4118 u12 12)⟩,⟨Z466,Z1415,(R Z2835 u120 120),(R (R Z4974 u12 12) u48 48)⟩,⟨(R u49 (R u1 Z846 1) 49),Z1612,(R u126 Z3294 126),(R Z5856 u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7490,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1119 u24 24),Z2235,Z3722⟩,⟨Z264,Z1311,(R u113 Z2553 113),(R Z4403 u48 48)⟩,⟨Z510,Z1456,(R u126 (R u124 Z2973 124) 126),(R Z5178 u48 48)⟩,⟨Z931,(R u113 (R u65 Z1704 65) 113),Z3357,(R Z6791 u80 80)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z7575 u24 24),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1167,(R u109 Z2319 109),Z3829⟩,⟨Z293,Z1352,(R u113 Z2612 113),(R (R Z4603 u38 38) u48 48)⟩,⟨(R u79 Z551 79),(R u29 Z1502 29),(R u124 Z3033 124),(R Z5459 u48 48)⟩,⟨Z991,(R Z1814 u103 103),Z3489,(R Z7107 u24 24)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7825 u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1196,(R u109 (R u79 Z2412 79) 109),(R Z3988 u8 8)⟩,⟨Z385,Z1383,(R u56 Z2738 56),(R (R Z4808 u8 8) u48 48)⟩,⟨Z694,(R u29 Z1554 29),(R u126 (R Z3207 u125 125) 126),(R (R Z5620 u38 38) u48 48)⟩,⟨Z1022,(R Z1973 u104 104),Z3575,(R Z7305 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7442 u80 80),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u93 Z1070 93),Z2152,Z3635⟩,⟨Z188,(R u29 Z1260 29),(R u49 Z2523 49),Z4138⟩,⟨(R Z485 u12 12),(R (R Z1439 u12 12) u60 60),(R u56 Z2841 56),(R (R Z5002 u12 12) u36 36)⟩,⟨(R u113 (R u65 Z876 65) 113),Z1650,Z3319,(R Z6341 u80 80)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7509 u24 24),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1132,(R (R (R Z2266 u12 12) u36 36) u60 60),Z3733⟩,⟨Z276,Z1327,(R u113 Z2557 113),(R Z4450 u48 48)⟩,⟨(R (R Z534 u12 12) u15 15),(R u29 Z1469 29),(R u126 (R u124 Z2985 124) 126),(R Z5347 u48 48)⟩,⟨Z936,(R (R Z1735 u36 36) u38 38),Z3376,(R Z6818 u24 24)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7625,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1173 u24 24),(R u126 (R u109 Z2358 109) 126),Z3861⟩,⟨(R u39 Z319 39),Z1356,(R u113 Z2616 113),(R Z4706 u48 48)⟩,⟨Z593,(R u29 Z1508 29),(R u124 Z3082 124),(R Z5494 u48 48)⟩,⟨Z998,Z1848,Z3496,(R Z7198 u80 80)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z7848 u64 64),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,Z1200,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R Z4032 u8 8) u48 48)⟩,⟨(R (R Z404 u80 80) u104 104),Z1391,(R u126 Z2777 126),(R (R Z4844 u8 8) u48 48)⟩,⟨(R (R Z719 u77 77) u80 80),(R u29 Z1566 29),(R Z3232 u64 64),(R (R Z5675 u38 38) u48 48)⟩,⟨Z1026,(R u40 (R u39 Z1978 39) 40),Z3585,Z7318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7459 u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u93 Z1083 93),(R Z2185 u108 108),Z3642⟩,⟨Z192,(R u93 Z1286 93),(R u49 Z2528 49),(R Z4171 u48 48)⟩,⟨Z496,(R u124 Z1446 124),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z5042 u12 12) u48 48)⟩,⟨Z906,(R Z1657 u80 80),Z3328,Z6683⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7532 u108 108),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1142,(R u45 Z2304 45),Z3763⟩,⟨Z285,Z1341,(R u49 Z2578 49),(R Z4495 u48 48)⟩,⟨Z541,(R u93 Z1484 93),Z2999,(R Z5368 u48 48)⟩,⟨Z967,Z1762,Z3417,Z6876⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7677 u24 24) u64 64),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1180,(R u126 (R u109 Z2363 109) 126),Z3880⟩,⟨(R u79 Z331 79),Z1362,(R u124 Z2674 124),(R (R Z4745 u8 8) u12 12)⟩,⟨(R (R Z613 u80 80) u108 108),(R u126 (R u93 Z1530 93) 126),(R u124 Z3091 124),(R Z5537 u48 48)⟩,⟨Z1005,(R (R Z1866 u104 104) u108 108),Z3527,Z7216⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z1235,(R u49 Z2496 49),(R Z4070 u12 12)⟩,⟨(R u1 Z420 1),Z1406,Z2787,(R (R (R Z4871 u8 8) u38 38) u48 48)⟩,⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R u93 (R u79 Z1582 79) 93),Z3237,(R (R Z5720 u38 38) u48 48)⟩,⟨Z1030,(R u40 (R u39 Z1987 39) 40),Z3594,(R (R Z7411 u24 24) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7425 u24 24) u80 80),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1036,(R u109 Z2116 109),Z3615⟩,⟨Z180,Z1248,(R u113 Z2510 113),(R (R Z4102 u12 12) u48 48)⟩,⟨(R u65 Z447 65),Z1411,Z2828,(R (R Z4943 u12 12) u38 38)⟩,⟨(R (R (R (R Z799 u8 8) u12 12) u15 15) u48 48),(R u93 (R u79 Z1593 79) 93),(R Z3261 u125 125),(R (R Z5802 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7486 u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1114,Z2199,Z3716⟩,⟨(R Z244 u77 77),Z1307,(R u113 Z2549 113),Z4374⟩,⟨Z507,Z1453,(R Z2942 u125 125),(R Z5133 u48 48)⟩,⟨Z926,(R u49 (R u1 Z1679 1) 49),Z3352,(R Z6784 u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7567 u24 24),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1148,(R u109 Z2314 109),Z3800⟩,⟨Z290,Z1348,(R u113 Z2602 113),(R Z4535 u48 48)⟩,⟨Z546,(R u93 Z1493 93),(R u124 Z3030 124),(R Z5426 u48 48)⟩,⟨Z986,(R Z1789 u36 36),Z3471,(R Z7071 u80 80)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7730,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1190,(R u45 Z2394 45),Z3885⟩,⟨(R Z349 u103 103),Z1380,(R u113 Z2720 113),(R (R Z4789 u8 8) u36 36)⟩,⟨(R u45 (R u29 Z637 29) 45),(R u126 (R u93 Z1535 93) 126),(R u126 Z3195 126),(R Z5593 u48 48)⟩,⟨Z1019,Z1957,Z3540,Z7285⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7435 u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1041,Z2136,Z3620⟩,⟨Z185,(R Z1252 u120 120),(R u113 Z2517 113),Z4126⟩,⟨Z478,Z1418,(R (R Z2836 u103 103) u120 120),(R (R Z4986 u12 12) u48 48)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z1627 u24 24),(R u124 Z3297 124),(R (R Z6303 u24 24) u80 80)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7501 u24 24),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1122,(R Z2238 u108 108),Z3725⟩,⟨(R (R Z269 u8 8) u38 38),Z1316,(R u113 Z2554 113),Z4418⟩,⟨Z511,(R u124 Z1457 124),(R u124 Z2976 124),(R Z5186 u48 48)⟩,⟨Z932,(R u113 (R u65 Z1705 65) 113),Z3359,(R Z6794 u24 24)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7577 u24 24) u64 64),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1170 u24 24),(R u109 Z2322 109),Z3830⟩,⟨Z296,Z1353,(R u113 Z2613 113),(R Z4655 u48 48)⟩,⟨(R u79 Z555 79),(R u29 Z1503 29),(R u124 Z3034 124),(R Z5467 u36 36)⟩,⟨Z992,Z1815,Z3491,Z7124⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7835,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1197,(R u109 Z2420 109),(R Z4006 u8 8)⟩,⟨Z391,Z1386,(R u56 Z2747 56),(R (R Z4821 u8 8) u48 48)⟩,⟨Z714,(R u29 Z1555 29),(R u126 (R Z3208 u125 125) 126),(R Z5638 u48 48)⟩,⟨Z1023,(R Z1974 u104 104),Z3577,(R Z7308 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7451 u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u93 Z1076 93),Z2156,Z3637⟩,⟨Z189,(R u29 Z1261 29),(R u49 Z2524 49),Z4142⟩,⟨Z486,Z1441,(R u56 (R u40 Z2843 40) 56),(R (R Z5007 u12 12) u48 48)⟩,⟨Z883,(R Z1653 u80 80),Z3320,(R Z6343 u80 80)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7510 u24 24),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1133,(R (R (R (R Z2267 u12 12) u36 36) u48 48) u60 60),Z3735⟩,⟨Z277,Z1328,(R u113 Z2558 113),(R Z4451 u48 48)⟩,⟨(R Z536 u12 12),(R u29 Z1474 29),(R u124 Z2987 124),(R Z5353 u36 36)⟩,⟨Z941,(R Z1736 u36 36),Z3382,(R Z6823 u24 24)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z7637 u24 24),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1175,(R u109 Z2359 109),Z3866⟩,⟨(R (R Z321 u8 8) u15 15),Z1357,(R u113 Z2617 113),(R Z4707 u48 48)⟩,⟨Z599,(R u93 Z1527 93),(R u124 Z3083 124),(R Z5502 u48 48)⟩,⟨Z999,Z1854,Z3498,(R Z7200 u80 80)⟩⟩,⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z1228,(R (R Z2484 u80 80) u108 108),(R Z4046 u8 8)⟩,⟨(R (R Z405 u80 80) u104 104),Z1394,(R u126 Z2778 126),(R (R Z4854 u8 8) u48 48)⟩,⟨(R (R Z720 u77 77) u80 80),(R u29 Z1568 29),(R Z3233 u64 64),(R Z5693 u48 48)⟩,⟨Z1027,(R u40 (R u39 Z1981 39) 40),Z3589,Z7390⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z7472 u80 80) u108 108),Z35,Z35⟩,Z1091,Z2189,Z3644⟩,⟨Z194,(R u93 Z1287 93),(R u49 Z2529 49),Z4186⟩,⟨Z497,Z1447,(R u113 Z2921 113),(R (R Z5050 u12 12) u48 48)⟩,⟨Z907,(R Z1658 u80 80),Z3333,Z6760⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7535,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1144,(R u45 Z2305 45),Z3773⟩,⟨Z286,Z1342,(R u49 Z2579 49),Z4510⟩,⟨Z542,(R u93 Z1485 93),Z3018,(R (R Z5373 u36 36) u38 38)⟩,⟨Z979,Z1763,Z3422,Z6878⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7680 u24 24),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1181,(R u109 Z2364 109),Z3881⟩,⟨Z332,Z1365,(R Z2677 u120 120),(R (R (R Z4746 u8 8) u12 12) u48 48)⟩,⟨(R (R Z614 u80 80) u108 108),(R u93 Z1531 93),(R u124 Z3093 124),(R (R Z5546 u36 36) u48 48)⟩,⟨Z1009,(R Z1868 u108 108),Z3528,(R Z7232 u24 24)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z1238,(R u49 Z2505 49),(R Z4078 u12 12)⟩,⟨Z429,Z1407,(R u56 (R u39 Z2795 39) 56),(R (R Z4889 u8 8) u48 48)⟩,⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R u93 Z1583 93),Z3246,(R Z5733 u48 48)⟩,⟨Z1031,(R u39 Z1996 39),Z3595,(R Z7412 u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15854 ok15854)
