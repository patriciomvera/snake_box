import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s36745 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522845) (lf 1153051260133146692) (lf 57349)) (node (lf 101716168335525) (lf 139649520484396) (lf 101716168335525) (lf 101716168335525)) (node (lf 112713432342661) (lf 8855401031261475225664) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 1108015261108060268) (lf 16040927463) (lf 16040927463))) (node (node (lf 900812293645844612) (lf 3490135) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3154485289) (lf 138554572243056) (lf 3154485289) (lf 3154485289)) (node (lf 130306155323533) (lf 138003205947404) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855504637150434525356) (lf 6124985642184786214924) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12080816274) (lf 12080930868) (lf 12080816274) (lf 12080816274)) (node (lf 101717107957911) (lf 918821191039942686) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577667287) (lf 1130504671606538262) (lf 16577667287) (lf 16577667287)) (node (lf 7852679253) (lf 7231871355800711905300) (lf 7852679253) (lf 7852679253))) (node (node (lf 1351843) (lf 1135012670153392192) (lf 1351843) (lf 1351843)) (node (lf 1400987) (lf 8855337969871575646252) (lf 1400987) (lf 1400987)) (node (lf 1826975) (lf 1062950677531951160) (lf 1826975) (lf 1826975)) (node (lf 9445872513899808129212) (lf 8560118002699601379364) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1089541) (lf 3195179) (lf 1153055658985029712) (lf 1089541)) (node (lf 1400875) (lf 12080283700) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 9372081008709192351820) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 972855593964519432) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42334217805837) (lf 3342691) (lf 42334217805837) (lf 42334217805837)) (node (lf 92487031301390908245950482) (lf 900814488306286620) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16040681615) (lf 747682759824424974) (lf 16040681615) (lf 16040681615)) (node (lf 17114734831) (lf 7231952416195958210572) (lf 17114734831) (lf 17114734831))) (node (node (lf 118209782210711) (lf 89620801110044) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 7379481348182792060968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007709) (lf 747687708499165220) (lf 1007709) (lf 1007709)) (node (lf 2023543) (lf 1153029266679037972) (lf 2023543) (lf 2023543))) (node (node (lf 99517413499013) (lf 12214255644) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559213) (lf 9297978763947629002798) (lf 12953559213) (lf 12953559213)) (node (lf 15101272273) (lf 1130533261996294212) (lf 15101272273) (lf 15101272273)) (node (lf 141304359002305) (lf 1153052357497307172) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11074117765) (lf 3506487) (lf 9076897092324469669996) (lf 11074117765)) (node (lf 7315234829) (lf 112163071557696) (lf 7315234829) (lf 7315234829)) (node (lf 114912455598217) (lf 1130504670667014152) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 6789149491433807593480) (lf 15906726091) (lf 15906726091))) (node (node (lf 1215997189164187654) (lf 3342703) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 93091568025198314593222676) (lf 918839882200645660) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101206733) (lf 1098963530759962638) (lf 15101206733) (lf 15101206733)) (node (lf 62129722695761) (lf 9076861010750892507148) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269787) (lf 783720904101576748) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 7896071247040891846696) (lf 4362543145) (lf 4362543145)) (node (lf 1663131) (lf 1107975678689460260) (lf 1663131) (lf 1663131)) (node (lf 1144050111280365750) (lf 1153055654958497812) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 88859811120685952352403462) (lf 109961766567966) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523341855) (lf 9372026949020989390894) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 1130533262801600592) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 8781713119864653971494) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122439) (lf 3342661) (lf 1122439) (lf 1122439)) (node (lf 3154436111) (lf 123158993305676) (lf 3154436111) (lf 3154436111)) (node (lf 1663115) (lf 1130538755527983112) (lf 1663115) (lf 1663115)) (node (lf 132507057873069) (lf 8707800026287440527368) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 7379454321087469649950) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 133055269986450) (lf 118757658886164) (lf 133055269986450) (lf 133055269986450)) (node (lf 1153054011731837160) (lf 8707800029585975410702) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10671546511) (lf 918829992434565166) (lf 10671546511) (lf 10671546511)) (node (lf 516147) (lf 9297942734051098345516) (lf 516147) (lf 516147)) (node (lf 138553499295948) (lf 1071947981182058534) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072827) (lf 972891878788300822) (lf 2072827) (lf 2072827))) (node (node (lf 57727112241189) (lf 117659019165736) (lf 57727112241189) (lf 57727112241189)) (node (lf 17248559295) (lf 7379562420672666271798) (lf 17248559295) (lf 17248559295)) (node (lf 15638241477) (lf 135254427000950) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 1098997068683182136) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 1071975472529522768) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 109962840309806) (lf 128105521160359) (lf 128105521160359)) (node (lf 125357748953220) (lf 918844280784126024) (lf 125357748953220) (lf 125357748953220)) (node (lf 16577847527) (lf 1130537662861443182) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 7583686697) (lf 864777994168942620) (lf 7583686697) (lf 7583686697)) (node (lf 8707854109071898132676) (lf 1130533258238197772) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 972858892767887372) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 13690830883) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 9372080983420424912926) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134423) (lf 1130517865746268182) (lf 14430134423) (lf 14430134423)) (node (lf 8389566517) (lf 1153012774004375572) (lf 8389566517) (lf 8389566517))) (node (node (lf 1351717) (lf 139648916504660) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 7896125292435443646508) (lf 1548349) (lf 1548349)) (node (lf 193520556818524) (lf 1130537659237564472) (lf 193520556818524) (lf 193520556818524)) (node (lf 14093884496544902529086) (lf 1153029267752779812) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 140753059381352) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 138550545711156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399365) (lf 1130480481410842632) (lf 14027399365) (lf 14027399365)) (node (lf 128108474212521) (lf 7674512142180183867400) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112711552835723) (lf 3309929) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282388627) (lf 1080958476085461020) (lf 12282388627) (lf 12282388627)) (node (lf 1071978771065159822) (lf 882790748645785614) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040943791) (lf 9076626823570268815372) (lf 16040943791) (lf 16040943791))) (node (node (lf 963870386419851410) (lf 139648916504604) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3825655861) (lf 9371729708147047514152) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 882795697320525860) (lf 1810643) (lf 1810643)) (node (lf 7986667575) (lf 9002947938064399990804) (lf 7986667575) (lf 7986667575))) (node (node (lf 8412526040113757855906) (lf 688156) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16980091053) (lf 7896071250339426730030) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 1130537660042870852) (lf 843877) (lf 843877)) (node (lf 141304224686305) (lf 1153022670817132582) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 1153056760509939822) (lf 13221798021)) (node (lf 130303739125901) (lf 131954281152576) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668971721) (lf 1130517864806744072) (lf 128107668971721) (lf 128107668971721)) (node (lf 9224444023324234301610) (lf 1153012773199069192) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480971) (lf 3408249) (lf 10671480971) (lf 10671480971)) (node (lf 99517816152213) (lf 1135012667535654940) (lf 99517816152213) (lf 99517816152213)) (node (lf 16175079633) (lf 140747891392526) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510992464) (lf 972858892902105102) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269907) (lf 900814494413422636) (lf 1269907) (lf 1269907)) (node (lf 106115288719541) (lf 9371846801737359360040) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 828753601303609382) (lf 6510321741) (lf 6510321741)) (node (lf 9372058511608756486326) (lf 9076536757075279380502) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 127005875314855) (lf 123155906297886) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114341567) (lf 7527091336166825705524) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 1130537660848177232) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 1153055656166457382) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3211601) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 14362001492) (lf 61026049777679) (lf 61026049777679)) (node (lf 42336231399437) (lf 698139315498287116) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091621) (lf 1062968268442927112) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 31339772796951) (lf 9297933719155262193694) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544308438262509879316) (lf 1062934734143586324) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153054011597586640) (lf 1071975468100337678) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 8191210140077751713934) (lf 1144009973803499566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564861) (lf 810742496564248620) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 1107976778201088038) (lf 6510338079) (lf 6510338079)) (node (lf 2072701) (lf 1153035863883120662) (lf 2072701) (lf 2072701))) (node (node (lf 31338833174537) (lf 139649252048936) (lf 31338833174537) (lf 31338833174537)) (node (lf 1153027620231151800) (lf 9298077847537477845046) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 17181925592) (lf 15906676901) (lf 15906676901)) (node (lf 3162383) (lf 9076861034940148318264) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 8707908152260916215888) (lf 1335429)) (node (lf 128104447385737) (lf 123156980039726) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646727) (lf 9371954905720602493000) (lf 1646727) (lf 1646727)) (node (lf 16577781927) (lf 140754334629998) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3473761) (lf 11476770955) (lf 11476770955)) (node (lf 7583834157) (lf 810740295393411100) (lf 7583834157) (lf 7583834157)) (node (lf 8707854107422429315212) (lf 1130537656284774412) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438291503) (lf 1153002877862707212) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5838921751) (lf 15033172035) (lf 5838921751) (lf 5838921751)) (node (lf 105015642742935) (lf 7084324435803647606824) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509769) (lf 1062934734277804054) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664576181) (lf 9002839851673342902292) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88255274414891845003001860) (lf 1135039058432458864) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389140541) (lf 8855401020266358947884) (lf 8389140541) (lf 8389140541)) (node (lf 15101321433) (lf 140754334187576) (lf 15101321433) (lf 15101321433)) (node (lf 141304358953199) (lf 1062968270321975332) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2483200005) (lf 3375413) (lf 1108019663248212084) (lf 2483200005)) (node (lf 11745452171) (lf 112162400469046) (lf 11745452171) (lf 11745452171)) (node (lf 14564335817) (lf 1130484879457419272) (lf 14564335817) (lf 14564335817)) (node (lf 8855486620552901755048) (lf 7674521149379438624776) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 918828891447050372) (lf 3195245) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 864786790262095900) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 118757658837006) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762366017710) (lf 972891878117212172) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1543675913) (lf 918821190502998046) (lf 1543675913) (lf 1543675913)) (node (lf 3825655849) (lf 810740297540993064) (lf 3825655849) (lf 3825655849)) (node (lf 1827027) (lf 1044925283906158628) (lf 1827027) (lf 1827027)) (node (lf 140204310421719) (lf 1098997066267262996) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1368103) (lf 16912449564) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 7527172397661583638574) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 140750642962500) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157564759124345056) (lf 8560226090190170095654) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 1543577607) (lf 1543577607)) (node (lf 846771849111306380) (lf 13422461000) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262142083443753096) (lf 1130531058946473992) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930637) (lf 8560117987306438590472) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222791) (lf 3539321) (lf 11745222791) (lf 11745222791)) (node (lf 101716973625493) (lf 112155823800348) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353737) (lf 1130493676355878932) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363561) (lf 1153011674090078222) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10478164998020038606868) (lf 1008900885470511148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105565532897460) (lf 9371864816135868874792) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369941) (lf 936839992360697894) (lf 8389369941) (lf 8389369941)) (node (lf 7852597305) (lf 7674674279463350894614) (lf 7852597305) (lf 7852597305))) (node (node (lf 8486322024707362447522) (lf 94569274638376) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819226783) (lf 9298059832039456702516) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 140754334384208) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 1153029269094957112) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4899020807) (lf 3342675) (lf 4899020807) (lf 4899020807)) (node (lf 105015105872015) (lf 17046683732) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 747682759690207244) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 8707908112678497615880) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3557007381) (lf 1335324) (lf 3557007381) (lf 3557007381)) (node (lf 65424633258007) (lf 7379562407478526738462) (lf 65424633258007) (lf 65424633258007)) (node (lf 1540295950055694418) (lf 1098963531162615828) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 16443662547) (lf 1153052356020912142) (lf 16443662547) (lf 16443662547))) (node (node (lf 15033958558) (lf 1080962877555081268) (lf 15033958558) (lf 15033958558)) (node (lf 2056381) (lf 9371756731943835041836) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 882806692436803640) (lf 15101321431) (lf 15101321431)) (node (lf 114852565098911132447113276) (lf 1153049058022850582) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2751766537) (lf 105564659515436) (lf 2751766537) (lf 2751766537)) (node (lf 1613893) (lf 918839882737614912) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 1130534363923857512) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375385) (lf 8707800059272789360708) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 9076861048134287851600) (lf 1204363)) (node (lf 1044928033423917192) (lf 100067638165556) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1892487) (lf 1135019264605585484) (lf 1892487) (lf 1892487)) (node (lf 7584161833) (lf 972854494452875272) (lf 7584161833) (lf 7584161833))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369155863667130408) (lf 92364614205468) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1712271) (lf 698140415144149006) (lf 1712271) (lf 1712271)) (node (lf 132507192090799) (lf 972867688861040652) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615985488019) (lf 16912769148) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 8855211866882985787432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687688) (lf 1130537656955863062) (lf 123159866687688) (lf 123159866687688)) (node (lf 138554908754100) (lf 8560172037099036901396) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 125905692598437) (lf 11274616860) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094009373) (lf 7084369475098456277038) (lf 4094009373) (lf 4094009373)) (node (lf 15101305049) (lf 138003206406212) (lf 15101305049) (lf 15101305049)) (node (lf 9445881521099197104318) (lf 8781695104366632828964) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10000343173) (lf 3522869) (lf 9076861061328427384936) (lf 10000343173)) (node (lf 3020251173) (lf 131953610063926) (lf 3020251173) (lf 3020251173)) (node (lf 14564270217) (lf 1130493675550572552) (lf 14564270217) (lf 14564270217)) (node (lf 1925227) (lf 6789140484234552836104) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3162479) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 918834384642424860) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513271053890756684) (lf 1062934733740933134) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 7584211053) (lf 1062968268711362572) (lf 7584211053) (lf 7584211053))) (node (node (lf 153933104447496) (lf 774711505823563816) (lf 153933104447496) (lf 153933104447496)) (node (lf 4362543157) (lf 7527091329569755938856) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 1071946881670430756) (lf 1728715) (lf 1728715)) (node (lf 140204310323383) (lf 9003056024455457079316) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88858040197222780681601030) (lf 95668115193886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228309023) (lf 7896125293534955274286) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 138003206504528) (lf 1876131) (lf 1876131)) (node (lf 1157564758318907584) (lf 1044953871946678310) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 2617434119) (lf 3178821) (lf 2617434119) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 138551887888456) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 1130534357481406472) (lf 1679563) (lf 1679563)) (node (lf 68726792233005) (lf 8707745983091911983112) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3422724115) (lf 3391869) (lf 3422724115) (lf 3422724115)) (node (lf 134702322458773) (lf 1144026463994478620) (lf 134702322458773) (lf 134702322458773)) (node (lf 102158438002440724053245970) (lf 1130504671472320532) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507057856721) (lf 972878684111699982) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10551960965571011592206) (lf 1144008874291871788) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516157) (lf 7379481350381815316524) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 1044926383417786406) (lf 8389369885) (lf 8389369885)) (node (lf 206715971502136) (lf 7674728322658879438870) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1384489) (lf 105564391079976) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 9298077846437966217268) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 138004548747372) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 1153035866164822072) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110512261111941) (lf 3539285) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071952929991475342) (lf 139652339056726) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 112713566560397) (lf 1130511268005314572) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 1153052355618258952) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46732801187861) (lf 11275624488) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 900806792530427934) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384979) (lf 140754333892628) (lf 14564384979) (lf 14564384979)) (node (lf 16309182643) (lf 972859992816402452) (lf 16309182643) (lf 16309182643))) (node (node (lf 303139) (lf 1008906383028650038) (lf 303139) (lf 303139)) (node (lf 2056383) (lf 7527136367765052981292) (lf 2056383) (lf 2056383)) (node (lf 1827031) (lf 118759605100600) (lf 1827031) (lf 1827031)) (node (lf 139104664527037) (lf 6789149506826970382372) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3825541129) (lf 117659287601196) (lf 3825541129) (lf 3825541129)) (node (lf 97926681079912863791333380) (lf 9371864829330008408128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 140754334580840) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 1098997069488488516) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 1153052359644790852) (lf 90117)) (node (lf 92919941079177) (lf 98967723868206) (lf 92919941079177) (lf 92919941079177)) (node (lf 125358017413317) (lf 9298122889031309770816) (lf 125358017413317) (lf 125358017413317)) (node (lf 16577798375) (lf 1130538762238869612) (lf 16577798375) (lf 16577798375))) (node (node (lf 109962438189190) (lf 3359067) (lf 109962438189190) (lf 109962438189190)) (node (lf 4362461229) (lf 139654083887216) (lf 4362461229) (lf 4362461229)) (node (lf 130306960629957) (lf 1044920335097200652) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368015970476) (lf 6789068428839538032652) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 98966046916740) (lf 12215148598) (lf 98966046916740) (lf 98966046916740)) (node (lf 135802102669491) (lf 7896125284738862252062) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564384919) (lf 882790749182656534) (lf 14564384919) (lf 14564384919)) (node (lf 7852679221) (lf 7674593213570546450452) (lf 7852679221) (lf 7852679221))) (node (node (lf 1368227) (lf 1135012667535679552) (lf 1368227) (lf 1368227)) (node (lf 2056363) (lf 9298059827641410191404) (lf 2056363) (lf 2056363)) (node (lf 17114587295) (lf 1130533261190987832) (lf 17114587295) (lf 17114587295)) (node (lf 9335178535360133824700) (lf 8707691955289546227748) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 872488965) (lf 3309867) (lf 1062977069904658536) (lf 872488965)) (node (lf 3154485291) (lf 117659824472116) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 1144052852273938516) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 8707502788712033533960) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9887797121270128132100) (lf 3178857) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12282405043) (lf 918828887084204060) (lf 12282405043) (lf 12282405043)) (node (lf 1958111) (lf 1130494775464869902) (lf 1958111) (lf 1958111)) (node (lf 140203907735727) (lf 7674674273965792755724) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782145159) (lf 94568939094044) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515577) (lf 7527055300772736909352) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 1130494776941264932) (lf 778323) (lf 778323)) (node (lf 8523800691) (lf 972891878654083092) (lf 8523800691) (lf 8523800691))) (node (node (lf 125906229502117) (lf 12885426204) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980123837) (lf 9371765740242601426990) (lf 16980123837) (lf 16980123837)) (node (lf 17248821465) (lf 1071964473856475204) (lf 17248821465) (lf 17248821465)) (node (lf 141304358904033) (lf 972878685722312742) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 1153055660864077932) (lf 13221601413)) (node (lf 59926403915789) (lf 12885590080) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 882790748243132424) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 7674593206973476683784) (lf 15906726059) (lf 15906726059))) (node (node (lf 1215997190170861578) (lf 3457393) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 101716973740197) (lf 105558753935388) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948557) (lf 1130537656418992142) (lf 16174948557) (lf 16174948557)) (node (lf 7584194665) (lf 1153051256375050252) (lf 7584194665) (lf 7584194665))) (node (node (lf 237595) (lf 810742501865848876) (lf 237595) (lf 237595)) (node (lf 4362543145) (lf 7527172394363048755240) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956932425629850) (lf 1130538757407031332) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1144050111280234678) (lf 1153056754470141972) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 100617059377319) (lf 112160789856286) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575607) (lf 9372080992216517935150) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 1071971070926241872) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 9076861025044543668262) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134610055) (lf 3539273) (lf 10134610055) (lf 10134610055)) (node (lf 7449468967) (lf 131955086458956) (lf 7449468967) (lf 7449468967)) (node (lf 1679437) (lf 140747891343368) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 9002947931467330224136) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 7379472335485979164702) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 138003206012948) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587536) (lf 8781587005880947834894) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12819095703) (lf 95668451049518) (lf 12819095703) (lf 12819095703)) (node (lf 1007679) (lf 9371729710346070769708) (lf 1007679) (lf 1007679)) (node (lf 1826911) (lf 1130534359494672422) (lf 1826911) (lf 1826911)) (node (lf 2089211) (lf 8707800033984021921814) (lf 2089211) (lf 2089211))) (node (node (lf 3825541159) (lf 123156577386536) (lf 3825541159) (lf 3825541159)) (node (lf 12953559225) (lf 7527136373262611120182) (lf 12953559225) (lf 12953559225)) (node (lf 15638241445) (lf 138005219836022) (lf 15638241445) (lf 15638241445)) (node (lf 3195149) (lf 1108004267937939512) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 1098997070293794896) (lf 1106053)) (node (lf 128104447402121) (lf 112161863598126) (lf 128104447402121) (lf 128104447402121)) (node (lf 125358017388676) (lf 8855355999663247949896) (lf 125358017388676) (lf 125358017388676)) (node (lf 1958119) (lf 1108016360619688046) (lf 1958119) (lf 1958119))) (node (node (lf 2885787659) (lf 3375457) (lf 2885787659) (lf 2885787659)) (node (lf 7583834159) (lf 900806791724777500) (lf 7583834159) (lf 7583834159)) (node (lf 8117504253868195217548) (lf 1071941932861472780) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574827) (lf 8559955859918876213260) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2080563219) (lf 13690830915) (lf 2080563219) (lf 2080563219)) (node (lf 135802102669463) (lf 6420241649148895789096) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 138003206029334) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852564533) (lf 7231952420594004721684) (lf 7852564533) (lf 7852564533))) (node (node (lf 29140078370853) (lf 139646433132611) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575925) (lf 8855355984270085161004) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348688) (lf 1107986671322202139) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902398014) (lf 972891879727824932) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1409392645) (lf 3326257) (lf 1108015265201700972) (lf 1409392645)) (node (lf 11745468587) (lf 139650057355316) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 698136016694919176) (lf 14564270277) (lf 14564270277)) (node (lf 132506789159081) (lf 972858892499451912) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112711552835717) (lf 3342697) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308953267) (lf 1135001672419213340) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 1130511268139532302) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 1153022669072302092) (lf 17114718439) (lf 17114718439))) (node (node (lf 963870385950048390) (lf 756694358199435294) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558569) (lf 6715425583125804515368) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810635) (lf 1130511269615927332) (lf 1810635) (lf 1810635)) (node (lf 69826975260759) (lf 9076734914359372414996) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8412490009117514285188) (lf 14362001436) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1135012671898681516) (lf 8855301942174068244526) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 876645) (lf 1107993270875504708) (lf 876645) (lf 876645)) (node (lf 141304224686273) (lf 972885282792177702) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304812884133) (lf 138551351017536) (lf 130304812884133) (lf 130304812884133)) (node (lf 119311039013001) (lf 118757658787848) (lf 119311039013001) (lf 119311039013001)) (node (lf 1941613) (lf 7231952413996934955016) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 3424633) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573477) (lf 918844280247222300) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 140754333843470) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107241) (lf 8559955861018387841038) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269899) (lf 900814488306475052) (lf 1269899) (lf 1269899)) (node (lf 101717107974313) (lf 7896125290236420390952) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389402717) (lf 1130504672680280102) (lf 8389402717) (lf 8389402717)) (node (lf 7986913385) (lf 9076545764274534137878) (lf 7986913385) (lf 7986913385))) (node (node (lf 100617059360903) (lf 131951999451166) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292335) (lf 7527136372163099492404) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1107999867945271376) (lf 7315726437) (lf 7315726437)) (node (lf 3416479) (lf 7674728341350577111096) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1237127) (lf 3244369) (lf 1237127) (lf 1237127)) (node (lf 96218744414351) (lf 15033172052) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 698140415009931276) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823949) (lf 1098997065461956616) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1946329107) (lf 3441023) (lf 1946329107) (lf 1946329107)) (node (lf 31339772698647) (lf 7379508364282998194206) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308434414017740820) (lf 1130533258775068692) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1990771) (lf 140751985033230) (lf 1990771) (lf 1990771))) (node (node (lf 15101075615) (lf 819754099167117364) (lf 15101075615) (lf 15101075615)) (node (lf 1548467) (lf 8264952087519248678956) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 1130538757541249062) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050675347548) (lf 1108004265656238102) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57728185999399) (lf 95669054717996) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 9371864823832450269238) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 1062977065811017832) (lf 16443547845) (lf 16443547845)) (node (lf 3211535) (lf 1153051259327840312) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 8781695128555888640080) (lf 1138823)) (node (lf 128105521160329) (lf 131953073193006) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430052487) (lf 9298239987019668127816) (lf 14430052487) (lf 14430052487)) (node (lf 1892519) (lf 1130538762775740532) (lf 1892519) (lf 1892519))) (node (node (lf 13624254603) (lf 3490145) (lf 13624254603) (lf 13624254603)) (node (lf 7583834153) (lf 819747494782369820) (lf 7583834153) (lf 7583834153)) (node (lf 8707854109071898083468) (lf 1107970729880502284) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503521126143666995246) (lf 1153003977374351372) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 30238650327059) (lf 16107462768) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802505322663) (lf 7379472340983537303592) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159866687688) (lf 1130533258909286422) (lf 123159866687688) (lf 123159866687688)) (node (lf 139104664461493) (lf 1153022669609173012) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88255274414894044026257412) (lf 1144046257687216240) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074925) (lf 9298122878036193493036) (lf 4094074925) (lf 4094074925)) (node (lf 17248821471) (lf 936856485035114564) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099734106334) (lf 1071975469576732708) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 140753864687732) (lf 4630683653)) (node (lf 15772016811) (lf 12214501430) (lf 15772016811) (lf 15772016811)) (node (lf 15638077641) (lf 698140414741495816) (lf 15638077641) (lf 15638077641)) (node (lf 1049465172316979368) (lf 972859992011096072) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112161729912970) (lf 3244397) (lf 112161729912970) (lf 112161729912970)) (node (lf 31339638464533) (lf 1080959575597105180) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192777) (lf 138003205963790) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 8707800028486463782924) (lf 1974385) (lf 1974385))) (node (node (lf 3825393685) (lf 1008895937332641822) (lf 3825393685) (lf 3825393685)) (node (lf 3825655849) (lf 8264952085320225423400) (lf 3825655849) (lf 3825655849)) (node (lf 1827019) (lf 1130531060825522212) (lf 1827019) (lf 1827019)) (node (lf 140204310421687) (lf 1108004265522020372) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 30239724216359) (lf 17046683676) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592287) (lf 8855337970971087274030) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 140750642700356) (lf 1892581) (lf 1892581)) (node (lf 1157564759124345024) (lf 8707800042780114944038) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763674276) (lf 117661166649416) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 1062934733338279944) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 1153022668803866632) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745353871) (lf 3187075) (lf 11745353871) (lf 11745353871)) (node (lf 134702591025317) (lf 963882476215304220) (lf 134702591025317) (lf 134702591025317)) (node (lf 1080987069898653896) (lf 747682760227078164) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192074449) (lf 7674593210272011567118) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10478164998020038606860) (lf 1080958479508570156) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101717040857256) (lf 1134999473396285480) (lf 101717040857256) (lf 101717040857256)) (node (lf 6241820701) (lf 1130517866820010022) (lf 6241820701) (lf 6241820701)) (node (lf 206716105818216) (lf 972878684648570902) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 8486285992611741450374) (lf 95668786282536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325167) (lf 918833285667848244) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 127557845606504) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 972891881070002232) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899282953) (lf 3375445) (lf 4899282953) (lf 4899282953)) (node (lf 131403384938639) (lf 123159664394326) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 1130494775330652172) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057627309) (lf 1153049057083326472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5704491029) (lf 548892) (lf 5704491029) (lf 5704491029)) (node (lf 65424633159703) (lf 864777995511398430) (lf 65424633159703) (lf 65424633159703)) (node (lf 1540282755446358038) (lf 1130537656821645332) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 16443662515) (lf 1153056754067488782) (lf 16443662515) (lf 16443662515))) (node (node (lf 15033958558) (lf 1135006070465912884) (lf 15033958558) (lf 15033958558)) (node (lf 1564851) (lf 7527091331768779194412) (lf 1564851) (lf 1564851)) (node (lf 1843423) (lf 1130511270958104632) (lf 1843423) (lf 1843423)) (node (lf 141304224719085) (lf 9076861016248450646038) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7046766629) (lf 109962706092076) (lf 7046766629) (lf 7046766629)) (node (lf 46734412161093) (lf 7896125303430559924288) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1130537662458789992) (lf 1892455) (lf 1892455)) (node (lf 3408153) (lf 1153035866970128452) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335435) (lf 3227943) (lf 1153051260938453072) (lf 1335435)) (node (lf 8560118005452542083208) (lf 105565196386356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 126458200129670) (lf 1144026463994544204) (lf 126458200129670) (lf 126458200129670)) (node (lf 7047028777) (lf 1152998479547695112) (lf 7047028777) (lf 7047028777))) (node (node (lf 1155085) (lf 3195235) (lf 1155085) (lf 1155085)) (node (lf 1369155863667114024) (lf 1144006672784883740) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 16040730767) (lf 1130485979371716622) (lf 16040730767) (lf 16040730767)) (node (lf 140203907735783) (lf 1153011673955860492) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118208171532435) (lf 16912449603) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 9297933724652820332584) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15034163400) (lf 1130538756467507222) (lf 15034163400) (lf 15034163400)) (node (lf 134706416615604) (lf 8707745989688981749780) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 99517145063557) (lf 11543085084) (lf 99517145063557) (lf 99517145063557)) (node (lf 8389107757) (lf 7379517380278345973806) (lf 8389107757) (lf 8389107757)) (node (lf 15101305041) (lf 1044942876092203076) (lf 15101305041) (lf 15101305041)) (node (lf 9408965512754617893054) (lf 1153049058962374692) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 1153052362060709992) (lf 11074084997)) (node (lf 7315234859) (lf 138550679928886) (lf 7315234859) (lf 7315234859)) (node (lf 15638012041) (lf 747682759421771784) (lf 15638012041) (lf 15638012041)) (node (lf 7449976939) (lf 972867688592605192) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750411) (lf 3211631) (lf 25840603750411) (lf 25840603750411)) (node (lf 93089501971846011145191444) (lf 100061195714588) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1513271053890756680) (lf 1130533258372415502) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856913489) (lf 1071975467966119948) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 153935386165268) (lf 783718705078321192) (lf 153935386165268) (lf 153935386165268)) (node (lf 3825639465) (lf 819747496795750440) (lf 3825639465) (lf 3825639465)) (node (lf 2056403) (lf 1130534359360454692) (lf 2056403) (lf 2056403)) (node (lf 140204310192311) (lf 1153049057888632852) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88859811120685952419553314) (lf 98966650126366) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8523341879) (lf 8855355985369596788782) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 1044949473161969744) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 1071975469710950438) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763625100) (lf 139651399532616) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772262603) (lf 1098963530357309448) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 1153029265873731592) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 138546787287068) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 882790749048438804) (lf 16309215443) (lf 16309215443)) (node (lf 141303419347153) (lf 972885281181564942) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10551960982613777399830) (lf 810743601377476654) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 499763) (lf 7527055302971760164908) (lf 499763) (lf 499763)) (node (lf 15101305037) (lf 1130531060959739942) (lf 15101305037) (lf 15101305037)) (node (lf 1024123) (lf 972885281718435862) (lf 1024123) (lf 1024123))) (node (node (lf 2751782949) (lf 109962437656616) (lf 2751782949) (lf 2751782949)) (node (lf 1441187619047702584) (lf 1135006070466052148) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 130856380489838) (lf 6778560549) (lf 6778560549)) (node (lf 3227913) (lf 1044953873154637880) (lf 3227913) (lf 3227913)))) (node (node (node (lf 92368171745412) (lf 3359063) (lf 92368171745412) (lf 92368171745412)) (node (lf 1071961176664260750) (lf 131956428636256) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510062301381) (lf 936833944040112140) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127393965) (lf 5460875833932270125068) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 83418980840616371454885892) (lf 11544059948) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93696104703966975552176150) (lf 7896107270340352737310) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748119) (lf 738675561106538518) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056519836713138) (lf 1153003977911222292) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 319523) (lf 1080963977066709046) (lf 319523) (lf 319523)) (node (lf 1466539) (lf 864785692092792876) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 138003206307896) (lf 17114587351) (lf 17114587351)) (node (lf 9445872513900345131228) (lf 972868789983297572) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7046897705) (lf 123156845821996) (lf 7046897705) (lf 7046897705)) (node (lf 97926681115941660810297348) (lf 963875879145603136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 1071986464089030764) (lf 7986864231) (lf 7986864231)) (node (lf 3391773) (lf 140751985475652) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90119) (lf 3408159) (lf 1044953874765250640) (lf 90119)) (node (lf 128104447402149) (lf 100067235512366) (lf 128104447402149) (lf 128104447402149)) (node (lf 112163609419908) (lf 9298239982621621616704) (lf 112163609419908) (lf 112163609419908)) (node (lf 1908967) (lf 140754334613612) (lf 1908967) (lf 1908967))) (node (node (lf 109962438189188) (lf 3391835) (lf 109962438189188) (lf 109962438189188)) (node (lf 7583686701) (lf 139654889193596) (lf 7583686701) (lf 7583686701)) (node (lf 121509793800333) (lf 1130531059214909452) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298226494919463764140) (lf 7231790286609372577804) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 98966046916740) (lf 12886237248) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015777091751) (lf 9298077834343338311710) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 1130511268676403222) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566565) (lf 972868788909555732) (lf 8389566565) (lf 8389566565))) (node (node (lf 1400995) (lf 1080973872671359048) (lf 1400995) (lf 1400995)) (node (lf 2056347) (lf 9371846803936382615596) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 1071957876786708536) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 9076626836764408348708) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409359877) (lf 3178801) (lf 1099005866923688040) (lf 1409359877)) (node (lf 3154468875) (lf 123157382692916) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874249) (lf 85221547401228) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388489) (lf 8781289765007005958152) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887797121271134789642) (lf 3211625) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12148170899) (lf 94563637493788) (lf 12148170899) (lf 12148170899)) (node (lf 1826959) (lf 828747553117241358) (lf 1826959) (lf 1826959)) (node (lf 16175194287) (lf 972878683977482252) (lf 16175194287) (lf 16175194287))) (node (node (lf 819742003734659206) (lf 95668450738204) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953558581) (lf 783718699776720936) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 828752501791981604) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800663) (lf 8560226080294565445652) (lf 8523800663) (lf 8523800663))) (node (node (lf 125906229436549) (lf 13422362652) (lf 125906229436549) (lf 125906229436549)) (node (lf 12685058221) (lf 7527136368864564609070) (lf 12685058221) (lf 12685058221)) (node (lf 17248821457) (lf 1130534361507938372) (lf 17248821457) (lf 17248821457)) (node (lf 141304358904001) (lf 8560118003799113007142) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 1153056760375722092) (lf 11074183301)) (node (lf 95119232770189) (lf 117660629778496) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 1130511267736879112) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 972868788104249352) (lf 16040943819) (lf 16040943819))) (node (node (lf 1215997190170861574) (lf 3252619) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 101716973740181) (lf 963875879145439260) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101206729) (lf 1107970730014720014) (lf 15101206729) (lf 15101206729)) (node (lf 7584194641) (lf 7231790287708884205582) (lf 7584194641) (lf 7584194641))) (node (node (lf 253979) (lf 810742495423397932) (lf 253979) (lf 253979)) (node (lf 532537) (lf 8855337967672552390696) (lf 532537) (lf 532537)) (node (lf 1810525) (lf 140748495478820) (lf 1810525) (lf 1810525)) (node (lf 1112522164304265398) (lf 6125057705276382412822) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 96218610196615) (lf 10603888670) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575599) (lf 7084369478396991160372) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 1130534362313244752) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 1153051258119880742) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3260747) (lf 11208351879) (lf 11208351879)) (node (lf 7449468943) (lf 138552156323916) (lf 7449468943) (lf 7449468943)) (node (lf 44535388921925) (lf 140754333794312) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127639725) (lf 1153035862943596552) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161436819) (lf 3359103) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424645268) (lf 7527046288075924013086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262509879364) (lf 1044920335634071572) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153054011731837136) (lf 1153035863346249742) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14966579351) (lf 1008901984982138926) (lf 14966579351) (lf 14966579351)) (node (lf 417835) (lf 7379508371979579588652) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 1098969578946330662) (lf 6510338135) (lf 6510338135)) (node (lf 2056435) (lf 8781587010278994346006) (lf 2056435) (lf 2056435))) (node (node (lf 2751782921) (lf 131952670539816) (lf 2751782921) (lf 2751782921)) (node (lf 17248559293) (lf 9371810780636921724982) (lf 17248559293) (lf 17248559293)) (node (lf 16443613413) (lf 17181638811) (lf 16443613413) (lf 16443613413)) (node (lf 3244301) (lf 140751985377336) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 1108004269548552272) (lf 1138821)) (node (lf 101716168319113) (lf 11677630510) (lf 101716168319113) (lf 101716168319113)) (node (lf 1761481) (lf 1135017065582329928) (lf 1761481) (lf 1761481)) (node (lf 16040911015) (lf 1130538762373087342) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 3408225) (lf 2885804043) (lf 2885804043)) (node (lf 4362444841) (lf 918821190502694940) (lf 4362444841) (lf 4362444841)) (node (lf 8707800064226900869260) (lf 1130534357749841932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574767) (lf 8707529812508821061644) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3691241495) (lf 1335380) (lf 3691241495) (lf 3691241495)) (node (lf 100617327796375) (lf 6641602578033813061672) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577650839) (lf 1044920335768289302) (lf 16577650839) (lf 16577650839)) (node (lf 7852433461) (lf 7674674278363839266836) (lf 7852433461) (lf 7852433461))) (node (node (lf 88253503491431971867082756) (lf 1135024762163740739) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575917) (lf 9298077842039919706156) (lf 4362575917) (lf 4362575917)) (node (lf 193520556818512) (lf 1130538758749208632) (lf 193520556818512) (lf 193520556818512)) (node (lf 14093884496544365527102) (lf 1153035864822644772) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483134469) (lf 3277107) (lf 140753327816812) (lf 2483134469)) (node (lf 11611234443) (lf 105565330604086) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 1130481580922486792) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110461640) (lf 9002677715489687502856) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 94567463469188) (lf 3391851) (lf 94567463469188) (lf 94567463469188)) (node (lf 16308920467) (lf 1144008871808172060) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 936833944174329870) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 972885281047347212) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870386419851398) (lf 774708756708950046) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362543159) (lf 7084360464600666636328) (lf 4362543159) (lf 4362543159)) (node (lf 2056413) (lf 118758262923300) (lf 2056413) (lf 2056413)) (node (lf 69826975162455) (lf 1153035863748902932) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 8412526037914533249156) (lf 15033171996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564735) (lf 9298023799943902789678) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 1130538759554515012) (lf 876647) (lf 876647)) (node (lf 141304224555201) (lf 1153029267886997542) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 139650862661696) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035209) (lf 138003205914632) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727060930667) (lf 7674674271766769500168) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 96217938911367) (lf 3449251) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447589) (lf 109956800512028) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178579145) (lf 698140415546802196) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363565) (lf 1153003977508569102) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10478020865789331144716) (lf 918828892922937388) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288719529) (lf 8855355982071061905448) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321693) (lf 882796796832153638) (lf 6510321693) (lf 6510321693)) (node (lf 7986913337) (lf 1153012774138593302) (lf 7986913337) (lf 7986913337))) (node (node (lf 127005875364007) (lf 138549069316126) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292319) (lf 900818887158333492) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 1130538760359821392) (lf 7852597349) (lf 7852597349)) (node (lf 3449251) (lf 972885284000137272) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 3293521) (lf 1368199) (lf 1368199)) (node (lf 131403384971431) (lf 16107044948) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388872717) (lf 738675560435449868) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823917) (lf 1108004264716713992) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 29139004465171) (lf 3506559) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508519) (lf 7527082316872943042590) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262509764628) (lf 1071941933398343700) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986913395) (lf 9076861011850404134926) (lf 7986913395) (lf 7986913395))) (node (node (lf 1573022) (lf 864790095440904244) (lf 1573022) (lf 1573022)) (node (lf 1548459) (lf 8855247897879028072492) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 140748629696550) (lf 6376054815) (lf 6376054815)) (node (lf 14020088513050675216444) (lf 140751985098774) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 57727112241161) (lf 98967589650476) (lf 57727112241161) (lf 57727112241161)) (node (lf 614467) (lf 9372080996614564446262) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 1130533264412213352) (lf 16443547813) (lf 16443547813)) (node (lf 3244303) (lf 1153052358839484472) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 1153049061915164752) (lf 1204359)) (node (lf 828755251310133384) (lf 138550143057966) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1892567) (lf 9372081006510169096264) (lf 1892567) (lf 1892567)) (node (lf 1908841) (lf 140754334679156) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161132335144) (lf 864783491727163420) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1712331) (lf 140754333827084) (lf 1712331) (lf 1712331)) (node (lf 140203907735787) (lf 6789140486433576091660) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 30238650327047) (lf 16107044931) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968320663) (lf 7527046293573482151976) (lf 135801968320663) (lf 135801968320663)) (node (lf 15034163414) (lf 1071941933532561430) (lf 15034163414) (lf 15034163414)) (node (lf 138554908754148) (lf 7674728321559367811092) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 99517413531813) (lf 1144052852273938499) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074909) (lf 9372080991117006307372) (lf 4094074909) (lf 4094074909)) (node (lf 123709890961617) (lf 1130517868833275972) (lf 123709890961617) (lf 123709890961617)) (node (lf 9445881521099734106302) (lf 140751985213476) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 140753998905462) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 117659958689846) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399305) (lf 1130485978969063432) (lf 14027399305) (lf 14027399305)) (node (lf 1080992019110232232) (lf 1153003977105915912) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 918828891447050372) (lf 3309933) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864357) (lf 900818886352863260) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716473473078755400) (lf 1044920335231418382) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946281) (lf 1153035863212032012) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3825393673) (lf 1008893184392585246) (lf 3825393673) (lf 3825393673)) (node (lf 466999) (lf 9297969753449839362088) (lf 466999) (lf 466999)) (node (lf 2056415) (lf 1062939682415673380) (lf 2056415) (lf 2056415)) (node (lf 135805995245751) (lf 140751985082388) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30239724199943) (lf 92369580261406) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523358271) (lf 9298059828740921819182) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 140754334285892) (lf 1925349) (lf 1925349)) (node (lf 1157564759124213952) (lf 8781587019075087368230) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1543626759) (lf 3522881) (lf 1543626759) (lf 1543626759)) (node (lf 1062944631225090188) (lf 123158724870216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7181279307) (lf 1130533257969762312) (lf 7181279307) (lf 7181279307)) (node (lf 62129722466349) (lf 7674728314962298044424) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206178758790) (lf 3219847) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025301) (lf 1080976068271767580) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 1130494775867523092) (lf 1728595) (lf 1728595)) (node (lf 141303419363537) (lf 972868788506902542) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 85837127663780156267462668) (lf 1080958476085649452) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105565532897448) (lf 1144006672785244200) (lf 105565532897448) (lf 105565532897448)) (node (lf 8389369933) (lf 118758397141030) (lf 8389369933) (lf 8389369933)) (node (lf 206716105818168) (lf 9076626829067826954262) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 8486322021408760414342) (lf 98967321215016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114325151) (lf 7896125296833490157620) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 138004280311912) (lf 7315693605) (lf 7315693605)) (node (lf 3383707) (lf 8707800052675719594040) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205152082650513412) (lf 3391829) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 855780147877691534) (lf 131955757547606) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306155323595) (lf 828747552983023628) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590605) (lf 9076861008551869251592) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5704687637) (lf 10940039198) (lf 5704687637) (lf 5704687637)) (node (lf 93694038668630720082395158) (lf 8855301933377975222302) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248672278) (lf 1107970730417373204) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880275) (lf 7231799298206673846292) (lf 16577880275) (lf 16577880275))) (node (node (lf 15033958558) (lf 1144013272338382900) (lf 15033958558) (lf 15033958558)) (node (lf 1564843) (lf 819749695819005996) (lf 1564843) (lf 1564843)) (node (lf 17114603743) (lf 936849887965347896) (lf 17114603743) (lf 17114603743)) (node (lf 141304224719069) (lf 1153052356557783062) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 57728185999397) (lf 112161729380396) (lf 57728185999397) (lf 57728185999397)) (node (lf 55531042086981) (lf 8855355995265201438784) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449944167) (lf 1130538761970434152) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 1044953873959944260) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335443) (lf 3309863) (lf 9076870055333542608976) (lf 1335443)) (node (lf 1044936279962468488) (lf 109963242962996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1646665) (lf 8855401037858544992332) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 6051171642093026263048) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 24740957888523) (lf 3260771) (lf 24740957888523) (lf 24740957888523)) (node (lf 1466419) (lf 783720896249823260) (lf 1466419) (lf 1466419)) (node (lf 1958091) (lf 738675560569667598) (lf 1958091) (lf 1958091)) (node (lf 16175194343) (lf 972868788372684812) (lf 16175194343) (lf 16175194343))) (node (node (lf 100615985488007) (lf 17046986878) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076626847213796245654) (lf 9371720700947792756776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 140747891458070) (lf 778333) (lf 778333)) (node (lf 1135041812513980596) (lf 8781532965983954173972) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 125906229469349) (lf 11677319196) (lf 125906229469349) (lf 125906229469349)) (node (lf 8389107741) (lf 7527091332868290822190) (lf 8389107741) (lf 8389107741)) (node (lf 17248821469) (lf 1130531062973005892) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002353) (lf 9076861023945032040484) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 9076870070726705397868) (lf 13221568645)) (node (lf 3020201997) (lf 139650191573046) (lf 3020201997) (lf 3020201997)) (node (lf 119311039013061) (lf 1130494775062216712) (lf 119311039013061) (lf 119311039013061)) (node (lf 109412288176133265261412394) (lf 8560027915313891016712) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9961448981879698046982) (lf 3244399) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93091568025198314593337380) (lf 1135007169977434140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396716473473078755400) (lf 1071941932995690510) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584211049) (lf 1108004264985149452) (lf 7584211049) (lf 7584211049))) (node (node (lf 153935386165256) (lf 819747502097350696) (lf 153935386165256) (lf 153935386165256)) (node (lf 3825639465) (lf 7527136365566029725736) (lf 3825639465) (lf 3825639465)) (node (lf 1728667) (lf 1098968479434702884) (lf 1728667) (lf 1728667)) (node (lf 135805189939383) (lf 9076861015148939018260) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88859811084653856798556166) (lf 100066161770526) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228243487) (lf 9298077843139431333934) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 1130531063778312272) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 140751985229862) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3227973) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 13690896460) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 1130537656016338952) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091627) (lf 972891877848776712) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013707411) (lf 3441021) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 139646433132572) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 1130511268542185492) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314385) (lf 1153029266276384782) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10551960982613777399822) (lf 819750800632234030) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499739) (lf 783720898799976492) (lf 499739) (lf 499739)) (node (lf 16980386013) (lf 1062940781927301158) (lf 16980386013) (lf 16980386013)) (node (lf 1040507) (lf 8781532967083465801750) (lf 1040507) (lf 1040507))) (node (node (lf 31338833174565) (lf 112161460944936) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575609) (lf 9298239976024551850036) (lf 12953575609) (lf 12953575609)) (node (lf 15906709733) (lf 138004682965102) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 1062968271664152632) (lf 3293449) (lf 3293449)))) (node (node (node (lf 109960357789828) (lf 3408215) (lf 109960357789828) (lf 109960357789828)) (node (lf 1071961176664227982) (lf 138553498501216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323589) (lf 1130517865075179532) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167116) (lf 972855594232954892) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 98966046916740) (lf 11543273516) (lf 98966046916740) (lf 98966046916740)) (node (lf 93696104730989123407757334) (lf 8265042151815214858270) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14967054551) (lf 1130493676490096662) (lf 14967054551) (lf 14967054551)) (node (lf 2007157) (lf 7231862348601457147924) (lf 2007157) (lf 2007157))) (node (node (lf 352291) (lf 1135007169977540662) (lf 352291) (lf 352291)) (node (lf 1466523) (lf 9298023798844391161900) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 1044936279022436408) (lf 14967038111) (lf 14967038111)) (node (lf 9445872513900345131196) (lf 8560036937906308562980) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7046766601) (lf 131952938975276) (lf 7046766601) (lf 7046766601)) (node (lf 97926681115943859833552900) (lf 1080969471202066496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 1130534364192292972) (lf 7449927719) (lf 7449927719)) (node (lf 3440925) (lf 1153049061109858372) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 548871) (lf 3440927) (lf 1062968273274765392) (lf 548871)) (node (lf 101716168335497) (lf 105564793733166) (lf 101716168335497) (lf 101716168335497)) (node (lf 1026932878649892996) (lf 9372081002112122585152) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638257831) (lf 1099009161364930670) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 3440987) (lf 1138699) (lf 1138699)) (node (lf 4362461225) (lf 774706000279355420) (lf 4362461225) (lf 4362461225)) (node (lf 130305886822541) (lf 1062934733606715404) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 7674512144379207122956) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12080816260) (lf 12885450816) (lf 12080816260) (lf 12080816260)) (node (lf 101717107859607) (lf 1144001175227105310) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577650899) (lf 936833944711200790) (lf 16577650899) (lf 16577650899)) (node (lf 8389566549) (lf 9076545763175022510100) (lf 8389566549) (lf 8389566549))) (node (node (lf 1466531) (lf 112155823800355) (lf 1466531) (lf 1466531)) (node (lf 9224227824150015983770) (lf 918828887621337132) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348688) (lf 1130534360702631992) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902529118) (lf 972885282657959972) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483101701) (lf 3211569) (lf 1108013066178445416) (lf 2483101701)) (node (lf 7181033515) (lf 131953475846196) (lf 7181033515) (lf 7181033515)) (node (lf 1477237857751474184) (lf 698134917183275016) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 132506789388457) (lf 1152999579059339272) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887797121271134789636) (lf 3228009) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16308936883) (lf 963864884028997660) (lf 16308936883) (lf 16308936883)) (node (lf 1958031) (lf 1130504671069667342) (lf 1958031) (lf 1958031)) (node (lf 17114718443) (lf 8707691942095406694412) (lf 17114718443) (lf 17114718443))) (node (node (lf 963857191810515078) (lf 10939432988) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825655861) (lf 7895990182247599030312) (lf 3825655861) (lf 3825655861)) (node (lf 1827037) (lf 1130504672546062372) (lf 1827037) (lf 1827037)) (node (lf 8523800631) (lf 8707800032884510294036) (lf 8523800631) (lf 8523800631))) (node (node (lf 6641602578041397330052) (lf 13690830876) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16980091061) (lf 864786791604420654) (lf 16980091061) (lf 16980091061)) (node (lf 9445746397716005191888) (lf 1098986071620747332) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304358772929) (lf 9076626837863919976486) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 1153055660998295662) (lf 13221666949)) (node (lf 130303739125925) (lf 123158187999296) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 936833943771676680) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 8560036922513145774088) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911371) (lf 3375481) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025331) (lf 1080969471201902620) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948553) (lf 1130538755930636302) (lf 16174948553) (lf 16174948553)) (node (lf 7584161873) (lf 7674512145478718750734) (lf 7584161873) (lf 7584161873))) (node (node (lf 1302683) (lf 819749701120606252) (lf 1302683) (lf 1302683)) (node (lf 466985) (lf 9298059825442386935848) (lf 466985) (lf 466985)) (node (lf 6510321749) (lf 140754334023716) (lf 6510321749) (lf 6510321749)) (node (lf 1144050110474928310) (lf 8560027923010472411158) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 127005338443943) (lf 117658348077086) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575583) (lf 7379517383576880857140) (lf 12953575583) (lf 12953575583)) (node (lf 1089999768121016482) (lf 1098992668690514000) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3326211) (lf 1153052357631524902) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1171591) (lf 3178833) (lf 1171591) (lf 1171591)) (node (lf 61026049810471) (lf 139651667968076) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710789) (lf 698136016963354636) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307900154029) (lf 1044953869933412360) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 774706002963824670) (lf 1499191) (lf 1499191)) (node (lf 12544200348022960848916) (lf 1130531059751780372) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1153054011731804368) (lf 1044953870336065550) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12819095695) (lf 1080959575597277230) (lf 12819095695) (lf 12819095695)) (node (lf 94905178124558540946620442) (lf 7527082324569524437036) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523620447) (lf 1130537658029604902) (lf 8523620447) (lf 8523620447)) (node (lf 2056427) (lf 9002947939163911618582) (lf 2056427) (lf 2056427))) (node (node (lf 7046766631) (lf 138549740404776) (lf 7046766631) (lf 7046766631)) (node (lf 17248559289) (lf 8265042165009354391606) (lf 17248559289) (lf 17248559289)) (node (lf 15906676933) (lf 17181638779) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 1153049060304551992) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 140751985573968) (lf 1204357)) (node (lf 128105521160357) (lf 117659421818926) (lf 128105521160357) (lf 128105521160357)) (node (lf 1892553) (lf 9298122893429356281928) (lf 1892553) (lf 1892553)) (node (lf 2023655) (lf 140753461534830) (lf 2023655) (lf 2023655))) (node (node (lf 9597722763) (lf 3440993) (lf 9597722763) (lf 9597722763)) (node (lf 7583670313) (lf 774711497837576220) (lf 7583670313) (lf 7583670313)) (node (lf 8707854109071898132620) (lf 1098963530625744908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438324271) (lf 9076464693983683182604) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5838725143) (lf 688195) (lf 5838725143) (lf 5838725143)) (node (lf 135801968418983) (lf 6715389554328785485864) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571222) (lf 1130531059885998102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329169461) (lf 972878684514353172) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88255274378863047984037892) (lf 1144037461594194016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575901) (lf 1144008871808499756) (lf 4362575901) (lf 4362575901)) (node (lf 193520556802128) (lf 140749837656120) (lf 193520556802128) (lf 193520556802128)) (node (lf 115457101795695841518534718) (lf 1044953871812460580) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630618117) (lf 3326259) (lf 140753462034542) (lf 4630618117)) (node (lf 15772000427) (lf 109963377180726) (lf 15772000427) (lf 15772000427)) (node (lf 13490495625) (lf 698139315229851656) (lf 13490495625) (lf 13490495625)) (node (lf 1080992019110461608) (lf 1153002877594271752) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 112159649513604) (lf 3178861) (lf 112159649513604) (lf 112159649513604)) (node (lf 8929043885775664726162) (lf 819750793317302300) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418185) (lf 1130517865209397262) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718383) (lf 1153029266142167052) (lf 17114718383) (lf 17114718383))) (node (node (lf 7896026205551422750854) (lf 783715955963707422) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543159) (lf 7379508369780556333096) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 138003206144036) (lf 1810587) (lf 1810587)) (node (lf 69826975031351) (lf 1062968269248233492) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412526040113556504708) (lf 16107044892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 9371810776238875213870) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 140750642249755) (lf 843843) (lf 843843)) (node (lf 141303419248833) (lf 972891879862042662) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884109) (lf 112163608428616) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107668906121) (lf 1044920334828765192) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792478797) (lf 972878683709046792) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10671480967) (lf 3506553) (lf 10671480967) (lf 10671480967)) (node (lf 103916265447573) (lf 1135017065582231580) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353741) (lf 738675560972320788) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107217) (lf 972867688995258382) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10478164980977407000588) (lf 94568939421740) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288703145) (lf 9298077839840896450600) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820749) (lf 1130511269750145062) (lf 6241820749) (lf 6241820749)) (node (lf 7986815033) (lf 7231952421693516349462) (lf 7986815033) (lf 7986815033))) (node (node (lf 6715398561535624495238) (lf 139648580960286) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17114325175) (lf 8855337974269622157364) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 140751448268880) (lf 7047258181) (lf 7047258181)) (node (lf 3482023) (lf 8707746009480191049784) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (node (lf 131403384971407) (lf 16912449620) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162573) (lf 1130493675819008012) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091597) (lf 140751984984072) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1946329093) (lf 3539327) (lf 1946329093) (lf 1946329093)) (node (lf 65424767508503) (lf 7527091324072197799966) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 1130534358286712852) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 1153051256509267982) (lf 16577896691) (lf 16577896691))) (node (node (lf 1835166) (lf 1008905283517022260) (lf 1835166) (lf 1835166)) (node (lf 1548443) (lf 9297969755648862617644) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 140754334040102) (lf 8523603999) (lf 8523603999)) (node (lf 14020088513050138345532) (lf 8707908120375079010326) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3825541157) (lf 100067101294636) (lf 3825541157) (lf 3825541157)) (node (lf 680003) (lf 9371846814931498893376) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 1071984265065775208) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 972891881875308612) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 8781713142954398154832) (lf 1335431)) (node (lf 1044936279962468516) (lf 139649654702126) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1761415) (lf 1080976068271833164) (lf 1761415) (lf 1761415)) (node (lf 7584161865) (lf 140754334695542) (lf 7584161865) (lf 7584161865))) (node (node (lf 13624500363) (lf 3539297) (lf 13624500363) (lf 13624500363)) (node (lf 1369155862459154472) (lf 900812289282998300) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1958097) (lf 698139315632504846) (lf 1958097) (lf 1958097)) (node (lf 16175194347) (lf 7674584201973245181964) (lf 16175194347) (lf 16175194347))) (node (node (lf 47832447049751) (lf 16912449571) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 774711500521963560) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564376776) (lf 1130534358420930582) (lf 14564376776) (lf 14564376776)) (node (lf 1135041812513980596) (lf 972885281584218132) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 95119098552453) (lf 10603446300) (lf 95119098552453) (lf 95119098552453)) (node (lf 8389107765) (lf 7527082325669036064814) (lf 8389107765) (lf 8389107765)) (node (lf 141302345474265) (lf 118760410406980) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445881521099733975230) (lf 8707908128071660404772) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9463472261) (lf 3506485) (lf 8781713156148537688168) (lf 9463472261)) (node (lf 1417261) (lf 123157516910646) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 738675560167014408) (lf 15638143177) (lf 15638143177)) (node (lf 1080992018976014504) (lf 6125057697579801018376) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 112161729912964) (lf 3342701) (lf 112161729912964) (lf 112161729912964)) (node (lf 64325255864341) (lf 918833285130780700) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513271052884082760) (lf 1130531059349127182) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129856946257) (lf 1044953870201847820) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3825377289) (lf 1080950779504255006) (lf 3825377289) (lf 3825377289)) (node (lf 4362543157) (lf 7379517376979811090472) (lf 4362543157) (lf 4362543157)) (node (lf 1826971) (lf 1130533259848810532) (lf 1826971) (lf 1826971)) (node (lf 140204310323415) (lf 8707908119275567382548) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 56628540203047) (lf 94568603549726) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228309039) (lf 918829987132964910) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 118761215713360) (lf 1990885) (lf 1990885)) (node (lf 9482770506746634698944) (lf 1153035864956862502) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763674252) (lf 131954818023496) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12175328511995280900106) (lf 1071941932593037320) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68726792429613) (lf 972885280778911752) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1543675923) (lf 3375485) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460773) (lf 1135019264605519900) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167571) (lf 828747553519894548) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347177) (lf 1153012773601722382) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1302559) (lf 1135001675037114412) (lf 1302559) (lf 1302559)) (node (lf 105565532881064) (lf 6641611587432091074604) (lf 105565532881064) (lf 105565532881064)) (node (lf 6241755165) (lf 138003206160422) (lf 6241755165) (lf 6241755165)) (node (lf 206716105719864) (lf 1153022669743390742) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 8486322024707295297670) (lf 100066832859176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9371810785588483047582) (lf 8855355988668131672116) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564549) (lf 129756868862060) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 9002947957855609290808) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110512261111943) (lf 3424597) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071961176664260774) (lf 138552827412566) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871749) (lf 882790748511567884) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 1153051256106614792) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29139004465157) (lf 10603749406) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407855654) (lf 9298023791147809767454) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1540295950055694358) (lf 140747891441684) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 16577880243) (lf 7674521155976508391444) (lf 16577880243) (lf 16577880243))) (node (node (lf 1835200) (lf 100066497560630) (lf 1835200) (lf 1835200)) (node (lf 1564827) (lf 9297978762848117375020) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 1130517868027969592) (lf 15101321375) (lf 15101321375)) (node (lf 141304224653533) (lf 1153056754604359702) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 57727112224777) (lf 11543412780) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734412128261) (lf 9298077853035035983936) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986815079) (lf 140753058881640) (lf 7986815079) (lf 7986815079)) (node (lf 3522841) (lf 1062968272469459012) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 729663413244969092) (lf 3326247) (lf 1153052360450097232) (lf 729663413244969092)) (node (lf 1044936279962452104) (lf 112162266251316) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874309) (lf 9371909871923351961676) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 6124958618387998687240) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42333143932939) (lf 3309923) (lf 42333143932939) (lf 42333143932939)) (node (lf 3691421747) (lf 810742494416699420) (lf 3691421747) (lf 3691421747)) (node (lf 1663119) (lf 1130493675953225742) (lf 1663119) (lf 1663119)) (node (lf 132507192058031) (lf 8560036924712169029644) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171532423) (lf 17046683715) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651826838) (lf 6715398561528040243240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761939) (lf 140754333909014) (lf 761939) (lf 761939)) (node (lf 138554908639412) (lf 9076680871163843870740) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 125905424130181) (lf 12080021532) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953559221) (lf 8855256906177794457646) (lf 12953559221) (lf 12953559221)) (node (lf 141302345441489) (lf 1062957274601717828) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304359002337) (lf 1153051257985663012) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 1153052362329145452) (lf 10000375941)) (node (lf 7315234853) (lf 109964048269376) (lf 7315234853) (lf 7315234853)) (node (lf 128107132035269) (lf 828747552714588168) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 1153011673687425032) (lf 16040960235) (lf 16040960235))) (node (node (lf 1215988393071165446) (lf 3285391) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 93091568025198314593337364) (lf 1144014369366392860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432137) (lf 1130534357884059662) (lf 14027432137) (lf 14027432137)) (node (lf 7584211025) (lf 140751985016844) (lf 7584211025) (lf 7584211025))) (node (node (lf 153935386148872) (lf 1144006675268616232) (lf 153935386148872) (lf 153935386148872)) (node (lf 466997) (lf 864783493069537320) (lf 466997) (lf 466997)) (node (lf 2056395) (lf 1130537657895387172) (lf 2056395) (lf 2056395)) (node (lf 1144050111280365782) (lf 1153051256911921172) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 88859811120682653817520134) (lf 105563719991326) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523341871) (lf 9298239972726016966702) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 1062963871671484496) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 1153049059096592422) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 11208302727) (lf 11208302727)) (node (lf 3154468903) (lf 117661435084876) (lf 3154468903) (lf 3154468903)) (node (lf 1925323) (lf 1107970729612066824) (lf 1925323) (lf 1925323)) (node (lf 132507057873101) (lf 8560226073697495678984) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14161191059) (lf 3473789) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1144052852273938460) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 936833944576983060) (lf 16309182611) (lf 16309182611)) (node (lf 9445818464107210014928) (lf 972891878251429902) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 86441664369572064459407374) (lf 900815593925050414) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1007677) (lf 8855220876281263800364) (lf 1007677) (lf 1007677)) (node (lf 16980353229) (lf 1130533259983028262) (lf 16980353229) (lf 16980353229)) (node (lf 1007723) (lf 1153029266813255702) (lf 1007723) (lf 1007723))) (node (node (lf 22542605918217) (lf 11274977320) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744825) (lf 9372080995515052818484) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443580645) (lf 138005085618292) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 1071975470918910008) (lf 3326217) (lf 3326217)))) (node (node (node (lf 900812293645844612) (lf 3424599) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8781505959233624260750) (lf 139653010145376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 118757658820620) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368016167084) (lf 6051198665889813790732) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10000416900) (lf 11678277678) (lf 10000416900) (lf 10000416900)) (node (lf 101717107957927) (lf 9298059819944828796958) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 747682760361295894) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566579) (lf 8560027921910960783380) (lf 8389566579) (lf 8389566579))) (node (node (lf 417827) (lf 105564055699520) (lf 417827) (lf 417827)) (node (lf 2056371) (lf 7527172396562072010796) (lf 2056371) (lf 2056371)) (node (lf 2089183) (lf 1130531062167699512) (lf 2089183) (lf 2089183)) (node (lf 9445872513900345000124) (lf 1153012775078117412) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57728185999369) (lf 138550008840236) (lf 57728185999369) (lf 57728185999369)) (node (lf 125907840344261) (lf 1135012667535818816) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 1130537662727225452) (lf 7986798631) (lf 7986798631)) (node (lf 3490077) (lf 9076861041537218084932) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p36745 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4746216862ca39f0c240ea51cd87d600a41fd51cba36a19f28e4c6ef0ee61c528e3c7fb10094566119838690b7456442d51c5808e4712882c607220947162218408a38709840de51c18b46146a8dfc00b237b005407f4f8d8b463e328ddc5c10d6113fe27f84fb0a8546e613181bca36f19fc8dac5c10e29451621791448b2f165c8d9c51b081a14528a3c5eb228d46c601f916ca16b0bcc85a4e97804e008c74b47dd91121f728d7c05d010146b6307831f80c2106a18ec31d06e60c7a8d5c037230546a62ef8632a25705e489551a780c2182c27e841aa34b1c541538686a16b05ec85a51a38076018404051a190361fb646287eca33f140c20d519d801e002c092519b8016049a85ac5f900b206fa38fc21305cb113c04142e185ca0dac170400780da001a38cc3d3216910fe21f85e10c5904b62968527079e1e5a094c12d002a04a2343c71f0b6e1c62341c6870b6a1a0a8ccc5ef035d465e04780aca32b1bbc8c9c5eb0e2d464608c80e105c60d420ebc3cd07a2075a8c7c3cb062d46362e2801ea3134624802518b8b6616d435848ab909622aa848c5e72121063e0bc802d0486063a8c4d00b0ea23f4a081c0db0205461e31f8684a30b023c06a5183811e02c28c0c7630ec21ed23a3c6ef0e351d0e3a185bd0e8d45fe0c1917d8c22075a8bdc3c5217545e62ad840aa2ef23bc424c36710ae21228bac2f911d620fe466883ea2e718243c88740a2e317bc205516f84a6096c11680aea2db023c057516b829602ba8b4c185045a007a818c2ed037d3f8e81887511fc5459e1518386a2cb1d347ed516386de0e041285161808e03fa8afc1830c1a171a8aec8990fad456e8ad8a290e0e28828adc7090e1a29ba406c075101a456646a87d89053231441451578c3a06f48aac899114521b6444886ca2a7234c41248e591ca239c43951518e9637328a7c22b04e945366c482b319e5452e07c870719e545263838b3090ef233443b5147888a451601e8408a287171c3b286f50a854506221862ca27f180431748d982f242740c947cb91b21f2c4468588a27b0e3c1ed48cb91ba1d543e6c7cd119544ee2a5876a87f30fac1fc51398a5e1504245513782f2063a89ac05d00f91dae3ad876aa25b1d948965133858e0e1a898c3eb0b9e107c1fc512f8fca203a896c6f10a8544ae15985d100620642894c22b012a0352893c0db01fd02de2c183d50f3102ce059800d016d44963b1857b0e761e5a891c145077204340ad51218eba1c943c3511f873619643b748539126225442947818ec60f242ba87a70f2e18241d1855d0f02447631f8106a23715d43b187a722330f243cc511789ea427c40351158abe1e02889c45f0ece15fc353879906ea1922083c7610efe1e0437785e50b8d0406080800f020d02160c0803b0bda0b4c10681ac8107021400580828f83011c20247bf80121f043df51118b161e34887d04f1115443644787f5919a1fd2885c3d30f3544262f08402a20f178c1028630a20b060c183820903a9440e2e8818ea2030f3c3ca50ff8a02106a87ec09504d6035287dc5df0c5d43e61558386a1ef181420d50f585460c62877c16121de0352879cfd3200a43c63a7900ca1df006409350ed81b604aa3cdc7630f3543ae0c08049003d43a62d990e7881612fc20450e58bce120c20150e38bce120c20550e18456094245cc8d31171437e2848542a1bb32fc65e8542a1b717bc024840690bf222442f50d982c2049400c80d4a1af235440650d58dde1d12869c2b106a12056281843108351f263e488148133052c04c50d18ab61164260848aa19b065c00f50bf89324332401d0bf1005433e344827a8fab200c3ea888b0b15433624b827aa1971d8c0eb860d0c221e6a864c18303ad431e0708124a18b036c09250c38d5e4306069827aa17f239c44550bd81a642ee115827aa1730c8c1f450b7a142162a85ac7630afe1abc3cc50b38306184c0eb50b18ab6132c24550af87420fa2856c85d0fcb23143f247ef917e1fba459c8c5116542ae37787149073156c24547d38fa620e2854c55d074e429e3b08780a14b235442d40078c260752000c0070002174c32d83f91166231442e487b91ce21ea851c7fb1119428682b888c91032254440509f8f9a21fa420c881112a210284ec85f1112204a84dc3a120fd426641a88cd0ff91e563b18794a12f216c46a88a4a12b0a2c50450938e120e5c3b650918c7e19fa847c835119a2372846c22b04ed422e301862ca11308ac33c819904a518de2d987408c6b18d42d98636a10f1f4447050858136192c83f48c38c121d023e7c7cf118541a61cc9068a107413c46b5079872a41e2840c185030e0e1a83fc22b04ad41f63b083a90cf61e0a82fc75b20bd41ee3ea883b05f141e63ad85590e121db283bd06107b541d642787fb91b61fea839c19520e30e94128483391b620ca837c4d709d141b626b84f4a0d70b0c83250698ab2194c3b7506785464192567c391071e2b3a832c22b074a0e1a831c1430ab20542830d057109d417e2ac876ca0bb17ac204505b90162266469881690ab1f4c42a47bd8f7a22642d8505981b6007a82bc8db11b14156426905391ce200a828c8ed10132254404504f91ce2392826c3a504a51ffe47288e710991f463e887fe8b1f050c2a6838f02a116362c7851d0b19412e32483810a85) (ReplayFast.packedGroup 6 0x4a6e881846d251d42b62e98089005e090405190ad07f14a662fc81e721954a5e2c28170a52b18042ee86cb0c5d4a4e030807aa52311ac898528fa4a612da946c45909114a2e1e78386a51316140b752878aba1dea180c301025507ae02c81eaa50b173c363861d114622648b852838dde46ba940c6f509c149fe2ad8488a20700bc881527d87860fa41b58316a4f71acc25b52798bae0fea93bc7eb018149d62e788d2a4e716041e68168a4e309840de526f8416020a004c009018149b601e926b8bc2101a934c2a305b9432e13090caa4cf085c04152658c0618ca931c03d24c3018403e525f8952024e22c8093015d4976368862ca4b7082c02f807ea4b30aa40735093a1263e040f38f78a4af16a41fc40098fda002292ac4590915494e423885ca4a31b1c5a2524f8bce48c2926c06121ed488e15680e6a417160c0b451e788ba02628e1c46d07f1469e84b9164a34345942e78033114a42941fd519188c212a28b8c05704c217e40de51658b9e18728abc60b0835450602b8261037a46840624f998d8e1afc7cc51218b46146288fc5dd0c59440e2369130a1df179c2034f978d8e1b147cb50d98bc21022865c0c1234206f2849c1fb03c63df2834c60d03a5412e309841a91cf036c8c848db8a9a162246ac03f234d234e2fc9156919b172c8f348c5809245c245fc06321b122b603190ee9143060c865489f8ece412a44ec04f2445225635c920a9127014c8e148898e964592442c1792205220e3ad911e8f031e0488d48718ad64482435c5e1228105460a1815082bb05140ae47718eb61dc20c9c179032506360bc818c832305e40c841538286054a0aac14302a905360a1814c829f050c0a743fd87d60ff20afc14502bd056e0a2815a82b305140ac41c182f607020dcc17b037106f60bd81bc837705ec0dd47898eba1e223c7c75d0f1d1e2e3ae878a8f0f1d743c348658eb641a242bc75b21251db63ad876c8edf1d6c3b7478d8eba1e32400c85710011fde42b87f69097225444942a190960a823e3c84b0f8d20ae425882a8fbf212c3ef47c591121f123f3c8890fcd20d646688348c7b236c31e482d91b620b2411c8db1045149647385249077239c41d4821917e2082423c8c510d51f0e46a87c28fc723543f147bb91a61eea31ec8ad0c7916c645085b0908b227c2d8482f913a16c2292c8830a4920b6442852489b321c426c445790ca115a1b3c84706cd208e4228366854320bc1504821905a0a82114c82304511f0e410822880131f0c00447bb8f7600223e2c7c500111f1e3e38008a36f1dcc2f291b6a497170433f41d78306075a8ccc1812331063e2ea818ea22b1d8488a512b83ea44aa88cc763223120560358814a20f181c88350fd80ca43f2073c14901cd1bee3b286fa846b061411a47938ec61e4a3cbc7630f2d1e663b1879883a7060c0e941d1830607420d7c181035d06b60c081ac835306040d441ab830206aa0e7c183039d19263b386488eff1d843bf477d8ec21df23bdc7610ef50abe0c382ae834f06040d34169828e05a23c1c7610f05417e1ce905ea43315fc90c52138c1e484a882c069220944961e79124816f1d8c05b50b380da42ca83ec55f20f9492623f8406a48f0dec1ba8318a48b16ac3495243840e001a86ac50d0c1e0c2c86a425b8562040212ac25506da096a920c52b095148fe35286e2a47b00f42178080849f093c1c351a781fa0064056515783ce455a2cbc43900c2182c8d3841b09f212742cb8542a477081c0415239887214048d652378c7e19f290bc1d900f547762f391dca0cf0f2c833481f9096207a8f3c1fb242d07ae0f591e6a46b1174247523385fe0e1a918c459091d489602d807ca35f1824912515782f6098c35e9156a2ab455430e4445807a11148d7522f86120d528e7c183239d21d646d8874a45b184418490d4a45744b42a1922981c61382913c17b04d206f21fdc3eb07f506fe0bd81bea3cf05ec2fc91e6a44b1e4439f517d80d2060c18a917ca39317948e451b9800601d2003c183000d3e36065801e910f05ec8dc487f89e2149443f88cd110d3e2e7c68f8a800f0c1c00352238bf2470a910c0930a85487e2e785f5243b1af430e51cf8c22473a7c6cf8d236522ae3ef88ab0c39486e45587dea4331abc88552178d8618728cfc06b233d48562528542a42701ac286841aa223159c888521182ae483e1ec816c91632354458520d88b2150a3f4c8d30fd122f646288bca41709042e9847123c5482640b8296a2a705ec8a9520780720202902c6931183207c42588c0a40705840935201807a01f2421c8e710860d9a8e8c60523a1470e0bd81e5238547fe2b985a6a3fb1bbc39f51fb8bba18fc3658680a3f3138c59851f78306001a8fac03900f947ce8d080c0a3e300e403d51ef8c5e171c119869904f547b601b807aa2a706f414c8817a2a6205a8f5c03700f947a6303820b088e474a8f3c2eb037d477602191dc859f0d3c0b642c5859e0b141c351e588b212a2818c17b2061478e31d865aa33f18148cf51e18b32146a8cfc437233d477e2ee8043085a47762438406a3a317848e851db8af2150a2c8c5910a3143fe301843721fd476601f80ae86271bcc1c3430f861e0c4c1c351d7885a18c244dc8d5113616c20eac18303a94756302842d23a7178431951c58bc24712818c5ff2061)) (q (ReplayFast.packedGroup 6 0x144029804f1ee63f0c77687e120724b1481e8161230a126437186bd13ca295c20692b8a5774cc4962824900ea39d22d5d331258a092473a92bb1dda013c03a92bb1dda40f43f090390bea4b143eb87dd117222a435e85ab0c394aee020808f266240f43f090390932406435d80670bea4b141248e750dc6279452b840d20564b0c45487dd00ea01440298f7325763f0a99ac26909254cc61248e75004e00a47ce8fff0bde4c2c81e87e12072406435d86e3265f295c993c42b20554c2e2149248a60f0b4407e52fd808e4172924c04324911f861248e750fc2014497e47e18fc24c2a46ac23d052d1f863f084992032092473a9307264e2352983c2491cea108499748d5a07a1f8424c90190d7e019c96282491cea01d43ec87d70fb6429444c8829108e221c7e18183260e3b04047803f11aa007c06d8f72a60f4c1c02280471f3a4c5c7ff5307a60e12da96bc20525ad4c1e231846d1ffe178497b48d5821240f496288871f86060c3f0849920321afc0338605011e00fc46a90c903a6007c10282a904120c6c1b4837504a612dc23180b4a42b127c90a48878bfa221a46ac03f207a1f8424c90190d7e4b1412e8297046e465a3f0d03d049239d4776804f04ca4c7c7f487e111321fa49918fc30c0e0824060808701123b0403691f703a60c1413d822b11aa00fc05648d59dda4c7c7f482491cea40f43f0889926463f0c88293068fc34c7c7f4932d049239d402792c50fae1f84405807511aa3b04044930b11aa3b0420e82491cea4cc47ff8421203240ac999c5a10a354cc699685e1008e4cac2038f9d08c608f405148d5a65a4bfc79e803f26563e7446a932fa64a3ffa46ad2ff1e7a176c0c89137056208dc46a532d849239d40108027004a3e7479e932b841e178c994c2d103594c9e01480251ffe3cf4992d1c520554c8e2fe8892a6330ad498c53218bbe18b298fc2491cea04d497e531d88c64c6e2ed83f8a61317f40119308a63317640c853178bb6470a98ac3c302d94c4e22d8648a6230a8c18d530f80864362986c605085a46a2985d2ff1e794c2613492fb80ea45740de52c5a58a4bec81c82491cea07940fc81f11f863fa47ce9105008a4c1e2cb8f72a60b112431a53038c0a4c0621b8632a5ff092473a813125fb3dcc8cf902aa5f709240fe8e74a5ef10b420352df8c26074a962c2491cea4b140f88f9ca58b092473a92df1fd24b140f28fc2a5bf09240fc8e74a58b07641248e7503fa40e42f19105035a3dcc168859782623cf2124d02b0492018421c91ea888b11fc2024249888a07642cb8fe9040e3f0c1248f7300b2084c81c85f9041a3e74760802d047a2214405889924e23bb496281bca3d310e40404445810610e481542499d8240ac8f484451ffe4b7c20e844b089e40641249038a5d3211c25b52df9d8247a4041525b895611b42468b14a3d3165c7f481d9041a084c1038f9d20723f0c2e8823d25f2202c4078899105245c4776849920321b1c96282968b2f40ac8f492fb0b2e467c7b945978212165c76091e9064608441058f9d04aa3f0c18e823d05d627ba2cbd02b23d2113c01b91351ee6165c7ff91c525bd165e8f4803725f608447ce80350bb640ac227925b1f864ba42cb92f51032435c89b92f7032208dc79e82b111a94ba68f48e031c0207bc0f18f9d25d23f0a97dd02b05ca47a2979c5a10a314b7e0998f3ca3d340e4822902b23d240642cf844b0a35425e1fc90970c3947e602b92f2a3d340ac21c81fb20561d4482091471ffe165c20f86c7234e3b048f48fc300be47aa8f4c1fb20561d4482091471ffe165c20f86c7234e3b0401b9285244a3bb22cbd02b1c0638048f490390bea41142cb903ca3d317cc815844f23d207640f786330bc63e728f4d02b25be47a47e185fd207a467c2538f731dda01641758261037147a6815844f0be60c8c7018e0100be47a410592e91ffe481c8d48f9d1e7a0b8482082b323f14b7e815844f0b52380c70088191036435c3f692df1f86017c8f4820b25d23ffc9038f9d25ee3cf296fd02b089e17f481e8061233e129c7b98eed00b2098406091eb25bd4be6016823d226d4bde01982b303214bd602c82eb037d4bce04490caa5e3017c8fa52ef8bda06b2976c2a307960c6a975c3a520fd4ba6108803b00be4b5a973c5e303554b9686b88a50c394b8e43087c903214b8602b82610bf2454a965c6c70d7a4b2c80c52df81123b0296ec47f20314976300925ca58b098c96252db807601f296cc03b04a94b5e30385e325ab07540e981ad20ce06aa969c10b0f754b461418a0ea59f17bc0d552cd8876020a965c49720794b2686b8190a58f00d42e8861d114a429486b83f9226e118c11b91aaa58b129c81e52858bf24a12961c41d085610c47ff90190d764592960c30721664ae48fb44938bf207b40de448d891a14ac24952bf8ce61b8a95dc1830c264ae495d90c8a57b09cc30690c8a0d309cc83452bb803e046406a52b98386034c09451a7a34e440a95bc3cd06354ad626f86f701cd0926236910310ba211c36384b6812309243218090a5670f0c1f452b18b1220b444645ab8b564a8a957c5e7255b121c20552ab85460b6a954c61103a54a9e11985c6a54b14c429c84a8818b075c95040c3818a001406152a384ca1a4a950c58102d14a7e3238091812208d294ec39f0205) (q (ReplayFast.packedGroup 6 0x429c3cb87990cca4dd298fc56d07821c9498f9348a6bb0ea49ae538b832a0b6a9c4c68d0f194e1e299848ea70b179c20447d38fa621e29c1c56f267d4bfe2a8875525fe1db29c0c539091d4dfe2ae877ea6fb0a7c847537b83620bda847c397211e1db29bcc83f100d4d762ae935ca6ef18340e853758c12041a9b9d04f0f194dc64008878a6bb1ea49ae536f8e4a1e2a9b6c25126d717a40d653698ee6094a9b3c19505b94d9620a85c6a6c71bf416f536180ca007a834c5b720d14d7e383870917994d7633890a6a6b7212c2c3535987821e2c828815ca6af182439f53558136192c12b535381e20542847d08f057d4d46171934f86f6094a9a6c37504a54d2e2a887070ed94d26383905ea68f1f3447553458e5e1e2a9a1c11105f14cfe1dd933d8e4e1e2a995c3930a9e0284992c0f902a94c7e841878aa5ff1f3446e52dd910223b2965c5ed03514af646e87cd0eb149e63fd87f2a49b0944117867ca3af011c87750698b8219f282cc1090e420c6a820c1c304e940e62ed92f8a05710ec92650198bc2475a7ffc06320b13f0e2d481bc9f3b1f841c34f3d80ca4af2222c027101a1dd20f4c1e9094e1112776c5f90ba239d6363861c8b6b1804368862e88f715d43cb447989c649e212dc5ef087a4922124c06520d107a61248e7508f23f0c79e825b03be07a40228f9c84b711ec1248e751dda013c2da8fff005201d43eb889908f23f0c12d92709ee70ac40c8425b9ee611ec1248e751dda013c2da8fff005201d43ec90d71e7a11e47e185a90bf240e4996825b1f393fa62e0871a9ee73fa423d82491cea3bb402785b51ffe00a403a87d921ae3cf47b980451f3a176c12d4f73849239d479e8135224e3dca23dc5b51ffe11141248e75084211ea760c1130f7d16d679e84791f86092473a8eed009e011c2da8ec103d240ac8e2903920323e74013904100ea107421292dd0f8141063eb88991139406679e8047205617bc25141e99e7a11e47e182491cea077c0f481ed1f3a3fa499590388b6b406481c8f3d008e4b2c82e90410b9a11e47e182491cea07b47768023009e111420485ef1f3a4bfc3ec85b500e94bfe1248e750046435c12d52cb883a11e47e182491cea3bb480c90390bf207b495d87d71132224a80cd3251e7b3cf497f903908f23f0c1248e7503da0094776804f088a45c440e87dd00ea04c42128f732056406430588148b2f1b4c21f4479849239d49659039263e3fa48828f730b2e4b2c81c931f1fd2092473a932d1f3a07c423c532d808a4caa23cd2cb20724c7c7f48209265a11e41248e751dda013c99e88130fba01d420e8634a67b111423c92cb20724c7c7f4933d20821764996825b84b6064298fd2cb263e40e299ec5df041244fa99dc3870de60aba997c5ef00924b52993c069060e075216cc0450bda0b640d652cb888a125c9a182491cea3bb402781fd25963ffc014807520321b1c3ed8847097616148d9902a90ff159426b887ea5974d0c23c92cb265d4b162158a56a08b010c20244a38856102223cc2491cea3bb402792c52676128c8228ec1008611e48158e0388561012242c5eb081511e68228ec1094611e4242932700da380c700933d2095411622293430946076435982491cea008c03a933f0fb6118c42390450daa12dc80c5343888a09242da8e74a67f092473a802303b201d43ec90d70eea3e7499390da8eeb174497c44a383b2092473a8fff084600a42e780750fb21f6c85290d7108e0fec1fc8463088a411436a90191ffe173c1248e7508461854700933f1f3a08047f48751208217b435984a30d2e127425d915f0b0a44b43ba8560a67f111436a82491cea3ffc01481d903220ac438690410d0e1dd43d4933f268346cc228533f80da11147018e012096127499ec5ab20554cee22290390da2411299cc23d13a14b1622286a525894cde4148296a58b1114306806d03a540f611a83868fc3191c11a45b5884a11ee24b901888e717042da871a888b40f496287e120721114760847308f63e74998c5d10bea1af497292f8a577008c027807488f740f43f090390d7a40ac23d87dd115211cc81e87e1207217d496291650c3a3ffc2e4804925754b0e02988868a270804003447b88f63dcc23984451d8240f43f090390bea4b141248e750a260134029804f1f863bb424c90190d76469c7ff902b2573140c215904a8a2711cc1248e75088a3b0401192c500e911ee23982491cea11147608023258a014403a847b1f3a092473a805108e61114760903d0fc240e42fa92c50fb21f7485288a92572406428991030b923ffc024902b25774b0c20452b9a57240aa8f9c5ef23e54ae63ee88a908f63e743f09039207a1af4239903d0fc240e42fa92c50c3a45942e48fff087a47ce0248408915722a43ee80748a27008c2fa86bb115601d223dc7e1207217441248e7500a211cc2228ec100464b1403a87d921ae4be2239c47b08e63dca23dc4451d821f8481c82491cea109480c902b207a205430984991f863bb40298269011247cc99a4473883a1f8481c82491cea109480c902b08463ffc7018e0102623cf42d087c10a2611cc23d85ab89fa13e42a144458fc240e41248e750b561074212842320323ffc0218444a43b118c1fc45ab8fc240e42d58f9d0ba240f42fa92c525724aec3ee88a924394ae61248e75009a) (ReplayFast.packedGroup 6 0x181c62746eb8d220a541b7838104ae50249fe8ae50d72500c0a58147031e203c41494330dd6035461546eb8d220dbc1c0825728124ff4572863b28061ae42ea818f101e22cc32d846f105250cc44a88130296051c14b829b04c61baca1a817928065024010836f0702095c023894519be184c0e98b5b1552027c4aa841d085a4cc46dd495592aa2aa45c080eb00e21f125adccdf0dc608245abc1371ae925160a5814701aa0f640a381730b4a3322375c14b028e03546504691852a0dbc1c0825728124ff457294030a5e14dc2a0853d113e00846368c270baa07c489b880b11322d6c34892c318e11a4631d86b918da175401081f1226e435c452880b02f200441b7837d286e320c3038209219231d43488c7707d625143de86eb0b8e177c3138c8f05ba0ad45b649458bf6324c87f8c7e8d2331d4636817900220dbc1be80470bc231a416d85c705661bac4a28b570f7a17ec3488c930e662dc2a1bc5f50c3a108c63b8c7f008e4ae4a11cc69283b04c46354b5b86de0e0412b814b028e5074585429586de0e0412b940927fa2b94a018b5b18da0a540ec81f303b6320ca108c70852b175435c8021028e44dc40788292816319c132920f05292d6e2978541281200f4248836f0702095c9fe8ae50d72500c0a5814728462d6c0c7880f116620a444a9433286b0354654543384ca0a5a5adc03d0296051c694847116b6099406a8c9ca84700f4a11942b1a51508e0ec803d03e6076c4fa84711b3650846a64ae5a80615042978c8b1a722b94a198c57007a12446d18471162a07cc0ed9422a8672b94a18c1f113a150962388b1495cb175464585410a5e07640c7880f10261f9442f8ae5007a011c62b8ced284a123c6e1942f88de27d2a12c149028e04dc0988d851bb634542d08125069a05c2572cc8b0042150429781470922368c2388b5b15462b941fc83fd284a315c01c80f319d950962a085370a5e14f421080a31b8602ec24c90dca7fb50241b7838104ae15040a4852f029643ac01d804509224ff46d18c8b18ae33b42388241154650940cd942d81e22d9aa12cb1503ca07f4a11cd611bde508630381d2a7fb14bc2a0814b029243ac248940900760dbc1c082570c761ae4a119425184e508463881d30be6181c64181fd27f950860f29420a84b0904a12942b88e227d2a12c241188650946a681d30c0e366c0fe89d0a84b098c0f28b0aa8471ae4022803b02960524875802103b2066ca118241284a310c66d942b1a9a205e13185fd00a60a5c40b81bca857052c0a490eb040204dc6b8542986ee0df420e84251b26365c859904b0c262054a13c5010635509612084710ba622545ad8aa316ce22d4131885f07f20ff407c8cd3185e08142118ce4a847076435c863b0076309ca108c71040a320c2fa93fca843098c2fe8053240a06f2a04d41928120dbc1c0825702920ddc0a59421280e09daa10d403280a502c0a4814b280e506aa0ec26501aa319aa01d41d2806321aa0ec23d048234d2a0dd41b04ca09846b0541b8a8214dc297853d1942098c86e540b8296051c06a5409a8320ddc1b7838104ae50242538275281605240a5941d2836007aa0fcd4d04c232a2a0ecc7118ce31b4130823f2809506e1b7838104ae502c12088faa83305240a59414a82f457403a54158302007aa09c3b307b55046a08846f08d631daa08cc7b08e2364aa07d40f03b607c461d540f9a42079461b540da81a07cc0f38d20a81b34c40ed8d58a8170dbc1c082570292052c00f8c87030234d411e88faa81305240a594078306007a972c1f325ca2212a02c1490296250400f5403847e31b29ffc1830292052c9ff81fd184e500601d801ea7ff052c0a485f50306007c9fec14b029243ac63b803b008a309c63484232342138c64785ed026e31d410081a8a65f184c036932e83530b4c0d453fb8142054a9fcc65f0cd6171a9fbc83f10a119163b386450a854fd62a69352a7e713342008450a7e3046c08f801ea7df159c3ae81430a9a20b29f6c23104f54fae334865d0b8d4fa638887130b8d4f9e2b3933d221e16229f2c5bd0b661c6a99ec3bb26794f8e8518588a7c314e4299850e9007200c2c453df898647929eec421083e39ca9edcff31cb610947fe53d9838609e29ebc5b30b761a14371427d8d5e09e613e837504f1220e2a490b711054f560e1831ca7a71e8c9e4c6a327914f4619c832f178d4f3e0e193cda48e09da9e5c72520d94f261e9879897c31c9c5f053c78e121c3460653b18aba4ec29e2c54b10ad039e26e80e6a7870e8c85353c18a52143a9dfc065039d4ef6909904b06314e769ce88dca7771a349dcc3c10ade1e329dbc39303160cf416053b588c202629d9c5e903554d8e07493629fd31eb43bf90a70bca3fa434053b18f5a429a8ddc5bd23754ebe2aa876ea2ef1d74393829f22ee1e2a0e2c1c503960d4a3c7c8cb20bd057e3c7905102bd4eb605c90cea75715fc88c53a98bd206a23b8c771210e05529d3c68d0f114e962a38586a67b159c99e47718cb215543b853a38aaa220a15ec36504720af29d0c7070ea94e7e29184e8a73b21dc274539b8396463a9ccc7c510894e5e33686610b8d4dbe2b5936ea72b0ed43c553938c7e179433e539191c64d221cbc3970e1e1db29c7d2dd09e9239626b872509d223943c5538d8aba0ea42ba879f079e)))) (q (q (ReplayFast.packedGroup 6 0x12646fd8cb919af022413280c096b700f40238c5319d2375c0988d11155305240a38503024d10fe8cf8d10832712646df40058856375a000d40906de0e0412b8001000a10fc554852f007a00e42a08491032609045ad8471170e33840798aa296b700f46cb4aa9887e001462546d38112028a21fc36f0702095ca048001000a064c12085410a5e1b4c21f848f285e311a369c1930a8214bc01e84910da622de0a385968da700f4120941113e9165e2d0816e889b2a8c0798b86852b2a8c01c803b06de0df410982db2859064e010854106de14bc1be8c27007a00ec01c849118ee500c63681931906180414a844d282231fc22791a9042631d416d833f16cd1136300844d0da64c8214acc6918da31dc1b7837d116d064e0f988851026217c948849718f500160008005281200840a4814b092e31ec362819321d631dca0885d3084206a694783f88327001463d86c5281200840a3940318da17540f88193101e20a4907829a8327500c89b8c6c800b000424b800504820004a04836f0702095c2a0852f091e0a5423794111b7601240fe8f8b02f21dd440584a7195a013c0d44005800250240c9843f0a8214bc24781f10baa4be440787e5101605e4120802106de0e0412b8005035300844fa899b11fa11bca08809f008e1eec0758cde800b001402780a308de06a221fc49700010a56120836f0702095c2a0852f091e27d20d4c4a71959064e000824128120dbc1c082570a820524297814b032606a414a90eb008a066c1078491087e11c46b8813719b510fe5b3843f067e335a21fc0f115450a56120802106de0e0412b852f1a42014c14a87831a7a165c30085410a5e2aa43698b5b087e12425adcb8d0e0e2e1a554c5410a5e123c7c586c517161b446a2429583b209042ef8597052a1804369843f0c5a34a420e85d3128b0fe42dac85b00e9165e300847108de34a42cb8f8a8353064c120806f06de0e0412b81a9281e27420d4c241000250241b7838104ae15040a4852f029643ac02285e3092216d44a281a90f062aa40f28d4d19a6359423884e3170d2aa658a8b1b282219443698b18928b09046a48d7103ca50922dac24103f216d20c9c24100020dbc1c082570a820524297814b032607e44a28aa921d6178c24885b5962a16d42388db0928b08145548193832608141048d24832700043008241281200441b7838104ae0ddc12481d3128a178c0c985c123dd255623890ac928b0a5436993051a590a561b7838104ae1504297848f285e3e2a0c9c2490c0205240a590eb0bc6457c0c98ca51ae211c4856841d0c65064e1be853d239e2d6a000d40900220dbc1c082570a8214dc1bb852f0a7a227c14a8277000207640c981f103fa07e44a2837d0a7a31b46418c750bc6181c8e7930c928b14bc2a0940907020ddc14a82770002064c0f88945092209ec1b7825712aa09044fa48b5916a217c1fc530d8b8e2d6e0d486fa928b01243754193800207641c08377052a09dc29785370a8214f444f940900220df40c9894507e22b940f981ef189e30fc30385e1239e171c98686fa928b064c613824106de0e0412b85410a5e1244a158c428327502401e8001128a064c57281f303de366c6b8871f1b2d064e1c08377052a502401d94030a5e150401e84910072000413b825d00420dbc12b8193285631b20c9c6b903b20dbc1be81f303de064c2389411190631a42268607235222de64782e309c60ae45b441938ba618ec551865b115e22d445b88b910be1f2434983fd032617cc2fd80f903aa335c1848cf4928b315c5ad81f303de37bc6c2871f1bb500061c0829504ba50241b78257000225125adcc57007634e24a2c021128a1ae45ad8c27007a00ec63b940318da174c14b91372587435c4134b5b8d72090414b88271162435c44a818f15cb2b94024803d186d2b96621803b1a5125162a0852f1916315c120803d092250ac6d1400187020ddc14a827704f60974a0480210002500c4a285d5226e203c41482970d721b14664400187020ddc14a827704f650241b782570a820524297814b21d61244022814b029243ac12e8021028e000457286b925862d6c1208297104e22c444a8cdb026204dc9ffcd031ae24ff6183919ca5871ae40a5814921d601d43ec87db214a20a414b824118ee31a42e9847907f231fc647941127fe320c1028607089246a2572cc8b1b4609042388b150336070c1008b6716e60ca46c24001829605248758ae500a2052c0a490eb028e4b0c000812700a2000428993fd0a0604dc67040018d7218ec63580011a054ff635c863b18ea35c4000c24108e20002961c05119da345409b85131b092b960028b5b15ca368c2108cc98932370a5adcc770842126463d4ae58d72090414b88270fc6028c4aac49928212516a018c6d1a721ae414b88271162225469486eb808e333c348c149028e04dc0988d2519f60c1c0924295a8120dbc1c0825727fa500c57286b9052a1bac61b89450d22205c6904691a7fa0a5437589450d2230dc1b7838104ae5024572940313a2184c864895504123494554c1351a5a467c67d4955804230dc10f8d31060e33ec028895500ea108c0988d29008e333a4aac5cb0d7218ec3ec87db116220a432d943308de327424c8f8a928b30dc0ec940f03fa074c3038d308dd70a549fe86eb03b2503c0f881f303a6) (ReplayFast.packedGroup 6 0x5240a5801e9a2b416c0de47e5804e008c636477583e240e2375c4a719691b4e0ec862e88cb1804316414188ca125c0008465028210740a4814b10fe179c87586eb184e30dc11e802d03e61dd440787e5094e30ac3698acb88c6100a375c36f0702052c0a4814110fe43ac1288465083a051c0fe84251b6e31ec74b8f8b02f208f43ba84a722ae202c656850311fa26dc044804f25a6341a232c1410292052c23286eb21d621fe43f8423084a364a43fcc47083e310a375c4650282051c3758c2718ae30dc35e823d03e61dd44078c4b10520a6c1ec81710b46318a375c149029607f421184251b2636dc63d8dc31f161af411e8775101e20a414b82631aa2060c95c801f1a0e011c0988cde88cb050420e800108ca21fc21186eb18fe31dc23e91d728591bae56586eb1b452b2e24c81fd0dd61af46948ca9047a1dd4961943290ff11946138c57186e1af411e81f30eea203c4149433093230aa375c5e7231911960a0838106ee11946138c570d7a1264615827b04ca1bac0ec81e725be30ea375ca13029605240c0801f0986274c4ce8a0b032e1b3e05089ea88cb052c0a490eb07020ddc0fe842318ee368c2fa849904f632a4044804f04ca432c4e98d4d040250a20a0c87f261a050423286eb0296052487581810d9e007c02281fd07020ddc24c90bf15961f5c3ee88991152323c2188d15197a22746b08613102a32c268ac6bd243e2ecc1328ca8996333b40988d14991f376c90f8d96984b013c0288cb1102a3262565c023257601d44c2ccb100a22aa464c487f892e0502232c141261a07f43758465289234b2375cc7f03fa119624b942482831b3c98681fd02821bac6128c7f18f61b1ca1a8c6d0ba2009ca1587d90fb61f748528847115218742fa85f719164c142809157085631dc25d84b707f6151c232887f14e91bae2a0852f0296052437590eb091600042f48181261a008c36781fd003e261431f86810cfa065c56594370fb24294a1d89e50d8e364c6e784790ee6371a565c6151b6e114492849858a8214bc0a581490dd643ac245930d0d9e18544c286c71596365c228846d18152b2e98686eb130a1b1ca234985829605248758db71b86364c35e943e8dd74c34375943928911bae98686cf03fa18540a4814b1a5a3e2c3638acb1a7217d48d38d29085626145a2801f0dd60862565cf8b0d8e34b498686cf03fa50dc3ec90a522064b1469446cfa61a00043678c8f0c2a15040a4852f029650f46db94491a5a0604875801f1b2e122c228804508da2b2c670544983fa1114998804f1bb6129c658543d80024c343678c8f0c2a051ca1c943d0dce51242d18aa902e233ec1f381351a4951263678001261a323ca1e86b3288f05240a5818121d6007c022943f288b336ca21caa90262340aa20c5c10d0950fe0fe943f114a4294a1d910302622aa4683543fa43e4a6c6e1543d8d6650e401181fd0292052c31f86cd0c1650dc3ec87dd214a22a46a281810bd243aca1d85c71b62440c8b284790bee371c3778dcaa87705240a5818121d6007c0228cdf2206336aa1bc023257601d40288aa9286d50e60fe84452662013c0288aa91a2a50de2538c98991f1acc0fe8c7f18f650d463685d1004e50ac3ec87dd214a435c45481911dda31c40c18c8f0c3a31dc2fa85f70856322c982850122ad323e35981fd056231b401385d106de14bc1fd921f22ca1c3464585f30bee323c31f86cd260a041c343542b80ea0144a1554358292052c0c0801f008a50b6634813128572aa463546cf80021b3c359930d03fa05240a5942b18fe376c2fa93311a5a43ac6cb916511521f7495d8499196150ae00086cf284b1264218838106de0ddc1be827b13b62824a0d86132192412c40a8501063608041a68251147e504614189f2a61b312c45b930ca8130994504530da812315c35e930d1886309c94d8c46a813000463186cd261a310c61385410a5e125c623848b0d8e11b4531540383e61dd2986cc2700020e040a4836f029643ac1288c37047a07cc9988c570c7e4c343668c62a45b1404916530d8bce05240a5868108fa311c3638b8112a6100400f530583fa324c6a084452662013c70584a71989496e31f915ea3df179c6df518d88fa100a856c149029646326fdc5e7087a36fe23e840695972b2c0798c089a9316ec3424d358f9216c2224c5dd0db211243164b5b8bba2cae365862c887f0bb45954295888618ca038c46d13e90006000836f0702095ca048b5b1b3e01c4629803b007233a4a01852f0a8212446438295092e36fc236844c852b0004a04807118a600ec69a940316b6367c64380211bf6352481c843f101e20a414a8deb083e1af46df9433093232e214ac001281201c4629803b1a6a0dbc1c0825716b6367c6438d492072203c3f28021280600e46748dfb087e0ddc14a8dbf093242fc65c82650da60fcc5ae42958a5e1504248846d052a496a6a4c1d903e64b346f5443fa072204c42f8dd7262e064e45b8dbe80e30004a048b5b1b3e321c01080711a6a011421f8deb03fa108c6a484a71bf61af42fa91a703253526000940916b6367c0108c8700e234d4022843f1bd6108c0fe8cb925761f643ee90a51152440c6df921f092e37ea21fcce9026210fc6eb407183e240e4409885f0fba202c3f4807125764c5c0c98cb880e310840388dbf092e)) (q (ReplayFast.packedGroup 6 0x335c2a0852f153a122c3698209000e4c0c8e78db71b2e14dc29e850f06ee1e6c63f8de108da297c3928a668da700042ee86390c261b4c20e8ae5153a1b4c66b8c631b6210846e746eb9b2e10846db46d380021bac21b86d30dae3792369c6eb086e31fc375843719ae36dc66b86eb086e15042978a9d091618e43098d97000217741c0836f08da376c36986bf169a08141288d2d047a2e2a550c2510d051bae2a08cd70a5e2a7424580011542309c6238c5718861afc23686eb18152a8666b8537028e18e4000836f06ee14bc5508205220e47dc36b8acb1a4b169c9284aa199ae15042978a9d09160e041b782511542467c63f8d2d047a2dfc6cb846d1b6d2a864f98aa118d731ac09a8c74954308f45504cfb8ade4d62550cd25026a33ea54eccd7000218e41b78381029605248758251153a060c00f8047154231a463f919f28392a860a581490306007c0238aa119be36dc658d19f0262341a550c14b0292060c00f8047154242cc96f8b5984122b2c6708b57826e35e2565c37706fa43fc8cf831a95432b2c216814b0292060c00f804721d6177430986bf154208f46a28ae58dae18b2550c5dd13fa1b5c55089d103e20a546964aa186de0ddc1be820903860b6c1f489ef13da27c41928d8e953b052c0a48183003e011c87583f10c26309c6238c5715ca1afc11e8a9d0dd6406254ecc2f06de0df41048c3f05b60acc5b686eb8dae318a31cccd7070205241bb814b0dd618e46138c4718762a74550827718ae098c2fe86bf16ae43ac61b802d047a0a5c413882521ae22e4922913696af30ec6238c270a820ddc297837d0916310c2368c4b21fe467c62f832118660bcc5ce4aa196b2107466b86eb0c0a2a845ab913896b3335c31c86eb0c0a15040a4852f02962d6465890eb09162a8421b8c4a996300043758b590d9618fc66b85dd0a820e041b7852f04a2224c245868096b32a7431c8c3b19ae311c61386eb070205241b78377029609dc62b82630d7e32c4875842d04a230dc11e8b589963311c61385410a5e122c621846d16462ec43158bba953b18e437580010bba07644a4d303189518e600086eb0bba18e40ec81e52606355231cccd70dd600042ee8541070205241b7852f029618e4638805312922a74245930d00ea1f5c44c888724f6322a54ec9490c7231c40298149029643ac5ab87e5191601d48ae8886929318e466b8c7b0dd6108463b8c7f238a467ca1146398dd618144a48639153a35548e2919f19a604c467f4a9d92921bac302863916ae00042ee8a9d15952d5e375889300012b2e6ed91c5233e32c254ec05306de0e040a5814921d6094420e802319ae0ddc0a3868904c617f444382771032206c86b8847153a1afc8a983d902e2161456584b8953b052c0a490eb1f1608f40c68a9d280a03c40238cde8c73107466b80010a8214bc2458aa1267250540298263110e206440d90d7105218e446a84210eea3e2a46acd931a521afc46a463980a6221c40d88bd105217f4131841d0bba05241b7852f0296060400f804528561acc36b8693052e18e411b86850efe46a41078b57084236c25abcb5719bd50ae20e911ea82b35442108d4ca673370c2108da2954300042ee838102920dbc0a5863f0d961a043188251032e50524a4ccd70dd600042ee8541070205241b7852f029625242458aa124f718fc365868104a2060400f819725292a8601186050292052c5508181003e011499c805300ea1f643eb87db214a226442388871b86368c676846d08f2381c6ed843724f64c8299ccaa1029605240c0801f008a4c5e669813119fe467c6aa4aa180462a846a88d4d1a4240e48c6d09d262d2a86011805300ea1f643eb90d71132221c69c90391b45252666b86eb0c0a00041c0814906de052c875842d04a2224c4a48053154125260a5814921d617744a48aa19aa2358469086bf047a2e0436b8d6c9293008c03a87db108e1f5c44c87d921ae052c0a490eb02f6221c69c823d031a252c4a48aa1003e011c676862d01da1acc3df809f096e370a449c6cb23a11bae66b8141070205241b7814b1906313c6dd8d5903ca1bac6cd90eb04a234c410c93388dd746346f7805303ca008c236842100ea1f643eb90a511320fe42d488930dd5463602981e5004605240a586bf04c6221c40d881d10521f7414b8075047a108469890eb1b35335e0a08497231a320c6f78c4f285650cc6ac81e500a6221c40d87ed19ad50ce6f781490296060c00f8047008a366c69881f12072202c3f48cd799ae126465a4cd7809e335aa15c141231a320c24b8def070205241b783770296126413d8cb504ca50ac87582511a6250b611e89eaa85705048c68c4f0702125c1bb849904f650ac6418cb51bde33940a4814b286650b46ac8183003e012c1009435826e35f2a16c089009e50b2a19c141231a313c1c0849706ee126413d942b190632d40448def009e4b7c6ac942d8bfa432aa15c1d903ca4b7c6ac54298292011498353fda7fa3432a12c43d08054636302838106de463412880010db217740c08149029610cc00f81970c614c36011802918ed46368c69305828e13040b752d3a5a64c144f8828514914c16141828b13f94b4e4f58a130522281a962c4330c594636219918ca4a30fa40b851d787d205b28c6c0010db2177434085bb0c593a5e89780a29b8f) (q (ReplayFast.packedGroup 6 0x51c0358124822707946ae40bd82f61fa444c81bd037202f42d781130f75372e1308a0a9b8f15bc0ae4dbfa4a60fe26bcc5cb03da187266bcdc3110e3542649c559073a1dba63bd05507b531d62118d9698db01b496f4c69828e05b2613c1e503fa3562605c5410a6e12a25e7c0710d9a1b2c0a3920f0d662664005814913b22f3c4ea80fd01e2325c67292e100da334a5e7c36f06ee0fa40a389b50692275c35089e9163315bc9c19051224525261319209110d18c6038863100ce30aa167c237059e06ba318cc2700e20134044806d187618c494c8c4e8c6318c458c85dd12912c66318807100da30ec130837701720e0413a8c2700160dbc12b8c5325ce0904a078b0a8c6301c40368c3b04c20ddc05c838104ea309c1b7863104ae314c12089ea8c6318c405c85410a6e2c6436586d909512c6603884110c621774302862c8c630764038806d1876309c044804d189e17e4865444d88d21492220c14702dd05062ee8630820b052401287e5260e31a2038c071028211340008441020a15041c0836f06ee14bc0a3816d02de134485885a507d208341a782511631235601a85db11aa40e2453c499192d1136038930500e200041b783810282113401d8251020a0ddc297814702da05bc2d283e9069e229c58ccfe90d05229e26480708eeb17e48fc46d380ae432a226c07d028111062f3803d088236fa082c14100e2051c0b784c5010501c60a080010da60414038844d1b76082c94a444d82821b4c0c18149029650040388c7b0da611340a08183231a364c2a0852f09160e041b7825119ae3e2c0f98775162a378458983f3162d11360a086d3030601c41c0814906de052c103820304a2335c00f8f8b1aea0dbc1be803919be0b6c15989ec80e3150429781410da6060c8c6848b070205241b7837d0296229c226820b040e080c128801f007201e416d8de500e2107c4b08cdb133603c44f640719b3634c411e807091ab42741fc444d889a1b1c00086d30a8214bc0a08183231a122c082860d252a074c453838102920dbc0a5801f0076094446a929b007625847cc8de116252356363841f0d4a25847cc8b18889b000436985410a5e05040c1918d0916041494a88a7070205241b7814b1b3611b400f803b007209446988ce5047a1132453c1050002235445392951905229e369810511aa18340e9825d0282060c0a4814b2802060c8c68c77083e1b1c0a4814b003e31b40f98183231a31dc01a85cf179e473c64985f722ca229445390d71052064414c82b107b20d5a5e7c03918d231b41b7837d18ea0b6c15989d491ab05043698183231a31dc082800106de0ddc1be81470416081c1018c8318ea31b4363841f1b8e00e403c8c6905b60acc5e7816d0d9a0fa2082c1410da6060c8c681491af2302c0ec82070406372c46a8c6d1906322c63b8c75006a174420f921f114a435c0c8912b056231a401c810491ab05043698183231a35e460582070406372c1b7838104a21504297848b0406060c8c68541029214dc0a58147003e01e46f284a901aa097446a8071083e49126e5cdbb1aea36dc91c874f1b95302e6bc81410da6060c0a4814b1816441c63d8dc31b761af496f801f04ba00ec7c581f32587500c93dd337101d441e0a086d3030605240a5940102821b4c6bc8c0b0a8214bc0c1918d09160e041b782511b8e008401c92df04ba441c03888d59b3634a46d18f9911aa4b0ca015107990631dc20f91069f33366c0f98d289817302c66b8183231a25847cc841f24a3320c922c23d1a613e660c1918d12c205240a5801f004200e4883823d08da34c47cc928f2261441e6368c83191631a42ed81f30d8e17d48d0921f114a31fc86b8439032203e454b4d7982821b4c10592cc99af31ec11e8f8a92c335e463b49258dae18ba369cb8b06de0e0466b82510da605040009107124a506c4b09019047a4744a01881310be4914881941ea48b23ec8c651d1996a09846ac50199a42098464e49618bba47448fd4925a20e0ddc1c0827506de335c1288141203216e44a08925014225848e8d14522714066369910706ee0e0413a836f19ae09440a080010a8214bc8c6848b203247444f5823d1a52107c69851d18a8214dc8ae518d8292052c01e801ea033441c1c0836f19ae09440a080010a82052429b852f0296122c00f9019281a45768fd84a8a20f0e041b78cd704a21b4c0a080010a82052429b852f029631c46338c6d03b612a48ae801f007a122c63b910723f64a14641515d86ee0e0413a8c7118ce098447f51078a8214bc2458c7723f6107c64150199bc2379652789a5014227ca6f0c0791b1f26644ee80a113a135e611e8d2899af0504605c14902960604a0046d38da62e2e1c083770296051c06a8ae5894e09da54ec03d27091dd60a4814b1272007a369cd5118f605041c0814906de0ddc0a58275195a098447f801f00760944a168f8a8d030ad458644658bba1b2c23246398c0e18ba0a0c1410c721a0462786d3029605240c1801f008e33940988d0d2572374a369c14119ae1a046dd8c4f1906052c0a486390306007c0108d9b0da634c40228ce50eea04c46864775829605240c1801f0042320c6dd86d31a620114672851328691b4e210918d0ee91a0631c8cd700020e041b785dd0da618fc3659295040a094434091d122711b4e00085dd0c72) (ReplayFast.packedGroup 6 0xa640c883d921a5323e90f84791c0e48b46474c978016229445490a521ae1f741fd807500a21a446668aa919c11a466138690930b051c6948cdb0ba2368c2fa861d114a435c895813127fd1d1e3638043008200fc0c980010e8e34a466d8ca90ba2013c03a87d90fba435c45481910c3a0ae42fb85f51b4e36ac65e8da28e8f1b1c0058041007e064c3a3814710c242943ef88a500ea459402780510bee3264662831523391d1e36381930e8e1f6403a804f13091d1e2e783fb0326435c3a388a90fba01d40278c9d184e325a3a3d0d70b9e0fec0c9800122ca17dc6608ccf19ea0644158870d19e217943a34cc1832645942fb921f21ae173c1fd800108f2309c69c8d411a7a32f631f86ef0bca457a645c9610016320c0c98c8b00ea014c0288cff15523552645c0bd12c2010401f80430022320c0c987dd1152322c65e87dd11521f6485281930002353463d8cd30d8e18fc305847922ca35942fb85e51ad21bbc2e34cbd83261f744548eec991734a469085cf0d8e17e430e4961990602f40c980010292052c4068c8b08c6121c65e8cc100ea1f643eb90a5113244c46948d4d0302227400f806712c133060a4814b009a014c00f81811a4132f605e8c83191620340378193031208646608cbd00e93306000848708c6064c3ec87dd214a22a48988eed1a9932f60a4814b009a23e400f4c8ba2d602f2641c0bd00de00040108029004e009440692af18e334a466d85e91b3e09340d782d10439309e07a8190979f08dc05a44818902121c6c94961829632a464e8487049a02d23f2c7e5020a041a3f2c53706ee0df429e86fb0ee61e5a3f1c463059f173c1fc41058c7e1e4436686b0817b01c4037819300020e041bb806d00ce09d405e91630432041460589d3179e274414289e4820b01bc038806d017a08641bb8067070209d4026800b0326000424b8445020a35646908c71059e3532222c42923dd0416038804d020a37bc69c8c8b1b460b3e2118444820b1f948b18071009a221c40e87dd00ea1f8c1348b0b12c2108c92840bd80e2019c036806b009a002c0378001184e087405e849718ce064c1678105197a32d465092751951041608287d70fba22644548c7b113a4c8c6f74c7b9ab2358490f8d4c98cf10a46a242cf800210746a282cf0846340ca14813119b51f8e65a8423195102f6037807100da309c10e806b001602f420e806f00020b3c9c2887e859f3434a148d24817b019c035806d009a064c1678c831a1a32d46ac91d101790b3e0c9800b009a01b403580670b5e150429b82cf095116be6568d0718f635440828023011216ba167c017000218fc2f4860b0b8e019c035806d009a064c36382cf1942326463385f9004601d43eb87dd113222a485a861d198a17343778cc0859f01b4026800b032604143ec87d7214a1f8c44c917118e2008c04491031a9a00042f4800b028e0b3c05184630822436a082c075257604126f0d0b70edd351623e90da984f01c4033806d0326309c8e88d450822276a6a2d41b084a125c6a882611959309e1bb807100ce0e04036827513a5064e00081d90826064c6138d451b3e38026a2c1fd03e234c20c9c413032607643188c4f1b3e07cc61b4d2582623392209c1d91a4a180c2ee862f08260dbc1bb81470dae475a209cd250c0607642ee8d451b3e01c400581ad0a6e0ddc94a9265124a31a43cc834908261d0a692c6051a8a07646cf807100164b9c2ee81ad03020df429e8de11a4a0b4c37d85c70cc218ba692c3770a6e07642ee836f0a5e051c31786d90dae34926f0c1d90bba4c026cfc0411b3d35160c981d9281e181c6a2892518c535160c9940f03b207c43038d45124b17744924dd79bc2375c6274de19bc235640ef8d309bc307b40fb8d209baf30ec0f08c369b3f17a412681aa9b0312048b541938326357601b800b00e1064e0309216817b008c95d8089017a1f5a000cdd70002064a688c5eb284933a682d913699730e041b7814b015e02cc0208252990f00dc03f480d8292052c0c1806d003d00162ed8035101a44da000c0050002321c255838106de314e12981138a8214bc0a580b3015a010c24440058002321c2558541029214bc0a58041022601346f091071aba0004643804109561504297814b00c2019c0358c53197234440028d9f091200a405a823704c2079494280751bd61f5c3ed85e30c0a226441481b9052e0bac3598d81041e18ba002c06b00ce32e40308c53009a37848838d5d07020ddc674827504c207940028b2099d332e46888de1220e35740008c87008207647cc8deb026a3604130889d0d8e206c40e88290fba0a5c03a8237004a46641688ce89f33344465c8d5d07020ddc1be842d041e09d46c0831704c20bac5cd4de19f32314c21284211bc237ac6cf8dd71a2247148654f9980c23e628c6c0412831441e0368f98a19704c46744f998002321c0a58041095614bc2a08149022743ac244916a8003044c65c809b00ce0002089c11318a6026c03080008227026c0898e0180da01c2089cd5d03ca026c08984ab0a8214bc247841d084a10846f591091b3d044e044804f1aba044c6888023257616be3eb82610179044e6ae8023009e044c6f092bb0fb21f5c8528e01113206fc17385ae9c0316a42fc85ff1bd63804909842d2386367a6f0c4251bd6467c6eb45af8292))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc61f4691817a18c4000836f06fa1a4462785dd233e30cc36c806721fe2e2c62f880d0f921bac01f8c3f159630dc61782db15511b6645b85410a6e11942544691817a000431888b7188e477462181930c2a1b1c34885cf00161b64452921f0c3a315c2fb91570a02317a348c0bd0c62064c000880d0d211b6686b90a50b9e008401f804107f630bc6138c368d2305043f282191689175e8f580708b6b00d4348448188f20ae4971442d806a176c89b4141829602b433980ae817b02f400085410a6e0504038806710c212a405e842d00021774302841d0db218b20a0c141101a12042d7c06717151206216841d000202f430285dd1656150429b84a9000205046c0442d800202f42ee842d0db21814962442d828220342eb8b8b028220342168053009e3282216c377028220341c08275029605242eb801f030242b421680bd0002477c0c985af0d9612046548d4d1a520984013895f00ea10343eb8db1113246bc93885ff1b5512060c080bd0002477c0a0880d032600a403a87d90fae429444c84810b6a118c98d83f920323f0a2dac1930282203405e800123be0604240802900ea1f5c44c86050bba052c05a82370c5a00142069019037a06e42ff82e70e8a3502240c14b1a4216d424080048baf10b405e800123be0504406819302960134035806710c2506c2d78d9f049a083c05a8463112600a403a87d90fae429444c83f90bae16a463881bd1ad9224e68181351ae1175e01483f90b52175c0de8d6490c318142ee86cb082218b22d7c8610b5e364c66b8029282d21860a58d391b46009c0028075046e1f6405a90a5263916be0a586bf0b5e08dc05a84630b6a221c974881a8b6b34846a680270b6a4c6a2d7c9491a4200146a6442d800202f42a0853700e210b403385af22c645722d7c193028201c42d7842d009a000405e85dd07020ddc406806b00ce4bdc13a930d00ea1f6444e8c6b06fa0ddc18b814710c2353467f8ca107d611b4044890913863b045184861912604d4681886119312276000820f252a302a449cd71194a21862368dca8b5f0134406806b00ce341c2d781351ae910b689c80710282000405e838106ee10b4406806704ea2824449941a885b44e421680bc8fcb052c12680ac8dd708146cf469187f2427489b448188c62f3a0a0c00b00e202f400085410a6e18140a081b110c2120421b8b5b171612a2240c605007e010c005848100861bac02980410042064c00080750fb21f5c8528899110e1a441fc8d2d1bb6118c002823723f51a460208193000216a42ed81bd1a72097400885dd06de14bc31f86cb0b8e1ac43f2867d015619fa0a0c0bd0c0a002c000838106ee1a4444e89850db210cc24b90bf028242cc1048acb16ae002c038803f114e50246764985800202f40058071013600fc0208691113a26145ac8bc716ad31c636b91b6984b03d4079899e978f064c10489df01e626625acc0bd001601c4348889d0002026c01f804119c22616302800b0bba15041b7853706ee0df487f843716b61f243cd84a905b602e44c24aa985660bbc5e34985828e296c4d289c1143a15bc1e0839502ba20143fd80f10299227605e800b00e200fc98b48618c0a177436c92c48d2302f4302800b00e2010c000869110c250542248d5490c302f4005841d0c0a01c401f804300020e041bb88610db242fc0a08b592165218621086eb1962337a3e4c20926051a460058071007e010c240ccdb2886365a05ec06f000202f4240841d23ba1a44211887f18ea31ec005803f28891a4624080bd000210748ee8d9b084236ec6c08dd3001600fc672813115523432240c4810d22356402980bd0f92366c01481930002052c44e800b00ce218465a80751a621f643eb824d214a226405a927108c6495a44ec481017a05240a5889d1a620604020801e913b02f434884811ab2064c02987c91b3600a403a87d921ae42942ed886107f6064401f80f519c91a4624080bd028e203401f8ce5026e1a446be805127f91a4624080bd0f92366c40680411a62176c01f8ce500da00a40c980750fb2429486b869107f521863e48d9b0bb600a40c9814b00ea00143ec8237214a487405a47c980021d1e2f380432559120605e806f0002052c3a387c9004200a40138025101a120463880b5184a09347c547c98e8e02f43e488611906203402184971b25218605e87c9032621844068043007e01046d186bd1309218605e87470f9221840c980010292052c44e90eb184a3e2c6e18d510ba2258244ecd4d1716014c44e8074984b179c985489da8363092430c0010902002c8b547c98e8e02f40c9800110c21f24005804d00ce360444e8d508f9321843a387c91907125c6a880530326125c253889d995a505c44e47c990c2173c1f8874703261f2263dcd8100011f265c5941b0f92013c03a8c258fae1f7444c88a9092631ea3e4cca10f92258602988d290c302f44068041007e173c3a38193192e218466f921f092e33b2430c193017a173c3a388610fb2429486b83fb00da203402085cf0d212186406803f0082173c64b861300ea013c43084a7243e1f22430c04f184a32b23e4c5410a6e14bc29e8cc921b91d1e05e8193190625840058043007e010464586c70e8e129c4c285cf192e487c8b28d3919da17dc09b8e0b1b0a0c248bf825d191e217443088290f92) (ReplayFast.packedGroup 6 0x41ba936c3bf26dd499641f82faa4af00dc128525180c644a2828c22b04ea423405c868920a2371a927c1a3114d491600980aea45b1d942e3521d80720b82828d0512771485e2b58ccea41708ac860520987a24192676c66d19d943061e890c0a407048418d51fb821a0be28f7c72102120c828efc56f2245475e2aa846f0edd474600581cea3970ebc19683da9b47418c82f80e91b45470e088872f05f5381e2c183d51c0d46be15280db05b5469e1bd82e2a3430e443b651998e761e6a8c7c6a10f35430635290c0a2ff1c9c9d3426784ce1e22696c55f1a5945c60ca82549a5b11642488d2d23e508ce1198daa9c17117c35386489c0f382c7038d40a2c71dcc170515da3aa1232856c6a12159455633791149a2b016468a51399a6223ba61bc37306f630da895cc6b222f41440ad505998d641640ad510f8b021a9488751118a5214e4248510f81a64f7a883c1871b4d440e35180b6a16f0ed485b50eba7724eb46e34fcb88e23f2a86ec527270d36ee3578dbaa1a70dec9aa50cb8ece08bc1c350b791ae238c6278d30a15b15fc3cc509d8dfa3312760c0cf1d810d962ac876e84cf0d9413382f69f1b03447c6504b82920a9483240cd8ab20e748258150818f0334063506b8e760c6a82dc70725fd412e843905ea083133495f50198e2a0b727f1c71505bd3f862a8906e9f870dec13b4f9989c6468279ec63f04a50b261d2837b05920942776c4e10a853b06064801e9c1745f445080650d21381e79e88a100d205a2700c111027537be2bf87969bd70dec1b683811b25376e1bd836d05b9031e063801e9b970a9c37d4dc385ba0b7c02281aa9b770f4c85e4dab88be19226d3c2a5003d368e37e82e29a7b1ce469e4d9b8dea1d126cbc2771b0209ea22ec45b08ba08d2089c52f0a82044c2474d93a1024a9c1c34d85821206c417d4d8180ca0752058c03f016135f69bc82fa9af30f4c85d4d75854e0e1a6b8c5b70b661d12683cd0705c535b6459880e9ad30e1c840822f0b8d35361d28d4c9acb00640954d618dea171a6aec57f0f25356611583a5017a41ac1284d55812a08d26a8c1a104a935361298d4585860e1a6a0c58307aa1e6a69ec7330b8d34e611793129a6321541ed4d2d897e48c2694c3cd070d349632893ae9a43067410f4d0786f60962681c6970d3a171a67fc2a3256d33d626386e699e315e42544ced874a068c672c22b04a51a6634c869f0b8d33863ae911096b715cc5ad4cdf8bf235e215ec3930579336e20f91a699af107c9424cd380ae4c22667c3bf271130ee22c8c3a999b159483641bd8bb206f214ac5e1052933261ca9352998b0e949b34cc183e64cc2049c03f012532f60319202992f014c99a430181c20c023afc05724e113661f784d88c7b1d7c31e42a182fe0a82410c17f104108a60be82288f8705f43e1445787da115a63fc399192d31ae2b78c7e98b70eec6354bc78ae6316a449c573178d21fe1ce88928baf156c43f447980c2175a082c60902090e5e2a88396806700cc23c44a3808e128a65ac06b257132c60f39170995b3f8c3a5874f1fc1311e2c08c46995301249674ca587464ec2223c44724d93286036904a993b01248cc4c998a9212c42c54c978aae4fea647c55707b641d49fd4c8b8a9a321e1ca858921464fd2641c265277131fe1e0878a98f70e742ac87fb20ae05449b1905e98eb1544079839d02a131c60e1918e98d715ac9a24c5f8aea0f3c3cb4c5b88b213042544c578ab6133c2d34c4f8ade414c827815b05de1e2a623c3d101a605a2621c60f0a0e106a61fc5670b1130ee927848a986730cc2e38765054e419261bc2a5116d30ce0e3869f211930be3d291189857159446d4c27990231fc2a14c0b824249ca5e3c55b0982169a5c5d11702b52d6e2648b59895214ac2d34b578ada043c0ad4b2b8ad21d742c5911111161a24829917b01720572565c589221e1e2a554c3cb208126162c183d50f2d257e35080b692130dec1b5819504a522de13b827b011e4d82453c3a5269e0b7244ec3912695224e2ac815290ff1164260848e90c3054c40088e30edd1bae37584a88fcb19ec88a47d58faa05723ebc4c324611bae03391848db3065410f469187aa482a318c4770906150a17ec5e524b50bee17e836105f5124e02984928baf10d464345b580ba43b229bc5010e8512062f291ca86ef167c3d841bd857206420a0c4e305722cc2097d155037902f605e812f189635740a4814b00c2501c0308b8b00c201c46ae80010fca052c1c0814906ee09d40a0901911fe007a0a0c1930a6e10740008d5d00c201c46c0916b08c6121c0a580ad046e05040a484810876366c6c9801f0d8e244a29bcd5d24c112062ed85b48893176c01a8480825f04bc03084390bad04be05e8193000218c4224841d086210dc2158c47189e310c36385cf025e2034010803f008230bc61b848118b6179429b88a5243e187462b85f70c7e457c3778c5e8a6f429486b9131085a118c11b80b2825f10ac6218437189e173c2188c470d8e107461d85f9250a459461588a31132129c0338c3b0bf210740a4814718ae234c13180590376103461982e7025d119618d90b288931a4405e8631000247742248c4f116e21fa224c6310bba181422481410c59112630285dd0c62002c232803f089230bc8cf8c330a8214dc2548b8b0f92)) (q (ReplayFast.packedGroup 6 0x53962f5871aa577189c95d54e38bd219f2a70c395290e526aa47c7290ea914861ea8763028e420429090a6a6a71c3483745218cca4d4a1b3c64b04a90aee07883950286523c15d852106cd523e1ca80f1291e3322a6fc0ab04a1537637c84dd055d536e1929496a9b30ea433d948120f952861e283a1294141561e09054a9af070c1e59050a483149c92054d583860f2c846545b876a516aa69c43500f9534626f86faa99f1d941568386a99b006400780aea1d7414c82790eaa11f1c3c2a880f5211d532e3448786a96f0e2ca5b54c98dd2126c37054c78ff6526aa62d49b210e0e5a698c39d1a61530e19b9387199134c647488ef0fc234c2a60c1810306085aa5fc49b254152f61e3835307d152b626394aca90f03e4a4354bb832e02ac12a40f7822203daa5cc2a90635099e3ae872704cd52de1da94b586720f6aa59c66f0ef552c6827936e99f71c9c67d537ba0a6413c6e393b901724deaa57c4cd295b18ac374537b8d1209fa67dc3bb06520a7c0a2856f18d633ec8bb88eb0172088441f937b04e936166238d8528c546661e791988e170f0c1a683e88e071c0c38585b0a95703e4a54c70d057d523630285c68faf157c33787d6a81b157c33784592819512e3ce895ea79b1bbc9f2874086cf20d41b3524783862aa413c837b289545d61e581c3069a45d440488ed18d64ee43908689279945d61a683c10ade371c0ad80b9021245d45544fc382b204249ea8c710f223f0a8bac37b18e11f861ce948c84df09bc3f047c78386491c9ea816115510bd641d88430442311c069810904ea06c417a40f787761cbc8ba8c5a81db03b407b87c6a94f0c3413a54a584a601040d6c5e3035935e63578d78a947414c827905906f643aaa50c22b210a23a440290eaa93f178c12a549d9002238c83c47e78ab2521483c42298fce08a2a4dc3950aa603e40a85499909e525e1d783daa10b0e742ac87fb20ae4212a4ac3c5292943ae1e090eaa92b08ac97b86af2119421643f90850edd524e115949187a25112a47c7fd106a0aeaa46c7fb20ae418c15b905ea6f3045c2b682f926f2056aa45c5df0e2d52261e283e8a90f426415f548591c21f446645483801e005403d548184ae094c977c04125dd51fe0f981f11ca151f6020803f05b551ee3ce9102a1870f448615479881a134aa28d12728a151de1d393e928eb0b7c02282dca8e700e410a54718f421c62627c3bb189e1fe2a37c56f0782056a6e3c3c11b8d51b6a28803b05b541561ed905523bd51ae35293dea8d3435c3f544bf8b06034c62384590d5e486425484bf2425519e2f185df05c1518e0699462a8cb1a2405c8278a8c71a9413c5461a3ee09e2a2fc5c10b761d129cdc11d273551762f2867ea8b744e43c6544b8f22512aa2cc2312769515e0c2818304ed072e7c681caa8ab15ec3cd5453a6f20bd2a28c2db285a06aaa27c5e90cfd51360e38278a2b31d9c8ac544b84da0c62a24c6a90d5a171aa23c11d0232007aa22c0d3188e50fc0348274a7db0b740229126839709e49f681cb003d0bc61dd856f18d60bc40ad4d758eca35d2a21c03f00820b82a1fc27b04ea18340ea47e1812a1f82a1ec3d50b061e6c2868690a22b157c88a866326a550ee37786370e2941ae1ea812120d54d0e3949342a8734b7427852dfa5be201aa1bc2df285a50d68968714a6cb12a422f9364a86715ac3978c5b09ae04449c750598ade0f04829904f20b150b616d85ed05bd50ae0b2922aa85301ac09553ad88b2130c2548697275950961518d28a74f11649d3542385ba17a46e1541f842e087c02f90c888bb11741c3541d89861ba2a0dc0df01fd50662af866f0f05505e00c80fea82b4dbc476880916ad4e6609092e6836f0f640bb41b5836e06d49cc540f80c60492133c3b7209e20ec1338842a81b48c424494098086465aa03c57d02d150160b783c707d1500622c922aa7ff46140059196a4070a8c90153fd8aa603cc276539f8ff21ff48278877273e1e3209cc06f02714fee0799298a76315f40908168a7571e8498b93aaa75f0f243d283e8a7230f249c853ad898612a434e85c727f24e9e2f58488a7231e94856538990ea13a295cc60125714e1e83a83daa7071ca49bac4d7171715b45c553178d4e4c5a93cd279027d4d662a99358a6cf4614005916ca48b47b401b9244a6c7047408c9168a6c3154c1c7935981e605429aac05b00be09d2165c37b0596094a9a9c98526ea02da9a7c7270ea94d169a683e8a6731d841d28d4d04a614bc1698782a2ff0edc8bf533781e641ba99ac109188d4cc61d281a124ad4c8e3d083e8a37b47c401c91bca63b1834358531b8afe1e643cb86a71a794c5e35593e8a61b0e9438986770ef9073e00981cea2571c84084912aa6171eac33886e0a61315443b5530783f207f40f28fa4a60b0e748314daba72e36ac2e35117878215bc88b93b8a5ff39cc0f98e3ea5ef1abc90c86111b2d41461e09050a5d339240f38e72a5cf0a8c18b4da3873a368a971c13119f121861ce855910c14b863fe92df8fea04ea967cec125414b1662081fb18a14ab61d292aca57718842e352b98c061e6a95bd129230a095a957c37b04a14ab60d185df05b949c62ac8c7501e649c289fc05b24ea01ea3cac62f227e180c3ca52a78c061d0294cc39d20c64a164009390a4eb003406a5271a6e2) (q (ReplayFast.packedGroup 6 0x5dc1cf87ab1f4605bc0b080cf01a616041f08441093e146ca768e5123053e8e8d291969ca3116463690190d66457436b866b0cbe35546ba93f90e2a1054a1182a509063e8ca1b81fb1ca1460e8c185850a361acc6e186d7100654c40e992e71f46553472e81351ec1370e2c2851b0dc6370c151954d1fa6397475881f91b1d55367ef95472a9a552caaac4ad2aa74f9c5185551a4260c628dac5e5236a1a128c1d1a52305370eaa786331b8616f438a554f8bbe178c16e554d945e29445278a5b0a9e4f9a820d041069e510a820c3e7208155162b38882aa4f07940fe8fb8a68317f48a950418b0a551224fd4ed0b0a131c820862b093e0654371821f0ce20d3c3da50e3a1421db2252ca01142e0a0c526449fa08218ac26386e30c9602f42c2840f093e0e7c1a79535043a129432f93f90eee35d41358d548eef0f0c1e290b2894b0d3c10f88c52681127e2c294ed098e410431586e3093e129420687770f6a438c9a055238a9a15242a38ad08eef192c05e819b043e08641a795230f6a011c1d387770ee60a941714ba18092549a565d54b13652abe2b38acb0b120efc1dd888d174231ec55742cb874a0b2aaa5ca852a934fec538554793664f9c4d0551b802251061d393e90f0550d62b38aca96732d449f38b38a60f4c1c72881e703f63902728d3071c8e078c72853398abe1222776c01103424ce411793e926a10a961528eeca7e716dca2050e38cd219bc2055041881a103c03384a5093e131c2c2817702de11041cf87ab07ce0f84064816123664064a1a86e308a2179c9f990e3220e102c82093f9225a508a9f9c00f27e6011c02485611dda0b6aa1ac0d318da40648d980c9081a103c03384a5093e131c36b862523aa50d488392cf113e14b42b08b11091a465c1228e3b286f26644f393fb13bd227e80c84a5093e50dc06f951b113e48b2a1ac00f234a45742b08eed286e0114a1a4eed86fe0a9c776554582ea034c3c34e3baa8a39140ed8e3aaa8b07c40f28f7aaa8743043c35541877a3512a9ac1812a6954fe0cd804a9a9323fc14188fa816b51f405a48038b6635220acc56910060562a9ed47d015d54ee006800b01a954e64ed8a3f050e28226b4c3a51ad145768ae86e2a86b50d416e4fdf8a9615342a38ada9f973f2c7ea4fa39fb6393c7d181ed1fbd54de0ca8684aa6b060c10a55338ff631faa88c62b2a22114485988c50696087a9a8c3a526a154c62f38402aa5f0dcc1b482e29a8b15a4401815a8f3734f43cd42cd859a3512945c76305464a2aa96c5650b1154ae25689dc83c354aca9681e103ee3912a96ce3b03da3deaa95cf8f1cce077c7dc55298bd61c52a93c3a50086011c68355258bea1872a91c2070a2a1142a90c37b06da0b8aa8fc41b0b7a1382a8ec0670c1e01c4a8b841aaa3716bc90a5519a2de0954129803f234d545e2839214a9db1e94a21c58502ed43f6505828313e9369e2a5854916091e1e87e8786962342046d383868f0f281c3c394ed16213eee13282611f754696a3e9443234a17942ef86e2aa2b16f42d98714a03306040c385c50b724062a89c89d072241daa88c62b04322314228550da0ae4e8a7efcfa31fbe3a947e98fdb1f9a17f466d550ba7462732a76c28113b130662a585490a8e30621a0d11506820cb44eb54e185be1bbc7f154458c56484a9d8c84b0b1947268e48254a1fb43f44f5828d13a547ee1c6839113fd46be1c8905a9fc750b47f15115866a28b26b2c0131ac943f6141828713a11fc60ca91ae8f0f0a044f843678736416a15dc3d52229099e13382bb0e320d9a19dc3bd16ad0aee0b7826713c6289419d83c7135a099c4f18a7b144a29fca85836701a6311c3c38a37288a0eec14f822104560aec0c589fa8f0f0f1c9d8830714e609e430c856b0e4a1a24a7f878686cf29ec508828913c50be609d87f10fe620ec3fd82f906b64d621b2c39d0ff6415c43f836501360d9a41ed1fb053e53b441e4831821e4b7c5ab426784ce15fc4188a37144a0c9c51289ad0afe20c451b829f14d6418e38694e0906328941e487970e420cfc38583a3135a29f4384878e84cf43f4191834d04cd0bd666790831a49099e53f8a25146e0a7c1dd875d29de27241e389ad02860e54078906314fa0e8c41882f504ce2842418c7f910625432831c395293a418aa87c557199154361ca80f119920afc2a286fd0efd43f687e8a7f144a29ec51b83bb2a1653bc4e4550b878e0fa44d6838907460e840788a7d13f6418c8438864a1fb1c2c1d183a1144a29ec53e89ad13f61564a42886485ff0e1c17f8274861f43f41875509869a0d3c157527580b649d403e55078bda1c720d7c5e9035d3e7600c82a91f3954162ee8216aa070c2c1a85501806e45b29d4c019002a03526b0cd610a854b2e96593a90ef544560a38763210244523cac3c907461e542ef85dd0ef94de61dc9378a64b0e542a99324a9ff4d1c3ab4e5f83c2397aa51c3cb294530ee61d867ea9fb4b2c9d4877ca9f70f4417a54f98242311aa7bc4db0a85450e3079142a9eb1c9481a54f381ea41baa78c83f23f553be8ef8807107e1c9c8fd54ed84460e4c41151fb853e0c9c8fd54eb8b6617a4a0f541587825052a74d47919e1525e19382bea2570f2c0e183c10ade31c489583188fcb0ea43f253f7a92e4fdc17d54df832e537aa73c3a9070d) (ReplayFast.packedGroup 6 0x12cc52750219f16408415a8fd8a68b0e849a254b587461df29d2c10d077235128e3c7ad0efd341e1d281951a0d468698291c702b503de14f80f688cf0e4461f9435111a225c82b885523421d341ed435d8e0e15543ad84d70aca4e94445888d10ea415c272876d0ed60d742338524986f0a9ca248c36a8b315342a389a8919f0e8c3d591549103220446754458c421b8aa10c3c126dd4fd61c594b4a73b0e5c387939ca7bf0e540a853bd80ca508227bc72509ed4e9e1df94348f8f0d343e350bd87a242f266bc1e719ad06f601881bca6e70e549fa536381965162354c2ad29a108ce3548232a6b70e0405e864b06de095a98fc0271f152cae1e08b2a9fd315747f448b7a8ae22da472c56b11c945de1dd91769bc3152c6f052c580d64ef25ccc3bb173145761c7915ca53f0524a67524f8bbe493a415c567105616228d2c5031e5d2e8e1da83b1075e2e8a7ddc1832a55399e72b841f1ccd3ba616e92fd05b53b567dd8ed504c63ba28c4c39b0ed945769c38152a27b159c2b489cea1e7421c9d14fe386f631ea7eec3b322793ec6a9a86329f4714d429f84a89e5f01ac20d4eed8026002c0564e459332279c4ef89e9263e26d26d5c6130b8d101e02184069aa310948d248a799e2106a0e9c34513b1021e0439288819307dc0ef8fb0810f16148d981d30da2354406486a50d3a021c36c80bf260e229c1d286cd2aaa36ac34b869d0daa1b4436694ed0b0a1ed49d393e92311354645381d3010e0e9436695550d2e1a7435286d50da21a2406494ed0b0a0f9c3da93a728824fa429485452a321fa40d181951a06372c90992a1075a0f3422f89e9257e3382453c1d30da21614a7680c9010e1b3434e86970daa11446a886a50db202fc98388a71b571eaca1b48a7874a55543da944127d2157c4534d5187ce3bb43da4ba197421012557c5c7045e36aa0e9c0c928861eac1e383e7010e074c950917b0fd2558403583a5203216049ef86dd0dae43dc254811b08c2007cab38d5088bf549c73381e71c89074e2c291b30b0a53b406480870b024f7c263840f095214ac22f84611e5e0f1c1f392a122f61eac208840d18320e94a88956703a650dc98386d704aa095c0d0837b26c6551caa58567155e16244468c7b0e4a29da797c3a50f6a19c4aaa94409db316cc20d40878b0a46ccab480c9010e1b342c086db0952117c9ef86d728861eac3428d211f453a261cc815092ab0e9c3c14867a6b623b2415d373111504761b9836905b902fe9bb81d3079a04749504087aad20324a7680870956130c26386d50dba02fc10e9443073e1eac60c87e927b243041bd858d111a1fec962915d18f631fc53247e9a166302c65040bf810e55a426386dd28861eac2c2851b1f45021eab4858102ae051c06494ed0d6616144aa81d92a6a3f7436886a50d3a1a5c10e821f1a42066ca2283d9073e1eac1e392a122fa01a489390c90546302c16f8fe30a2a1d943788d75288e4a7c04384610a8632842b0841d08c602fc25b90f2817f219c43787e910560a6c05f8e89026e39a41208e189d133cbc1208e88817f3b64727804f017d51163da93e9288214a4036915f018a45f46e54fddaad22554a9a8581028e0324a76858527be12a4371852b08be1184302862b0c4e171ca2087b5073e0f1c9508d752366511411a95670f8e09e41028c192a9a3e2c7589007048645724aad5690b0a25543688fdd0f5646cc7d14fddaa3a25526e1c01b01592556ab48581019253b49ef84a90dc614ac22f951b073e1eac1e380b31b8616049ef80b30dc64a848cf91d5083a50dc7ee81f91cd2395c70c89551c413f7676c8fcd1d4a25547ee551b8c0a53b42c287b5074e1e0c9f481852a854e9e1d386970d3a11642af941926724e9ca8d8408aad30f9ca215561a60e1b64a1b48a7918a229aaaac1812ac154661d295189ddb0e94776941905a655849f44eed874a2314129916f06ea011c776551d8d4a1e1a064c4a7019150961da8ce0a683109466052c59336269c4d9954513614afe8d295552ab5469652d93e7145d460e2118feea2bb28049f389ee991f051ca12465f8732323a24fd2c503f207f46bf40c98cbe127c2c2944326821eac1f083e702de130c95f83a501a60324067816122ba06543138215230642ca8aed2bf0c0a19cc1d2915d0c66469488392aca84731ec4465341a6824a228c4d42323114d0632f94430f560f9c1f083d9093e53b406980c9019e058424c83a50d66559ca8e86d92681547635986d722e24d06a8e92e70b0a146caa690091cba3d847d781e500b2098c9a05567a34a02baab2c0430811558e1c78152aac30614129555f8bd21a12aaed1f30919556e53384ad14b5556672e8f61026a3f4aaabc64b017954ae30993f8aa3b4efc9549310aa1708fc11e8eb2a84754ac4ed5041aa1626da32fc4990cbd3e8e44f94369ca3436c20187c10bd60b8244fc89f03f207ec733489f9c9e07f47ed465fa082127c2c2844102ee05bc1cf87ab07c2034c067816120323e8c728889f28461b5c32f821d1aaa184c6ba93f8a8471b8c24686210c4e47cc8c190c90429227e7d1901902c2033c06480d30ac2508c36b86210c4e460c864821503363b04883889ea847058406780d30dc6087410f880321920674151831b0d0a1d9ca8e518385464b9c18d820521560b72728d0410b0a)))) (q (q (ReplayFast.packedGroup 6 0x1d8c21e425b8ec614da012c203004a165c12d85cd98ba31343b287630e96318421ec60f0a021cfa12dc7ed245900960128899114620743ee85970bf248b40ec87650ec2096c21e863d0bde1c742f78181177a17346ef463d887a1fb46df863c887b10f46cc8423243e115624b8ddc887b10a48f9425b804a2264451881d0fba20642cb85f9245a083c19181d903021fb457280490bde11545de825b087a37ec1a5834f21b62f7c24b86c30bf205ec1c183790ec21d8c13b8b9b1186098c31d896717822acc5df8b9f11361c9c37f878e97bf1d9c29f83850a6a14b46ff91430e9607a222ac0530b96173422a8dff084a546c21591dd19212ef65de84251ce92ef63b3853f070a14d42968dc922864542572d22d0fda009444c88a3103a1f742cb81d91b7e097c31ec63d084a108c6ca463d8bf2187431e86c71b2918f6029802900e9097e2189332804b014c2cb922d03b20094212842304be1fb431e819d00a62b945cbccb1110e126a572c0530302221c24b88c38ece14fc1c285350a5a38248a187018e96383231eccb1110e126c12d84971b49096e12d8c9c893737142538cae84b701241c1837104b511562e585cd1bfe319c6e4425f910e560a012d22d0fda07640298597110e32c40128e09094e330a012d22d0b2e0094029825f11521f740ec88870bf206fc173874b0c7a00a4a8e425f9b7e07640298887196217e40df82e715ca1874363849b0e9618f401483eb09260a2c12f81d900a6221c2fc81bf02f654743ec87dd214a0b3c22a91cc8c7b1d943b18dad1186369224dce091b92126c66144558ec21d8c38687070e02211422a863d11d245fc603834f17bd1fb63b28761172d1c76169871c804b014c2cb85f9245a076444387ed2aea37143638bbd05a60b447048cef0b9a0094874c61d243654725dec053110e17bc3b3853f070a14d42968181177a450c7064bbd80a6221c3b287610e96541c7044b9785a6541a572c6c319bd1fb6ac3804921d11ed61f391808b2f165c916820f040631446ad805303b21b4c6de87ed0f6a129c6f847b58ec21d8c2fe8263110e1afc8a9881b07b2211c25d85850f6a37e23f6d22d041e07641018c511ab6165c3698dbd0ece0e0c3b283790a5a1d840c08275196e3e8c130860b2b0e171c6ce85e90bda06746f6928d1be611ac5de8709172d1b4e0298497093237c465b85fd110e207436987dd2371165e916820f040631446ad805303b22b946ce84211b7a375424b8df104c6221c40d87ed093232dc06181570b2d096e12d8dfb04ad565e35c8948ab2b04dc67355938302178ca46c7670eca5232ac8c7670a7e0e1429a852d228636b2ac7c13719c556363b287610e29562e302821cab0b04d46894c9b8c16561c64d55839b323774abac60b2b0d55ce24b8c589c271d9c3b287630302171c2f692a71c261d2428095729c271d4470955738eca14d43b1853b0e82143a953c1351a1d48b6101821d0c0a0604101821d0bc61d9c9164d8d8ec21d8c2d187b09a371d943b192a699ab366420f8db8998f36443a78e169937125c6ca4b9b899e46043704ae5883a47ca101c0610406107496d4203841a080c10881d906f20dfcac2889915ca35fc6ad8c9b1a1e331c91c84391bea0c645cd91a4998f08445728dd49937016417588870372560c6f84ae5ab0a226410681d915ca331c2fc8c9b1a164bd46bd4c9b996217e466a8d01193648e468d82ed0376098c2538d1699ab17e497a90b524723632663c2030076355c0308cd495cb0764101820d2ae622948528ae50be617e46634cd5887201f2663c20300761d9c3b281812b0e171c6a785ed033a359c019810319a92b960ec82032b0a22643b2876315ca183c91c850d0e920b9c6ab8cb1037609744568cb2994f141439f4ae584060834ac2889915ca55d46588cc70e9e329a572c37f06f2080c106831907062b9445f55898e9e35eaac2c8a3041a080c0ec95732b09561e3b38765030217bc2e35585842256146fa92391ba956161088203041a35fc3b3876506f20dfc0c0872106322e6c2e385ed0e9a37caac1c261094e32da5cdcd5b05da0e0c1bc860b04ee37c41318b9b2b0310e46ea55738ece14fc1c285350a5a0604abd85ef228655caabdc76707060de43b1957b1a9635cc2fc921f22ca361c35986c70c161ac485f8d76aaf71d9c29f8765070a14d429681812af6450c2e3860b2b021d3c6d65581a43e55fe3a78e0caafb37f490f8da0aaf717a42f695790bf21d446b35579919a55de3a88dfeaaeb352c3a78d6aaae755cc6bd8d8d228e1d2c6c455738ea255cc3a78de2aae7451c3a78e129b7f173c2e68da8897b11ac2e98dbf0979471e1d191c680ff017c103807eaae30834041556f847e44da097c05703ce09840974e99847e3a622cac5950b55378625886511bc155b6ab68a810cb2298aab6c6550ca62992ab5c6010c1a0862ab3c6b70c76090c32d412f8bf204baa53c37b294d558607992e126b1119e1da854b08cd55363468ce08f370f2c3cd554781e64c14aa1d0a3185554ae0869123064e4b7aa93c0290ba60fea46cc5db11b14bbe16992eeaa37008ca8d551d80a6546e0f28074916b11c401788b511295446a88878aaa33017c903551191d21fec9825139a2724e52298c5310b4d534652b84ad14c504761cf811d07d1236646c83fca99f) (q (ReplayFast.packedGroup 6 0xccac9804d18a100ceac9802f0e3a03b4012838306f200cc0d486d31ab500ceac981e5177e356a017c033005e326c6d2402f80661c74017804d2ae500be019871d005e03b4012819d0fda125c70481ff0d661edc70841ff8ec207fc6b181ed19be22946ee90a50862261ca9341ffa3ee0c24380419d80661c74167849708621854076802506f20dfc6c381ff040620540ce83171a2e2cdc1778e12859f00cc22a871c8407183cabf40338e3a00cc026c03b00c210d410140338e3a17d401786b50b9603b4012838306f200cc62281fd0c3a228c44c804d0352353a026c263092500ce38e802f0b9603b401288b50fc60b3c61492ef18ba00cc85288a5243e11e43a588cd18c100ce0768025006630c444d8c4d08620132167c0ed0d6a00940fe82ce8fc7185424f87e290b709741318c6d18791f8e01280ed0e3a00bc35a82cf93ca131c4ed41a790b65472017c0ed004a1d9c3b281812b26069c6ce8ded1b3e17a464288c30b8e00bc6ad85f30c1637c413184cd059e3142266c1e500a64bea0d3c497004a0e0c1bc81a7035211e601281e703fa30f4167c4352345069e5cd82cf01da00943b38761034e37f4a278b9f099a276a0d3c0ed004a487c45290a50fc6069c014802f18aa11e464441a78fc6173c076802507f62f040d581a70b6617b46ff803319d637641688431102a360cac2804c978303b401280451bb233ac21880f3152d1f8e076802527662e7c01087e2973706046d085e9034b0694ac842cf81da1d9c29f83850a6a14b40c082cf2afa487c2f488c3228655ec70687ed0e963822167c8a3113206041678dfd0bd2230c6b18cb1093232fa167c8a5214a173c07680250d7a2e6c5a28431086a37642f48ae5059e118c01483f89737228c44c8b9b177f00945dec38306f206a25cdc02507060dc41bc827717361b6c12b8d5f08f2098c2498c54973703b40128d6f04c6124c590843518c91c76ac98dbd1736564c6de87670a7e1d941c285350a5a1d840c085ed22861c746e6874f1aed2e7e3b387612abd2e6e6e48b298e96373429b8db8964f1d9c3b086cb0cf92c7e65b81e719452b963b3876129c5261e3838b4692cf1d446bd49458bda5632466c7650ec61844184874091571d2c62e47b78ec21d8c1f385a50f6d226e02293288b6337e42cfc74b1c290dde3b0876306ed12461318b20887b167c3b0876308791196012853f0a5a122c6cf8488887b1b743d840ed81da564c20e843d23e6367221ec0ed083a47cc0e0c7650ec636640d2843d1b5906963a7874b1ae61fb46d4419f8c761ad432d40ed83021d943b380ed0b8e182c29a852d0a7e0e148a188c3033e107c211841d004a0e0c1bc8763034a312461e8c6118b2105424c827f185a09a40f38b270e4a2ca20d2c025234503b60cf841f08461074012804d23463122026c5ed0bd2173c1f5849901da0134035806d00c230d461e8c4d18aa317461685f9092e316431d8269034a14dc63041a582f61bb417985b1103e0702076c5b3093217b42f485cf07d60fc429f852d0836125c232803b008a01040d28c4d18aa31746168c59186230a424891a50a0217d431d84e308e2022461a8c6115a22f4c4c380550dda03b42d844658406313410184650992146a232c7610ec616843d88c6484070094040419f804a564c0cf8c51083a468a0cfc421083a00946de8dd5033e080c232481d84c62c7a232cd0f0a6e37d48fb8d5b05e60e0c1bc8497093237c413f8cb704d201cc58f42038a6e00941c1837906fe0c840d4d0bf18d9067e28192f2833b47dca138ca0804b0e0c1bc837f040600941028201033a10743098ca12b0e06a42328c51084236f40cf8dd488cb1074650861307060de41bf8423083e31340cf8c4883531074650861307060de41bf8c451b3a10946ca8d99033f42fc8d2850108c906760c08025118606740cf85ed0c2620740d488ab040208140ec88cd128a226c0128205040222ac0d48181118617b4309819f033a23349538d7e9137259c68080511136487c24b8d8692cf1d4409a8d18928b35dc09a8d08919b23346de8d770ea23722466c8151af6040cac7481d903a06a44558025040236546b98613026a341440a8d98903b00940c08966835300940c081a90bda230a0d4c8ab004a080410281d9030206a440e86131186561c2e4819f033a23344a286c10c3a22948528ab31ae604d468249459b3a343c014846b00a22512466c1d9020623346bf8d731b1233643608f98919b1b14572886d11522334aca4ae5896e11ac09b8cdc956700a4948481d804a060440e89678bde230a40ec81d035222ac012820112ce17a40cf819d1b0636846ff9579114a4294019813519d6040c6894967804a0604461c7670eca36aa40ec025040a1d9c3b281811bda184c40e41a99156009410082050ece1d940c085f32b0e06a4461881d1bd9230e0128205040222ac2f99587030206a43b387650b5220762f485c68b5355dc6c141a98d8a06a46b98d9d0bee36b409a8d050a1a20720d4c5a9005211ac0d448ab804a080410282030ece1d940c08c511882184c45585c6859f1d9c3b0944f0cfa09342318c29005e0b3a455c5ed0ea2317244dc02911551e3e282878e903b1d943b18611062a1d223c7c7650ec6165e308873e804b48b42cb80250c7b355c3f68d670a6e1d2c6b545378eca) (ReplayFast.packedGroup 6 0xc6418b8603194d47663b2876123b147a60128d470eca1d8415882b5291638528ebd1cd0eca1d848eb91d98bbe1c528ebcd1b1c2e36443a68e14a39b37a491c8cc71bf1471e2d9873ea37307640128d4703e2076c63295191add469e9e3935f17a1053e079814ea19b095c129808f2199468e8868252a3370f24a2a4771873a02843b8515386f60db416d515183e608f49614b2d8d06179c2454465867e0d14596445588ca11523a3c74729ca1e0a8a7c5e924b544368c68070a1e7003c8cd4eb99d7243cc758846b1d5943ce23784711fdd3ae68038eb908da3fda61fc38f2395214e1a2854d187e214c874c38f0c8542fe2c190749f4b0f0c7d25093869243d2846c567199d421e1df954c9a270f246895077878a4232433c867267941d63d091189f730e649ac4fa586924c420fbc1df03ee3efa7ccc3e7043d3de684981ef03e6076c7d24ef98a96162274dc0251a5d39d63e5876e9c8f009411f8f8a9b0f0e0c6c34e1383e2076c0f98e469c1b3de40f28e389bfb0ed41a2915c973f0e7c5cf4dfb847e3a6a6dfcf9b03ce3dfa670c3bb19c11b0636093729b57173c01a81f3212d361e01282529b070f044154d4ba7ba4f6a692c3990482054a68bc02507060dc41294d1387464c8a684c1371df134161c88d249a030e3cab04ceba9a212c4a674cdfa6b203cc93c4cdd821e35125dfc3d3177d330e42983da997753b48564cb7aa662232658c3d92885328e0889560993703c409d4c6787ba0e1a630c02525a930d62a9935298630ea4338877c985b18543ac4c07a9364dc42744bdf80e604fa5e0c7ab0ce24f0a5dfc6a304f52eee3388ce497634184a094b9f86924aca591c39f16452e6e1d382de96a30a7c194872926f12d3e393833303663e9a5a6c90919892cde83a815096470a8c1a482de963f0e448e54ae585460d241e1831695671b0463f4a998c321d5a548c3bf1055261e1da943492c315742ba879f0b4d25160128d371bda37f46608c8891b307cc0ed8fb891ab0f148a748d38baa55ba455c55d0ae2169a451c23f08590306a3480c091370f3c923485d847a3ae242dc03511b12166886813a902b0e940ca91a720e517662ec93048fdb0a8c1d2938a8fc743cc63f47db82fa05fc41147b58b1a1c7644687fb18e91c063e786c88da70e7c151834918f51b063fd888d0b191aee9d888e08d6f168c7f9465b8ffa21dc2734643876a0f6a1a1c34322b918f62ac85888c1f0e743fd905723ae21fa2ecd087192516b637e80e9019916a604d8860860b0c1491944bd8c7e190c13d44938ebe16b432d4479a82e02b2233d41723b1119607a80f11531115659880f31521013e027842500e910c62e8861c87f70e6c329854b0edd0e1623688d4859f176411e927b25f10a6623e85e50805096e01a83fa840715748e341ff847e07bc89b41c180920094406932e834f1d446ef419dab12378a076c39d20ee324a026c1e703f6352a019c5a30f6900be02981e52b2d00960129587081e47cc012c181033a230c2e4804d2b2600cc01780ed004a3674014846b07f21b149474025833a0094636825d009a00cc01784ab08ca03b43b0876303822acc42e882908d600a436081fd05322d445a78467097906760269593006600bc076819d0d82172c0d38d4f025e014c65588d3094e36920d3c02f009a03b40199593033a1b0455990a5114a337c0fe863d2af506766ce8d5b0052174c23581a707f10136ac98033005e03b40ce8da11bda00a42e7804d1abe06960f685f90d8e43a2026c19d03021d943b381a51bfa182c2e385ed1bfe00cc6d080292b2637b401780ed004a31b4124825d009a32ec363804f00ea1f6c41482990e960f640f4922f0b5106960ce95931bda00bc25580250d121aec02686e313c906760ce9593006600bc255846501da00943b281811b3e17a45728b9f272e230c30581a508da32146468c730b9e25820d2c1810bd2564c0d28d9c833b00bc2558465004a0e0c1bc8181033a36840ff85e90d12230c02682771a9e098c591419dab2600cc01784ab08ca03b43b28181005206746f685e915ca2e7c9cb88c30be6182c6ad8df104c613320cec033005201bcac9802f09560674228846501da00943b185cf226221648528899114a01345a8820315ca0b3c35995248407013401982031abe17e402981bf05ce1c9c12d81e88407060446185ed1bfe1d2c29b81e8833b00bc255846501da00945a1804dab2600cc01784ab08ca1d940c081fd03ca37b46ad8ae5173e184c9cb4033ab2600bc2558465004a0604019804d033a31546228d9f0bd22b941678c2911861acc2fa820318790b3e01784ab08ca00943b387650302367c2f48ae51186171c35985f30c1632346b1820383ce336a0ffc7670eca06046d08da50bd206a630585c6833b06744a287670a7e0e1429a852d030237646ef85e90e96450c6f1419d80c200ec01291e8809b00cc01784ab08ca03b4012876707061d941bc81811bda36746288d9f0bd2321446185c708da356c3058df104ee098cac08bb08067009402680330ece1d940c08c5118b2182c2e385ed0b9900ce017819d188a11ac62886b70d12192c2558465004a0e0c1bc885b0dc62eec5a6803304ee127c03391cf0fda22ac630419d804a013601d929280672d34344838306f209ec6368bbb04ca2c7a017c71d005e))) (q (ReplayFast.packedGroup 6 0xe0c29f83710a5a1d84028848b04a21a1434185e50d9a01d40fe84490bea487c66d88a518de05046484449804a34ec1c28c8c80eb01d462c4051800a0b3c1fc86ed083e1b1c3b2853700a201d462c82fd0b9901d60128c3903e600d42e787670ec217d490f8dab114a118c85290d704b610b40c882370d0a17943868c5c80a3001416783f90dda14dc20f86c7004a00a40fe84490be21b3469d921f11521f7430980751d3601448d28cfc8be3107c52b4449800a0b3c29b841f0d8e295c36381fd0052107c2e787670ec21b3422485f5243e36ac45288a908c6429486b87dd04b610b40c88075046e03d402886850bca060c29f85350952023c0a08cf31a3200fc7ff41418ec2050452c4449830614fc3b2853511863eec25485e51c1211248d88cee8a6f107c01282190a6e348c0f989da8a6f107c2e786c7004a0e0c1bc81e7168a1b3413b8b2104c634ec62c80350349126e212802703490fe61678005004a0e0c29f83710a5a1d843b1825309120fe46ca8d2b1b3a368436381790baa08fc0f9853717062e145bf894b1626193c2378c790936086462288cd004e36b444285f70e4634d224dc207093514de6ce803319a9126e8d58d4f025e32aa1fcc2cf07f214b429f8489004a0e0c1b882530be2126c2fb85f90a6e17cc2358b7f047e350c4668d228be737344668d528a6f107c66a85371b9917c600282cf0ba700cc6ea449b8ba614b429f8489004a0e0c1b882530d8617c420f84231f16391c624803503e62214030880b101e2264459849b08e231f48d58037195e02043af82071aa5126e7238b1523c6081c24d875f1aa517c6012847d1f1611ac527447d8d86174c01a823f25c90fe601287611b8234dc6f686c7006a176c0f9841f07f211f48b288a521ae0644158868688fb17dc2fc81e9119a357a1fccded004a1d9c3b285f11bfe0fe42f985f90b8e060c6af43f9804a34dc2ed803522ca229485290d704b61c340c842cf800a00943b383830a7e1d941b8852d059e060c30382090b8e18d449291a90bc21b4436e825309120fe423e86ed0ea200cc6ec4751804a1d443dbc0331a5d1d4611f8b1316fe07c42358471189246ac63e46ed8066366223ec0650a5a14fc24480250dda36546958da1047e1d448d5847d08de31e23a8c0251a5650c462246ed8a5a14fc24487650ece060c2e385c9119a1d446e08dc91b9a1bb46e280251f1605e41f5863b0bf61ef4457880b112a228c63e81f1235631223a8c4210ea2020c62a475180ca11ac23e85b18066313223ec025240e46ac23e823f09230904637447d804a0dfc1b882e30ec22a8c5c38b8d22962d9a1fcc005059e082431a86dd0da23e8a167c0050ece0e0c1bc876307f211f416743f98c0a129c36882750d610b3e302803307f224948d483830c0a00941b882530c6a1acc296853f23aa12242488061114e46ac0128ddd1a5e355c6ef8c8103b6098c167449187060de413b802506e2094c2d88ddd092236e42108c4c89231d4474d823f08fe12446af4751962611fc74d43f980661d843b1821307f237740128d2f1aae31342518dd88e1f189ca4645b1804a353c6d08c451a563694251c23f005d11fe0ed81f1187911f636e87b687f31b5c0cfc3e70f65050601a90a521ae096c38781908063179438a4005804a351c002803103e637e2018c005237233e40ec80251a8e0dc41bf86052352385417182b9006236d42718a2080630a546f440058ea237a400280311bf218148cf91c5052a347c67c821302623192018c0051bd2329c70b8615028200c46e8842518ca451c2d840319bd200140128d470ba20fe467c8031101e22cc6538e17092e384423e847f033e325223ec6151a2216c20cfc0251a8e1744231847d1c0a090c0cf41bd80c247aa0a0c0251a8e17440028de9194e385c29f852d02821efc68f81bd006233e425185e70f82123c8df91eb18ca04040138f72837b202c44c90b50e9635bc70a81830bd6230a018c0251a8e00c43b28761032206f415891931c291efe6f4859f8a06145a0a0ccc118ca050468f92e307f300146538e1725fa167a0a0c0051bd2469465a84970b6635bc24c8e112492332c6698c94800b37a4999814118ca1efc0128d471b6a176c01a8de9198e37e48cf8d1f00a201d400287d9047e429470283f908c637a43a886050ece1d842ee862d0f922c9c34286b31ade384411b8948998f05046328dd10f7e00946a38db50bb600d46f48ca71c2e17dc0d286c722ca35bc4548ca10fba140c03a80511a3d05063df8db500c205046fc8cc11ba200946a3838523d63252660c061004a351c24b91eb1c22330464a47bf9b6a00946a38cc71bf2108c20f8c651ba2018424b8e1123d632543df86131ade1af46c8c26322a11efe0308de90ea247ac64a8ca71c2e00946a3803507d605e48d284991a3e332c02a91f519f2035c04487bf103242d491d8d6e998f36d46f4814118ca10849998dd0828318146da8751004a351c1b8837f00c2084c90391a919f20b8c0a08e14994f14dc6f44751994e36443a88d1b1c2e1d348ec8e148ea336443b087631bf21d44663943b1c29329e8a48613194e31946c881351a3e46946f4514986f20dfc18c9213062d329e6c88de9239a47a48eb80251a8e07bc1b8876106fe476470a82dd194e082c8a48b34994f1d941bc876306fe) (q (ReplayFast.packedGroup 6 0x36640fa88c3034a21a4452921f1bba125c6dc86c7096e069c23585e51bb106960128d2f006a35ec0fa85d121ae10b40c883090bca08fc6ec419d8b4a3722097c02300fe01344b38d7b030600946978ddf0ba204bc66a8d991186125c01a84990bca37746598dd90bea1ad431d92a31176435c0ff412f83061d9c3b285eb0b8e18440ce404d80fe18540118025009a0c6410d81a50536355c6bd812f189a00941c1853f06e214d4296837f0a76108c6978ddf1b3217ac97e829924920b6c6718dd904b2309c1598243161904be012861504363134012837f06e21bf416e804d1a5e009c1849319025e202c909889903d6342a0d2c07f0c2a008c012831904361d8c0268b490ec22d1c002837106fe0674ac481a70dfa0ddc0d287b30f6205ac54b8ae120be420c6354377a5fa0b6c8ca41a7834e35ea0d2c025189a34bc6ab8d990ba2009c2fc847d034a376436d8db88633008c012807f0c2a499a184cd7b056a377a097c37f06f20c646bd8d57025e378a0eec1dd06122d9c3288b6c861319643298bd683bb2f645b7865517b904be0ee843e80ff01fc0118005004a1d9c1c1853f0eca0dc4296876106121244a45848b087a363436b82530972126c09784cd06ee471424485371f1635dc15a8dc88a6f14dc2d884211ae60ad46d445b18ec22d1c5898709047e37fa29bc0251a5634dc210846b16851336012838306e2094c5978b0d02821084266823f23aa34aa266d1d51b4112e6a9a92ba825f126c0128c41187204bc3408c5c8937009424d8c4103de30e224dc02503e207e4693448b8ec21d9400280230922522c01283830a7e0dc42968763091617842ee82530936189c3d885a509120404059837704b62dbc5b493fb153d126e3b087650922522c24585e10bba18d436e8e9b093635ec25c8c5d1b5210846e444b983de0ad44ea449b804a0e0c1b882531bb21d8411f8b6516264f1c0f78d8889230dc41bf954f091752342df8fb088931d9c3b085dd0cf910c6196905486ef00941bb8d271a7e0adc6684377a29a0ad415c8cd8861301fc937800500460c241bc837f2aa20e0c29f853506f21d843b183770f621b4436e8277117e12a21bbc7610ec644d4008919d02d6020c38787b2861300148e0802306f20dfc1848d1b24de0c5a184c53b0a6a143c81542cf8dae19fa03fc023000a00941b8837f1afe01fc167821700be0c241bb82db23d6339c0128d3307060dc43b08763190a094411e8b6f16e22a7c09985591baa343c2d1878f16d637d42b38589111a415c3a6905e86ef01fc01282cf25e2085a184c07f004a0b3c10b805f1a6635fc15991f519cd0b3e041807f804a34cc6bf81ef06e20dfc628821f004e0b3c16e8df3056a4c64597880b11320ddc03f8d9d08422ef46de407f804a34cc03f8b0d047e08f4184437798a200946998d7f03de356c0299031086237d2167c025043e31446998d7f03de0ddc6de82cf13b50dde012821f18a20de41bf8377177a10c418c4377804a087c6288d7f23ee10c46ad8df505da009410f8d331afe07bc1c1837903620ddc36a8df104ee20721bbc3771ba90b3e21082cf1b3910c66bf9213254d0c2664291dd1bd9008e011830900090fe601281f303ce348a1c2c02503e607f461c430987ce16948c042cf8eca1d84a94429b989a10946dc4051aa1a213a011c05100464804030802280eb07cc0ed8d5a806724ac49782811259008e02882cf000a00940118075025e00cc699823f1bd904be0128c39047e3152019c005059e0144011807502821b1c0128425025e34dc2e88027034a357c52b8613194201b429a853b00661b8a097c141084a07f436380250b9608fc14d82191a462d1409786e3094e327a14dc0250306230c2f58d3f0e9623346a141419c8e370203ac02502820a6c7c58c4903e6009c03a888485370504011807f0b621b1c01285350a7610940fe8b1317020864371806d1942184c019c6a5219200cc18483070a1d05060a08023004a34cc6de8ded18a21b142ea81f1004e44dc4078829108e0a6c1ec904508c612e42c291808283008c03f853f0a5a123c12d81411b7a37b4a178c848283008c12d852d0a7e123c03f802502820e140f9843118aa30a423783f9162a25342f588c3043110c621289f287f3096c4f984250b990e160128d37187231bc237842516fd096e012825b092234da12dc23f047a32220a0c0251f16312463e81f3280601d640588990282354c0c188c30bd601d20a0c053172d008e03f80250ece1d943b085e723ba19fc34286b30d9a3eec10c814100463e2c63e8dc51b22354a011c38306f209dc12d81e70045096e0128c3d1a46358c9a08c72804700942fc825b070a30e469d8c6f084a098c01184cc870b174411e849b1851096e5898b0b084a098c62c4141804a34cc6288c851be2356c709823d102d01fe012838306e209448ee8d8680a30b3c02885d3000901461fc80510eca1d8459480311b9101d66e4874b0be501461fc8005004a0e0c29f83710a5a1d84376805100ea1b340de848b154101d620f802500ea34ec0f98449006e01fc03e8d6300b6335c65f407580ea00943db40758bea107c36387670ec207cc1c28dab0862118c45290d7085a08dc34285e500ea4b1c7d140758b9e00d486b8191214a096c3868c9080a300141fc86ed083e173c36380250ece) (ReplayFast.packedGroup 6 0x16fc3a086fd04060f141e183c9078e0eb41b4819d04721dfc2a282cf0ace05044b58727286905061c9870d124e258c4bb814302810b3e4ba870d131108e61e383c907860f1437e8203033a1eac1ef823913260a144b44239847225ec142895c8473159c0c08727059e0ca46c58238859f256c142897084731c9c1c9832922ee08e47c2419d931e24cc4bc896512de0e4c0a2856f0283088c8bb40758ea201d40ce81410b7217143b087170ec6060436e89011a7e001470a818b0f620f9c29388f8828301d42dc85c50ea21d8438b81410dba38520a0c19d00ea16e43a887610b861ebc33f8371059e16944c886c502810dc62dc85c50ec21c5c36e8dfe859f16e42e287610e2e060432986ed047e34fa0cec0750b7217143a887610e2e170c2668e15059e1ebc33f89531bfe1b140ce42cf830201d42dc85c50ea21d8438b84cd1a7e060c6b381db1272255c3b189591c2a00144a189510f62152c2b3862b10ae530446b834d209e4cfc4a340758ea20dc43b08075069e406203ac75106e21d8480c80750ea20d241fc8751059e1d8c48e42cf8b8a1d8c2df87410b7218bc0c18181059e35bc0ed8d46859f1d842e185b9030606140c086d1059e09dc3df8d3b1a46350c131872712b91efe0c181db1ad6357c393823f128d01d63a883710ec201d43c7901907f30d241fc478f869e53021fcc3710ec2406449e85c50ec616fc3a0893f0e4e0f9c70b4075830606041fc80751a651d460c281870f1e0e8c3a8478f8f7e1e3c4ab8923073e250ca62894e8f1f1efc1f2878f0fb206041208dfa8fb300446e147bf830a061c3a8c751070d1e3e05e878f21011ef67bd81e71f1d1ede20f90968f273e0c11e8ea68f1f0e7c478891912021564a428c928ea3004400b801b015a01c2387c185030e0e84aaa9557070d1bb64b8870913211b7648c870912011b6e33d83a92aa91a161b2949884b31fec82b82588d03055c0b64649853e423a295c52b072d14d60788f128997132c2d3453387520942296c395298514ae471885527e9149e31594c0899b250c3848956893f1cec90c44898cba12243cc85270a66429c1b6864889130da41ba90a70a56192217ecd3d22010b2639b84cc849b065c10a41fb94fe1c9c51b40b5aada27d44fe865113fd00c6018935b078a08ac1cf837d016a0b6c0fd918c8197032c7188f51026e3bda065c0cb1c5204d478640cb826604c4726406584f6496c13a403180ca02d41e2839f07d2032c018824d22c500c61e280cb00ca00c483390650456413448482cb008241f416440cb80ca0f140189065073e420411580cb209a068c0208c36859345b4009943e819702d4032824d05c217941e2822b073e35d438a40658062419c1e2906504560e7c83982510342019488380cb287d096e33d87b080cb0e7c1158251078a00c497585e91aea4204a24917b00ca41da05ac22b00620e7c1e280b505924d6c1c341fb80ce01b413a40b5878a00c401f904b01fd01ee03d80b503f607e471e40b580f63e040fe8e3880f707bca3f4031873e0dfc3b08765004a0b7403d80311b0d01fe4909051125101ee1cf837f004a0b743b287610e2a1d9c1bf839f004a0b743b083c507d201ec3d7945d0b4a168c0b582db01d21bf4002841d070614fc29a852d0ec614ec2e485eb2a9e1144244868100f202d410b81c3224e096ca1d850f0db60bf403f86890dba251217ec685150d01fe875911710e601fc066810f172501fe5528aab1fc22a9a03dc39f06fe009416d82dd0ece0e0c29f87650a5a1d843b183c507d201ec03f80b304f609d48af82fd0bd6122436a87b080f70e7c3b08763078a0fa43d8839f06fe009416d80e905ba1d943b0807b00721c54aa785e5093e087c387407b878a0e7c1bf802505b603a4002841d05ba1d9429a87610ea2005406d816f0e2a05a42e485eb2a9e179412d878f04e61b8c4a2807b1a42112c36e407b8ec201ec24f86ec8f1f085c7bc86ec8ea30e7c1bf802505ba1d943b08715078a0e7c1bf802505ba0e0c29f85b92a9e179412d875126aa007c06580988ea3009424f821f13a11c3e12d86ed96362c5c94c8a8e8dbb32046cc88b51bb91b6e5ca8b8f27f62ab2342cae925322b9a05ac0b528fa505a340c0050ec21d8c6c687b10b4a46f422840138026002c057465598ee056a327c5df215517ce357917a85670acc3cb45f18e6e1cc42e345d3876a0d149b787ff21d117462b385470f960e5a0efd06f03be2d5a2e6c22b04ea41fc8a782508b970d14ab045b18aea1e9c1e487968a6f0e3c59b90e8899b15ec3c944b9876a12de1c585592985126e26291fe89234b7c0ad448b8f3e11f61d3877e887f15d42ae879705661e6221ec38f068a0de69c3935886ef154c07c8c068633043c9ba41df90ee201a0dfc6ab0d4e171a013c02703be014c67481be8497091c12583868613079444342b38c12447485341a98c7e06a214dc5470b1107fe2b781fe85331fe446b8258843715648ae821b01d9096643f8c930437026c32585d683ff0f04829904f1b8e1e3405c8689178d07d61c8934b03d7418458f41a78e8a4a2c39f41a58a96159ca1a858906b2438a097c54b0ace39d203fc03f232d008e0b09274800b00148e08022809b15449ce402380fe008c097804d0306230c2f581a6825f04bc026818300fe008c0128d2f1af6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ea43eb93390ef6010c82e49d588b2156c0a38573188e034c5e386ad1e5e14244c9c0050a85218e3fb88629323155c29645258ade14924c7c4050806002c76c4989880654c44c0c5eb0ef525fe24b900287a70f4c00d497b92f623ca1bbc70d06ed25ee1f583ef121e196e2a980f30cb64d824bcc32f2a2513ce43e84f292ef4dc49ac4975920e1e0448f4971868a43a24b7c3452a25132e2ad84ca92db194464948d98e520ee408b8b8a89db0f3c00d44eb873e459a179c4eb0a3e13b2013c2f3004d1ef62bf918e8a5723643de4245848a0b32063c0c702d109de1e581c304ee14ac1bd8323225511961a384648fff414c82787fe92d70a8c5cd496987da0fbc416496787964f3a0a6d3870299259633185c6809b0e5c02688e10a46212c14d496380ce43da233c03f08cd25761e5834d279d237e1e18c7127aa070c1bd8721299609da00bc3c90746157c00b47018e02237a4adc95b01e203d4566495b956a03cc5e641b984c2015c0dc41818bca19042e34017802e06020c2c0170309061e00b818685fb005c17e41a9802e06a20dfc017037d17c600b85f08037005c00d4959802e43323cdc0170f35255e00b948c86fb005c1be4953802e51024a8c0171ac1253e00b9142929b005ca23494b802e51224a3c017262d251600b93ac907b005c41e4943802e340a4a0c017259d24fe00b93aa8707005c1c1493d802e3e3249dc0171d81031e00b80c69273005c69e4885802e2212499c017272d1a6600b8698925f005c9f8492d802e4faa495c01727f124a600b93e8924f005c9c64781802e1e02083c017020d171e00b85c6803f005c00f41ab849606aa189c3130efd248e2af94b283df07c472441e383ca38fa03ac1e303de38da00bc01700e92486a76895e802f08dc00b491d8c962182016c089005924669ed8d4b202a108c732491387a201fa0ccc19919c924362af8782920b1b9c31f86e892071c94a7f936e9203087401d821691ff0c4418683868f77035c02a87ba80130154044800889031dcc240430980da0c2247dc8d3047e49ea47cc55301f213a247ac00f001604aa0c7c46f0baa063c6b6956691e3550c9b948cd9e1e04c472744f78ad613da0e5c3cb0395092e012824a86f30ee41bc414f8aa6053a3b8c5570ee1230e07c8c349177051c90448b586e6529a07bc32701ed02fe12480be8613009496b405380a60c22244c79d091122ce1d09488915f0f0c84942b386ea0aca0c1c1831185229e3338d38914b00946914895804a30e20dac0251a6505ee0bd81b4910b33b461942ff87960bfa434c3a31fd1211e0a48f9c8397515c0e5483d8af24d92414c3d325ed208ea988ba0817f183405f437d9a062aba152c37d054920761dc94ee901f1774a7545c3866a4d0a2dfc3351c01004600894768a43177492742cd804a0b3221fc3a90a410e0e1e7931a85670e0c6f541878af617c43cb41858af60e8c1e481818f420acc83a401d9986162200dc79f087d005e47d85c30b7e060c0c28187003600741d095550c9602f440781810ce201fc35883e111fe005c0cec19d1de209847e3480f830a061c3b183c9070d06060c089188ddb06cc7844181830a06041d0825101365554325886111e1007647d801d2aaa0ea4376401d803623ec482801d11fe0a2c489407f8ec2539a00ec6710dd9006e40788fb030a060403f801b003a260440e880111c6324c325904d12da53144bf481d8ab206140c0887f1992026c838896c803b060c83b84a711a9006e3b0801b003901fe47d8183103a0f1400d88d50ec6060c069807e903b2414407c80f11f500760c0801c901f0f640c086ed003b0ea45dd801c8a5714aca0947ff9906371a016c02d1d2e44da3eec5ff22811c3e2ab915c8db7076c0f98fbe8a6f38340ed81f11c8103561d48bba80370f143874017802e006c0b380d48a67154c07c83390a6d00ce3bd90a7074e1c6a00ec0110036007401986db015d00760c28181003a14cc019401d830a06041d1825100391f6634691168f7f129c6a0478f879a4e623a8c09b21a11c5e9e085a68ddb23c448693fb12311b7626b83768cff0b742d682da8b8b03b4120915c8b7315d49e9452b909a414c82782ce8a4f0e4419c8bb110ad1336850952c87f314ac1b0908e87bf0ebc1b84379821a4e0a1b8c38f06f10b3e6e394652771057e7378f6d02623cd20a0c1ff109901d60a0807502bd0af62b48ef884730434ab0415f803a05b20a0c01d1209049620684e080eb00740c28d49218200ce48288fb0522244a00ec075079224742e2807507920f0c2df8741047205041e283c7075a060c00b801d057a0d3c09280330ade0b3c49d8727021a3d2c130826302bd0b3e0c181810e4e04347a481db1e950af603a85c507920f0c2df874104720f140c182bd06e20b3c5a7893886e3060c0c0893b0e4e0ccc7d381db1f090af6a9a81410f1e004400b843b00f908e603a83c31205050603a83c711ea050403a83c9123905060a08075078a0af411c42cf850223e215ec07507860eb4481875d028a240447d8727107908e64a083c3078a25744ad875d028a043411c880528dd08e61e183c512ba0c9c14f8393075a20cc15e8822833b09941318ed682831bf403a83c307920f1c1d686dd040605044ac8943125a251c4a88727267a53c447541418dba171403a83c90786) (ReplayFast.packedGroup 6 0x5164d5814504ef29d41f783fa828b02344e389ab0fc6297c13b910f209e283c0a2828314890516485933f111a28d43fd9057260a417c37e8524811b0bc4522814505d20ea4046893126ba247a178c157011a0ba43c0816e85d329dc4d593fb14d10b3e1458a74851b22344834221852229d20a2c681028a26ac4fc808d0f0229cc2b4939114ea24d449b8a5e828b26ac4fc808d14ee0b3c522829114ea05142b48a730b724b420a2c55907660a4453a808d0506283c351875b0732051454b828d20a627840ae815b01722efc9ec8221146a210c17485c4859f26ac4fc8a77059e27e453b87e314be02342b48a730ab6446c9c884c10d4e29d43298861013630ec2eb42cf935602341678a75050a283c1788a73064b1e9c38c42f190ca2384425863c859f4e4404642998fca1eb4167427791160a6446d8a7284770e7c1518c7b1221023611d8a23011a283c53c87ff0ff225f44d5423b811a283c53c87ff0ff208ec4fc8285050629d4522827714ee233c52f8c7f135509de54b89aa847702345078a790ffe222c2b7823b05e229d4144828b0d1a27845229117021209dc1a782a307864b9c7d28cc5039247f2178d35d059f241c539423b847629da13bc10d146908ee4d583a5011a283c53c87ff11ae1fe443f93051926417c04d80e90c961bf412b917106f6278416f82870f86291208ac2a3069644aa046ca790ade0f044d58837148a0454511808d13f20a344f0898320a6413c167878b03861c9c51a408d822a288c11d8a77106e29144d583c10752023453a935d0ce241fc539809b0a9a0ce48ae408d822a288c41b8a45011a0a4c19289e129ae28d208ac23b14ee26ac41b8a45071e0e9c17889f905220a3453a89e1022a297c8aa94190f521c443898a730d32153413b93e7146904561e0865f18fe028408a83230ff2528c51a42f1847629dc1d38837148a26ac1e0868b13c20a4c53a935d0ce241fc539809b0a9a0d0a11dc9ab106e29141c7856f078208ec4fc822b0656288c698878d0d120bc484287e106d243a4875884c85e30f04402884f1b8e0f6c05c832504f60f2c51a423b935620dc522838f07821d740a2828d152e2784829904f059e070c51a90b705e2324c11d884286570e3c2b783c1074a1a2c84289e111d22014427878b28de0f6c390810906460cac9768a34906f26ac4b48a77154226ac511839512e627840ab816f01e2080c4c586fd13f226349db8a75106e233c3e88c7f14bd25ce1e2917512e52a864d5896914ee0e8c1e287c307d21eb4498c93114e525a64b487e714452a5e2ac87f911ae34946494969a94227e454b8a7312d229d41478b1913c245d451a4a978f860e7c1e2890b111622347f190ea932b106c00a84e0931b27e4511881d146a45d414789e0931732941e2822b0cf643ac52f87f92a1d260e3fc897da93629a24b9ccfb146925a61cf87af0f86522249accb7193124c60ab92888f870d243e1468b874a08aca6b819520e628d4672809b0c96218453b867b14be0454522834f006104562ab83c10e1e313cab1408d84ba0ecc149829113c227e4a6b822b146a0234511819520e6026c1d28ce51356192c38780ed14be19ec53b408d8ade1d741d9814507160a7ca2d94130caa1a2c426811520a6210c0468dc68f872c6451a408d811a1f0a48fc3d314ea246e1458a0e8313062416049158b7229d2488c80511d231aca378721121f04247d2490b8ace241e14d8a6891e70a8c1a4839f07861d846528a7314d2159c14d888b111a413c82c87fb138e31fc64789f90456283c8468aaf14e9149607480f11646288a1f7c39d11c21f441f6d35914d10fae1a2801c86c7241c479836312364fec4874363923e0d8c48f87a111e624442a681430a4a0fbc1f68a9725610d8e48883630b1a223443a890f12220fac47943638ac6005c1b1890b126a24c2485c563002e244448584b12896245248fcb13123d0d8e47989110a9a15a44c58969154216243ad8363111622346a290530ff604245528983021e3324891898d12e625f439d8fa492d3262c4888569162623cc2a68143132a1d6c4b4888d11b5262e47989110a9a262c1af8aa0931723cc488854d0ad2162444687fb162e055c58988f30a4a05c43d0898a962f24442b488f30a9a14945508a97952e379c215851a93174d644c54aa582ae2a923e1c7c324ed2c562f58402962724442b388f30a9a0fbc1f6875d02864ac20c3c6a7030d0fae07983ea961b0d240184b0ba8ea2532574c80129350f7e1a283de95cf0a7c194906289131a5424443f9866e0fe2570c56b28b52b362be892f02d11efe3df8690956b4f8467843eb87d60fbc2a384e6955f1eac5cf4aad8d360b22555c3d50e76480a553c6150ead2a961ec852502e92a861f783ed028a15a495844cd8a96133442b4a9787d60fbc1f68db31b5e4ac247bc72511ed25ee2c18016926f15fc00b49358a4a24d42589391126d25d60d982fa9223149448842f381ea0bca47ec79f0e3123de19f87548ee31c1c3b8452591e623f42ab814312f60fac1f783ed121e2a5c07988f709ce21cc43c880118ea4d6448d835f0a4a25d247ec8f3120e0fac1f7890b121e154c07984e710f2200463a8fb9123623f454fc7ad0fc92a5e0b58906951f105c03e490792f6241a179c70d05e52a1e95c862c949f1164267855b0cde)) (q (ReplayFast.packedGroup 6 0x2abe0798c1a92a7157c4a94aa5914e17c2550c73b0f7d2a5e8f9825492170ea429484db0efe242c8534a798bc618b2489c22b122529de31386e294eb01048b64a35946a29c2539c03d21dd1f562c287d494d312742d54a5f8e1a267a529c9a514a2526c50e4a459346526c50d4a35936628aca628a84944729c453690871419283e49d8931926202a400f49f9984a26a40788a2093c30d1488a464994ca192452e47d589a633ac80742ad8ad21f52073c2ad01cd26361a2898c938f065482649ab849225f24c6c335067e2f124c5d3350275260e4e28397137501365388a2b01ea2a14538804d145525f615183208ccf19e433385c6926324c400f497b8d0e456c8194973853629b24b4c4f92429257e7968f6902663f62497c3b5077e2e6204cc11f125e45a404c491f923e24ea063c3d1018d251e26d850e928b03d40264935856a3e52498d16923cd247e26e92149237136c37d4915a3662ad21c5c38b29b5242e33b871a920f19c483f48f380c2534a324ca31143e0c9c32441ef83de3dfa46dc34f280922d639087c69137454c9b482e09097065483982550ee6376a422c3dd069e4cea41bc1311e2520be0998f6c81bb006406e903c8fff502494647e18e1a1d6213ac0b31d69038607082748f97116489689448f8b229c2e347c381ea04ea3ddc6f52451199633b86650b8d1a1619786848f1b499447547038b6e492a17bc5430df213820bdc17b05ed197e3d293c88bdb17b432f433d8c320cf43ac46f38802012a2b1c6a509921b942b186e68db30ffc94646a38eca43e2345c93913090cae195840886c70d8c3dd400986c6002233fc3630e0505ee1b1817a8cbf0d8c422463d86c620ba2f6c3630f8917162eb938521a1158e32580bd0bba0e84459822b22f641dc33082090c0e36042e38765060914962eb90d12a764e121f7c7a321590fb62d285a11ff50cde1a786d8834f35d40d342e98ff6415c63d887f21a6324a11dc34904750b3e0e1889b01723f0a13bc54b04ed09fe38392bd269103561d4801a811b02344e380d5148a0cdc16782e90aba1e7c21f89ab13f209fc1d88a0f052224521a1c55f20fa116433d85430de2444491885eb21ce0cae00784e0859f29cc19b832b06860b3c507434394ea0cdc06a8a45011a271c6dd83ee859f0354522833706560b3a19bca791356035452283b504ff10f45344221874a0654151867e81ab035404689c705d205ac539856714f21e8438c8a0f1356512c53a897b14be0a144fc84b10ac629a41e38797217e1a9c0a380f30a2a1b0479a900f144652fc49f912711ea0e8494583491272068c6ed40d5811a271c06a8a7305d215740b58a4504fe29e43cf843f13f2088404689c701aa29cc174816b148a09fc53c83d500360e9c5118337135616e450783b1068509fe4d5808d138e0354539816b148a0fb453a827f07df0a444fc427f811a271c06a8a7305d205ac522838f07da29d41458a0f07a2051c11583a90ec225c41a2884d28b6413c34493950e4e034c6238a3511fe09fa1f6c2e901aa29cc9ae89f90f5202344e3816b148a0e3c1da855d12e20d14428865f28b61f3452f8689099e19bc3bd86df0dfa30b21a1c37114d10a6634490bc81c3038414c432b811a24844e342778f96215a0a2d34b21420a6a06ac14501aa09dc3d08a450f3a29d404689c7068627e46dd891a84ef29e41958a75028a51644d5808d138e051c13b8a5f126a326425889f91116413c6678a0f04560f4462380d300fe0fbc152c0e111aa22d414cc069025509de04689c70b0229e41958a75028a1d840a3855f08b20d0c4fc907d04ee29149158c47123509de0a2834313f211642af808d138e160453c832b14ea1d844d58277072a288c14c888b054a413c45d8ccf141d0d0e4d5839904ef51644d582770b110cae0a280d513561eac5228907112e21544b8428d8ce216040a3907d0abe1f5c22c84c3267244b42f580ab06fa103c204414593560a3453b40d5935602344e38147028a0d0c53b83a90fca297c06a8a7907aa02dc4c2868914d20cac53a8c990962223444888970ff61f3c42a949b14464c344a38383037e1df451a86f70c96092c3648c3f05ba1864522834f13c10cae04689c7065603560a2834314ee1f9452f9459011a271c0a380d514ea3264258888b209e333c507822b07a201fc62380d307da0fbe52290cf28490fb645988d500d20c0206ac145068629dc3f283a9011a271c0a3867118620fb4507822b07a2035483f807f0bda01048b686f30d3209ea1f6c34314ee051453487e514be26ac1f684ab095a294c1f78a2329361fec446829a87df30c4338930d0e22250c1be861f0dbd0fb61df834314ee051453486710fca297ca2c89ab0b16222c446904f0ff61e2ca4d8a230e4e28d44798a452ac60a1c04d917113c10d0e4d5828d851a415c82f870714d109de44687fb07d9051604689c704ee29e41a18a4513f2051453b822128f64b4213bc9f928b226ac13b8343148a27e41108343148a0ed44fc814514ee26aca2c91550cde0e9c5118983209e1e3434483ef09561b921f7c58b112e2154a5b434393f20d0c0a28a770746233c53a855f0efe02344e38761028e0a14507858108b248ac623434393f251644d5827794be4f8c63f4145935609dc04689c7028a0cae4af8a7885e30e7c15183492845) (q (ReplayFast.packedGroup 6 0x764799850f216622fc78287dd1d91018e1d083c707d21104a56835302422e3415580632991073e9df81ce80bf4f9c4de404d80be151c026808700b5228645089ce930700ec5b3444f93062732026d44300b61eac8ad868700be2a842c283e7286e2d144fc8101009a146c788844f03f238b24dcc82b27720efc4dc474f995a4092026cfdf009a1a1c4fc810122b63c4479c874f274e069450a405f80b616148d994430f560f9c5a28195010e2d3c02f840d00fa2d9e01c915326612d3ea2187ab168a021c5a786d722e200dc5474b4f87ce085c0ca8b458d0e27e40808b21a2b63cc2550d4432722016a0c3cfbd03b63e5202dc05b18da061a548c68d10551f562c2851b0fa912ce51c93a51395061e2c2805b0966061c3ccd1b316ce151e2068082830f15e4259805b28862a443f28547079244943cc8d1306a64c340c34a9180b650da48dc03d08151aae4ac93e70d5612c4518454793ca274c4ee89e90a922c820e7cc0b039e30a2259c40d0b0a510c1f3805b0c6a020c28d889f13be151c48d87a1096529e64f289d3210e27a24bdc3bf1409246e4f289d313d21a3454844b393b6279c4f289df133212cc3da48a1a74a28f2355ca3927ce2a0a2b0c10113f20266343915b1e81016e206805b01321f94a2185850606161428d897a86070e8446d40998b0a33ac269830300b710343558099288616142b0805b2a7648941a68aa080b70e841e1834d02c22a8402d8c0500f91586355856128860f9c5df46ab881a16145c690b30b0a510c04c95690d56228401d92609143085c20a932120fa1ec49908bc512351aae20a8a788c4726eca4d89968133161404c816e8ac355a45dd40278bfe009a04cc0990c462284a21856102420d342c2840d0a36134c67595588c4715840909443069a02641e38147074216140058c050c46134c6758b6c8ac30264a2195690ac222843554959950612c453348a180b6306a355d56912b115865cc8079177d09360cb87b11c0e228410a4099a8861614126857d18160f9c3558b6f078e05a408d8147074215843d0807f01321184a7491bb08ce2f3415746ab8742309c5cc4561878e15f40b483e71816051c1d087b10ec60e1c5a78b6f01321184a7486ab176224245a28560969f309c603424da8860f1c2be8169023e046c1f38c0b074216148b4824d0f422d3a5cccbd717792d3e0cb90b31732085401b8255186a065c5cc82150c7e01e42698b4f0c5909362be81690236047c8b4822d18161ec4450824c986f07f40f28fbe966f345c6a648d583fa07c47cd41c5838a1836069816e838b0d3c1d0822b29be42241e2917b11aa07143068201253e2cdc2e346e183a24ddc30386e0898f19cca5743038a36403a155c3a1078e0fa4a5e84c70dce1b949de85dd0c3e0c0c155893286071cd439e83028d63407c7b48eb5202a3edc7c594030bea098c68a463f8c7e180436586b080c70f0c12492950c4a345c4a180630e6a0aae155832097273cb47b481311cc92d5668b83a11a9a0fa259bc22f1e79061e1e481868d470f0c3514a75a7ca1df24a9c8a7045615e445b94d90f62466441448b784564224a6f81c7172624f22e6c22b074229d20e2c8d5038a24c212dc3c504560e848bd8bc502d2047c2e6943e84670f1412d8d17045608cc1d0840d166d08ce12d909b01560e84115825304660f140a4910d116e24f435286ad11aa1ec44a981c4966f0e1c6a68b3684b719cc12d4b438c9632e259bc51b166e1bdc20a87408f870cd43e1430386062d0a59dcb5527ce2cea04cd2a102362b342308098986b1774a4f4c338af64662031c16100c530b626d863080c754ec1d088bf24a2018c27592b7230a4db231bc5b70c6d30a660591d11599309e0cb92569837103403e4c05832e00dc128825506f641ac18b87b1039219dc6024bbf80b601f401b90b3082a2efa550c40d12b211040b7800502422a843d8855f0cf652ec48f4959881a2eea311c1210afa0f841d0800f032e3e6410a86230c5230144ac86a30cca496c8cc87b096db065c7cc82150c0e18b429081010195228601b800b032e228412a950516d92ef60058197177a3e643038214980f0034126919c97af002c0cb8bd6980b0dec117831b17bb1cd42e34bd79f32085431190c8849b09345664bcd832a226a5ddd0b317752f160558bc4849b381c1264bc581522dba5dfc1971732447c12a4bbda19229e25ddd58b14f12ec6407863f0cfa1e843584a79843a29e410a4aa5843255ac864491b87420954128867906f62a9448d81bf233515862b080af22d648825d0d49102dd29d684d8a7504a5095ea528256906f20dc7ab4b9ba9f2524a5ccc197042d2e5e11583a126da426a5c9d29f0b8d2e36605816e970b0dec116953c8b9b08ac87085cd23ce065c94f801e897b12f433e4b7f96e2404435e901696e31ae4361901296df05bc1f08acc96db493412a46418c8233c25b5c1951bb641ca5b4c01323d50e161c28c5096cf39bc0f28fbc969f16f441e4b49882e461259bc579081a2cdc0028386968b14eca6e8386951f10345474b43a196171a59bd4dd0a1e105c8634b2f95ce286a594c29f01e2525a164c6ab05911cc605b89850e6206fa593cac717fa31d46024b218962421a38ec71d05352c6e17689d69047100c2f58822954b1e445524b178a460a6a589c3f10919) (ReplayFast.packedGroup 6 0x15602a817513720fda0bac585030a05d22bdcac117f22de45f885670d91127e2a693a485e31fec9ac8a5c830b01542c5818505e226e453342f18b1601540c285670f0a269ca2c82f11916554c5328a1f0ec2237a0c2c58b138615ec2c58055030a299c9d2849f146115ee2c589c30af61f742bd85850b1a222ca3c87e295430af485083fa9527269c546ccc9143d15ee02a857b07ef162ca9183f6820b0414576465f81a6197a2c5d28900aa162c4dcc6af01a650f248bc96d13f9245619693f691bf051c605812109d609ac572458b8b164a242a4805529f2103495f4891866a0e4c14f80f52951162e026889111be2acc2a485670b1622343fd8c7f122912ce2598a92922b12cc4d0490f933633244f648df9566152425989ee91234a24a7c805491070d3446f45eb8bce17aca5a4857869e522234fc69f28991f8e8278c6b0e424ee434490531b8e02e4a37810912291f762068cea8fab47c4a3646c1932e02844db465f8d4a51822bdc57b0cbd196695e88568a8b1fec7dc405580aa196450541858a8a30640c28a668cb3548c02a86c10cb20a1453147cfa7f62972360d44300aa1b02364c29b21463ee2360d39107ef196453389a70ace162444687fb07ed17ee39084ad82423e92178ca67134e159caa987e70b120bc450f43f79f722972179c34f043904166458a8c80ab041402a84b105e60fdc54087e3135d0fde179810528860fdc9c88a850fc626ca1fbc2f300aa12b408283f7081a2962179c055095a013420689f280ab015417981050bf6285202ac2f300aa01340828b5f16c219442c6888d20ae44ec3838b5c85e7041402a804d016a0bcc2fd86bb850a2a022fdc6bb27450bce02689ff0b1a223482b913b0e0e27da085ca81274627f202ac055009a0414a21810b27221aec364410b820a013402a87850fba285205dc58d111a1fec448406393de220c51d405580aa510c9c881050d810156a2193910b1a223482b88751116413c829804d020a1524a21913d0f9e4e9c4dc87210e4e17ec34780630faa220c4e689172a82371c391810900aa042c53780bb1f4a0bcc51447d593fe26dc9e29541121e27b2360c58d111a1fec02685491566159c9d3872109661f540908fa50d82224663f888313611b064cd86c113d91f564f78a3b0fc62682031c063274627ba3e7ca8527462802364cbc327462d8a361cb2904ca098c7694105881a2a842a48105095a0134aad89f30ace162444687fb18fe2692082c40d0b0a146ca218aa1020a1b0c02680b30f5615242c2900f1d7e05bc5a183bf105612646058eeb04d242cc7de46c3a88604143d5840d0b0a013436780b30a363afa082c40d19d6163444887cf111a1fec2c284d3009a2a84a21851b0faa0f9c7e98b45201e1b0c803810520121af480285dd082a18b2082d007201e1a2408290f10d911b0e36186b9200a40248c5925c969f0cfc64d4b45935e31fc4fe423384662672559c9b315662802367c6cf13392d0e4d980a114012cae500828515052ca67da82611dc52a86a2187a1081a4e443ea48f98e1a23e20d5c5e9035529de1f3807a80bf46ec02f4a758d8a2dc250cc66d14ed280e1ca8b288ac71ebc2b144eb878613aa483c3a9120d25ee026808c92a710bc931490b84562aa2184c80d06111ede2e787b68cab0ecc32a48bf866a523a433c57316b12166a088a088efb025c11a466987620ed450b4659809a27d22f6c79d09120e9c1fa89290a521df4334892d0be2372a00ec54d071e00721fbc39b0cb204ba1fac3a712521dfa179c2f307ee0fd42f6400981ae00223eec9eb1416551450b4799814227c2376d3e717c51ab61378c8e8d572de47dc8bf08c930e9c389877c8c47026c0a7460d92521df2259c56710cd11063468a0a846731fc4f541c5a8ce18ba02fd18b0351016e10b92db04390136a21804d04660e842c2805b0e16017a02dc585288601341d083c504660fa402d822b038a2e8202fcb9b02dd016e026858500b653e40b7405b809a16143068233009a1c64a21858508820e841e2822b22f61ab402d830316aa35d4a4886651832017c450405b8b0a05bca2183a1009a08cc1e283e90e320c8c62394590212016c4fc856710b21622227c727134108ce119804d0b0a482c0b742ad8c46271202fc04d288645ec3448d8300bd096e05e8b4326b508cea21804d0456161412d803106920d3ca4a94910466548c35582ad1141096e2c2825b02dd0ab6595805e84b70ab42bc9443009a161406994f9217a096ca2c805b0d121aac2c68ce1111a286451994c713410ab6a21804d078a08ac1d08585218635e4357849f0f4202e483b89531fbe456c25982ad09621922156cfdf0b1a223482b844f055a0d641dc876d1475151e542836586ca26ca155c7271409073e50a93c51405018e4e68a85163228ea02dca71145626cc5738a3c809b16140b7944300b60134a2c83a1078e0fa42c2806306062e7c0e7844115420aac3b08c31261a0b5416387111ad2151c04c882b0d1218149854547942e29c44d98a3d13d203cc37642aba88601341e3858500c60c0c5cf81cf0f3250da04cc3bb12f5018e2c2816f0b0a0134a21805b074204044fc80990ce230c453a806305561c2c5c691a9094e4c2a155c5852886016c1d0804d020227e455080990ce230c4031851b121615f40ab94bd279a)))) (q (q (ReplayFast.packedGroup 6 0xa8c86581c88347069c13782350217359434840fd874206841a492aa81770e840d0834924d1018e07e805500c602342a485650b1222343fd818a80c7112c07e80630ec615241cf810b11be15942c4888b111a21ec3fd887501761e8485f89850e4205c41198ccd0212044434886ad134105c64d48c7f13ed02ee03188df0aca4e442a48589111a415c3fd8b45096202ec4cd891713fd042e031844b01fa01542c288df02161e8428a817102523db40c3c111021e26f20b8c7a1173d042e2a485650b12223482b904100c60e7c9c885490aca162444690571116414c66e8359016a042c234876f034627fc1a48171051e279a0b8c3c9059e522207ec54900aa05c407e8187011a28b42b28589111621ec0888729039d061e03192891b7601540319289028e152404685650b12223c3fa83c9074a161470381c50f4242fc98688db130a24fc0df94b50a2a1bdc125818705c6275c07485be838b015403193912512152404685650b12223c3e687f5111a415c445883b074a16141ae8111038a236c4c285470e420cc417d82e902790716046835d0222381c2c183c9074a07141a78195049a45bc10b880f257219f45d8945f1a8107162c183c90a8e0cc409d813d01d201bc1f39307257207122a3c9e713ca25b44cc435d934228ec4b68a3885d307b43ab40fd82e2018c2a4805501fa02342b28589111620ec5168a1b274a26fc17483b71b76281a174c29f0b85068e2b2854919ba4e941ac8de1147505c603187630b0a112c15181a3161a22ec0b841a385d2112c03180550b0e15242b28589111a21d43fd888b05460e9403183cf0a8e068c1ae81472196072431e823315622b1c1448a948c7b2ff45d38289167d072615183cf069607221aec5490aca162444688750ff6222c31e823315e605d45d341a38a8e15242b28589111a415c3fd888b05460e940d181a1164e12c43648ac906ba2b0a364c8750ff608cc5ff860fa0ae1fec6d141a38a92183c31e896d175605d457a41a1832a1d8c1d28c8f045a0f3c15181472196068c0d08939129a35044d586908c7b2ac40ba8a888c1f2eb40ba8af68b0f0a8c1d283cf158a2ea42a38c010b0e300c94b81472196183c1448b41039333144948739039243d2307c34b05122d022c3c4b10f6a2fea2a3c3cf19750ba6031844b11be0ba43d0930d07050ba61a483a500c60a8c2a485650b1222349d7905705d226744d889af0ca20a243b5909d13310ba62a485650b12223443a87fb11160e94174823314dd11a62b2854919ba05d41ac8a151bc2284a07ec06300aa03f4046444d867e286a225c0630a92015404685650b1222343fd80fd1346332450d40fd8b0a112c3d080fc889715242b28589111a415c3fd844b133e28a44b69391144d112e9b984cd136108ce0a184d726b2053c079823286bf20ec2e14337904218f2181c725130d073e8368a42831727c463f89a280c7510c031854900aa26cc0468c2b111a1fec82b8c7f1402062c541896d039e2a12119c4e706be11320e7c9b300aa0234615888d0ff63324515888f0f9a1fd4445883b039e28f40888729066a0bec09e875700de07b430a833713d1073e02a808d136630ac44687fb199228ac0e7876103162a0c4ac83a1111e1f342c28c8f06922c341518b85060629e41a386190eae1d6439086fd1f4a4fb44b541cf939e22840ba8b0d142d062e4d98c2b111a1fec6648a2b10ea222c41d818b0f5630c453886fd266d062e1d089b3150a151c84282e9032a285c191834913d21b2451e40cb88de386204cc72f271d018e03183a30132237c94485670a921624445888d209e1fec62d80cb09622d143d581cf13420fdc1198c4729120c1ca3140cb91be026494485490ace162444687fb00aa073c4cd818b168a032c069888b209e316c4d08871051e1a249ec8998831715242b385891116413c62d89a11336223c3e6888d0ff60e8c2c287ab0e1626641fb823329122e7c191899f29fa062c7ca87251f161464225875703fa38fa0e7c7fb18fe27dc43a87fb0a92135c079814f27de11a427340638132159c2a48589111a415c03181cf13360a969d189b0839f1fec3078c7f13fd018e46f85490ace1624445904f18b602642a48589111a1fec03180bb121e266c36989fe8133237c2a48099054a12c44d78c2b1116223482787fb18b6332451c8a27161a073a0e6d17b20ee17340e68664854b4a2446f809905490c0e4258302854b152415285670a92161c445904f053221c2152c5670b0e222c827888d0ff6032c3f193591445073e9368a12819726bc843899c81334a242a480550b0a032c25582a50f5619c40e786e50d1220ac9058098854b032c46f92890ace15242c4888b111a413c90589b90c1e2aca065c8df00aa161406581cf0f5616143a1851529e9073e3d58b9f01fb145408089f91e69032e46f92890196482c2b385490b0e222c8278c5b24da2812065c3a12512051c02a8585039e08ac35180cb0cda24cc34c81cd20ed032e586822b07420f1c0a3909b1a2e17341298013299a0e1c8bd890b05fe01048f682a5280a03f436a80ca839f237c2b385490b0e2234445904f20ae0e840e7834913720ba4559d26d133926e69368a14839f49b40e748df80aa02323f1c35926dd1f7635e87568d93044439489748b170f0466e43f78e4a4e9a0bac3bd19b9) (ReplayFast.packedGroup 6 0x29b204ec28514d9021e043809d01b20234111812f098615345ca8c2b0ce622343fd88751846135c079814f09ce026c58940878b02051c1468086844702342a683f681b316040a38237010e023406c81ed950a04beaa38a7081b3051c2c08237010e023415083bf0eba088c1cc854d028630ac41593a7025e222c44688970d1e1cbc32b88430ff61f6c0f680d902a10a860468c2b111a1514537409d8b0232c40a3804d010e02741508b9527f62e3a150c54d0ace4e9c9f3872105420e740a28b75095a2dea150cb7d095a2dda04ec1470b02013404384632a96088c1cc84ef0a9a050c3ae8567077e20ac9d393e70b121a3c391888b111a210c3fd815302a2027407588210542115c9588fb909b109261ea8c0b18662aac39d812112fa0d2c124458b8e4a50d2043c55f074e45543eb9419010e1f2c01b919685370a6c50645879f7229ba2a5c9b306e229c22a4c1e503fa3a7a2a3ce671cb914be0358126859f04c4793410391ea040a0e2c37d12865112096c56b059d04163ce812d074e02dc0e2869b020913c626b84f08a3f0f043928318893f0d24151954f0c5e18e430188ae8913186448140f98e1a03e4a4d9099276d11a61ad907a8897043419a95608607230c3e9830286e71c84553435f93024a321aec6630cea24e219bc37306f60a9c03241c58f3a2ab42f6412d89121e740e2812d0e72162a181c39529550bfe1ca93250e1a521a17ed32526e2230a179c22f1c15045e2b6832f022e1ca49bc835b0ca905fe26b837682fb05f40bf8842858f230c9b8932a857b0e9c00d42af92c612a20e6c19520e62dac2d69152838f1c4449641a784560f141d087610f562f0433889071862522429785cd16aa5334a4082ff10890666392856b05e649b203fc203194a17943d683a30aba1d841e2822b1166096c03f8313058e19944a59077039a071c157800f299a2e5a0bac3a90cee177c3c14159875219dc0cc410b9fa23aac2368fd8820b2614085874481eb0d746644063a886007600e81a50f42018ca919289130a1c8407a88df0aca54b4088888b10f611a207ac063034e28c200ec06314ca018c0d38055011a0074518854b2a5a223c44b8855163e1f3445f870717e100760318a6500c6269c03181a7003a01540468a3101ea0cd460c952d111a415c82f86fd1926192c3fd930501d221fc04d81051a0e02d2082cc192a5a223c3e68a6313ba1ca454c40f5834a24840d28055011a069c03180f505fa04142b293a5060503d617e8be915de152c0ba82bd02b22e7444680b920ae4e442f980f486070bf45778b0516021ca419a906d11024e82082c51f0606369a07acbe914720fec5b9401d834e018c02a8105003a03d419b401d931a112c2b2835f17922adc5e583af00390d7e2b28587053e127c1d7838b06be213224fcc8b1581112e2a38ad2820b069c02a806308961594082849f0a9254ac2c3cc8b1571127e5e4849f156d15260788b511571112e5698b0317aa0fae2b48c8a85fb04440878aee838b1e7424483f50b660bf20d3c1a500c6015422592890a92269c2c7854d0b0e1594615888d0ff6069c1c7936107d60ec460b829305222e1c1518763117607120d3c88d0ff615ec355857b0b1e2fd41518147079e1d8c45d81a7174a0a2459e458f8f3a122405b89850d36162e3998939125a19222c3c57b028e2fcc4908c1d079e0a4c1488b4b034e2e222bdc763074e323c3d090bf069226143238739127224a432485e91bb51526225928900c6015407a89a70a9a151ca96888d0ff62a322a3c54d17e62f541a2852d26e603c41d887fd17721fd44c540f5834a018c02a85850f4214540808f350a8e2adc07a8ad08a8f03c40798bd285fb1a6c17e44b1a72206920d0c2a303420e94307444ba88630640d2806300aa0234a96888d10ea415c94483370962112c56b83fb154602ec07e86fd01d241bc568444b873e0a8c1a4844a89630a8c1a484b127222b52258c39f089731ec532433798320154031808d2a5a22343fd8a8d089506960318a6711be0cdc0d2945900c6298c2b3952d1116413c43d908d14161c94623810908d341b452e433791be548c2c5806313850c0e1dc87291715026662d811101310bce475909f20d90696a9181a500c601541798ad306062b62179c05500c60694179952d111a1fec2c78853155d0bce4298c1e834b548c0d242e985d21fe20f6c75d077e4e9c424872b0e5a0cda0d2c0632512237c23481a50ec254b4445904f03da2fe4376926d05462e9445d857a83db54b4445904f00c61eac0f68ad918b62e7c55c41edaa5a22343fd888b209e018c53380550b0a14543d583a700c61c949b7926d206a0d643a19359069252245db41a588d229040f68ad915ae1c940d2870715a107b6a96888f0f9a1fd444690570ff6222c41d904f09623084982905f01d21bf45918beb02221ca419a813d05f61d5c03781b103da18541798b388963415c3fd8c5b26de0d640a880e914ca417c37e8b23146111a6a96888d0ff62a4a225cad7099a2ada1aec0f1067e4b82174c87b20d9042e05b8695220626141ea81470ec61bbc37b8c31070e08d46aa810a859f0444397906c83971a940e5426f86da0fa2126c3f31e2d08ce3448966839f0a2c54041c986964b9a031ccb100c5069e1d481a6838b0f540a383a90546432c0e48b24834f)) (q (ReplayFast.packedGroup 6 0x26c44a289a8854315f42b39289002e0a849b987f90ff6413c446908d12e515fe1458a428afb0074944801713660ca61948a7087d72c244a28b0687371994672401d803a510a187ca6d052227da026ca451485007600e839b1b760e6c187801d803a0e6ca38804d2722015451389bb13da2a84514404d809a00761cd84bf003901361cd947100990c3e00e822b07420f243b1857f0be6486435780d120ee229c45b88290f360c3c33c91a287370fac1cd44cd935215f44cc43eb926e018a1cdc3eb0736005c4a287e713510fae1cd801713620ca4537439b873601361f58663009a13340464663809a023447889b087d7198c1f587e713362a844cb43eb939a0fac4d84663a722195e54087e7135d19563528cf48987130c3e541279dda47aa02ec05d024d19260bf8a6c89cf189c27345f18cea198c2f841e79e8a079c7a346478e4a1ca45f2463d8e4a1ca455f462f925e2ebc1db8be48c4744b4354460fa85a0e0a259c72f0965183619f87e0813315ac04c46038aa64cda2f6c56b27950fde1d183f6834f233c0d345eb828e244a0bdc3b702f508c611886b08687051c48f43138752226a06ec14901b9029e3b08342814b1d941894003814e000c0524597aa163e2a2c6c8cf0f5617ac20145878b0e090474c458790ba3e422bec70d0679130e261940c872f2af41cb8aba8acb02844f7405f80be4a922a0cf230572402a1bbcb4314cd0c5e2cb83168653526c3fd888d162e0dda17fc0a1053e0ca417f4303853e0ca418144b38f1a316a24fc7270ead115e4659188825f150409743fb86f228b21fbc7ab291105c60b88a5c8317062c52042db87325582118c6db1b7d01562c2805502dd07b611589c70cc222120d0c5292701066e46a92fe82cb30dc97440fd834203f2070c19b2439015603180550562443c1cd405580aa510a032c14728550156158839b01a6018c158839b07a203841cf83e9028e01541158b370cf235d4032405582ca01542b294590b1222343fd905703d9059603182b10736311c1cf81470ec203842af877f00aa13bc0b2940081c3018c158839b0b0a038425f87b882a3066ca39915281c30ac41cd8c4702c20ac41cd8c4702a20ac41cd805509de03841a7839f05461f1c0e18aa904f208c49418b0a81c3015427782b1073605441a78031073e0f4447a8d65224e02b407084bf05be46dc16d85851a5a1ec20a8c3e705620e6c62382b1073600c41fb839f02a20a8c08c945128fa51d48db848d22c232a4955415185620e6c02a84ef00620e7c1e8815087ef0f9c158839b188e0154255858d111a21d4158839b006213bc2c28515073e0f440a882a3093e4e6ca2887d5113e51d44ef89990dfa516499b415191ea5144070c37b01c1015604682b107360544887805482a3237c04682b10736034c0a841ed87ee07b422b83fb0b0d054660582b10736510c0a8857d0bda16b438c8fdf0b0a103428d80830c6a403c7378d5120510546158839b01a615f4a2182b10736180c2d68c0b12f61c64255858d02a222343fd8457051e0fda0a8c58d111a1fec7ef81510965180e2be85ed85620e6c2c284bf0f6115f6158839b01a6157c3b0857d05620e6c1e88147280e116486f45ad873e215a0a8c15101e62cea0a8c4b302a20e6458793e7163912ce2598a9a8b1f08c48f3458b8b6e16cc3a445459a1238ca29fc7630afe4832152cc7f0549139e33586e886cf0e7c1b344d9811e007a258c4c3251912b61d391130c19117646784b08737005c9444367869e4eba043c3a10e15005e0438367002e11744bd8a17133a5164615858b111a0d641cd445d942e27ac4ce94590ace0e642c4888d07371fec1cd4017803a160c00b8a15133a4fec506439ba6b228321b3c0871962281a0d1c71d1441021e1b38583010e32c450d899f00c6005c0d14367810e0d9c51583bf28b22a445134367810e32c417481a5119e286a174c99f034728a49fd8a20834320dc09b81351df5061610b8901035d03f671a8e53026638ba04ec2e926b1021e04e8087288651644bd858300c6005ca96888d10ea061407e80bb01d21bf483789a9034229ba0c2c97b28b254b4445887b0aca068c51d818514dd068e4bd94592a5a223482b87fb111621ec41d85650346551c982887f20be324c51980e901361bf43258111066a1ca468389750735068e4d089a9030b135c088872909e902760439443030a1e84490809d15020a144ff409d9242115c0d193fb0139068e14289ae830b021ca218921073e160c05b89850d4e1c8422e832306920d3c0d18185002e12b422b83670d7512b64ef828914d911760439443073e0f541f441a38c120f540a381a288af266c4fb93fb13fd0fde54089af18ea29b21cdc9992a8e277a0a2c7291479021e0438cb1136605144d18063119e0a861df9459152226ba111c335269d05164d98223009a0512111c223011905162b389b113360e6c0a289a884470efc1118fdf2a59088ea58888a83db26bc4d883fb133504be29f845c81b31ca45f64087834a021c09780d903da02342a68c2b111a1fec111839902a20a360798a70844704bc615888d0ff616040a38761140229c4311834283db07b404640d98a9a0efc06c882b274e1a34392897b172104be0268b2b009a15341df80d910561a344fe40d9877e159c2a685891056223434687fb1f72) (q (ReplayFast.packedGroup 6 0x17cc19881b306263ea421f8245248a07ba21fc011062605dc08d8b9b019e42cc33184b5066217cc0d98fa909de0a2421f85490f1b015408f84cc8a9330c433882d304a90c4e008817702362e6c2f984b5099a13bc144843f0f56054602a811fa7f6160208dc4cd073e0d3c0ca94050236026ca668013023e192c430805508ce0c4a08fc19504a62424a3e9168823707344258054819f0e7c1e38349161a302c09082a326221e3c06792a90e020654662940508ce4722008c58902ee13341cf83c709de151c0598c7f1002238c008834929f2302c09093110f1e17cc06792a9050a10fc38587ab27460152008c6630a8e0cd40bb84cd18fe200447193a300aa1ff43e680a1073213bc00885f3050a10fc3d580171d5616043ab834f19be18548598549096900463b084310cc60eec0bb84cd18fe1fe441d839902861d741cf83c7028e13bc62393630236047c00f94fb053a45641c38011087e005c6c2401181420a3c25a834f02a2005c754861100211dc614885d080a30e3402883da8edf19d44b2470186961fb217ac701192500261ce82f50ade1d7400447679ee239cc0988f3a8e9f3b7c71084251dcd03267c580c91cbe390a3a4c55d02e91ce620b84110a2d0bd62b782f48e673f3c7ea846d1d4d1a062d5951e8caf4e14202905d121917b62f6936e8c934d2c38388dd10ee180a2e8c9af020f10fc11c8a830ad6174408389cb02d629241c7860f868a11ce39283bc847308e45408107139617444d783d5057a289c324843f94da174411c8a810aba041c4e5808d02d629244d793610ffa20d42398a830f3e0f5421f82bd224a27f45138891147111ce2e88107139605ac5248a6d135e4d843fd884f12e10ef61da9138847326bc9fd8a6c820f08e4083865686331e9c89241078d0208e4083808d0ba2080c37e8a6d0dba26ba083c9af047217443c08a83103a28e453683c3067e03c41ca85d10ae2080c3d6855d278617941d182b12936418cab084730e364f943fe829d0212041c26d87f50636143c1a6851113ca0c6452b4239877a28e411c8b1915050ef61de8a49144e08e454185d10c1e2a0411d89ae8c1f1eb45cf43bd84722a0c1e089af087a29b211cc9af0ba20ef451c8335242229243c08a81073a08e453643bd877a289a245c55d091511f62ae847c877b17441e782bd15020ef452483b3068a1ce21dec745139617443d389af0f022a041cf874914260ef43998a39224a0a8c1a4808d0ada043c8d080e90c1d1cce3a2873313951d2619285d08e8b05ac2e84739aa2629b2399c5d10f022a044d7839d021a0cd4ab08a6c8e5f12643489213092e3502396c94d2972007a362c6c520391caea988a968e4703cc3b845cb871e172a38ec3350e3900260a1865100111c7639383bb0e0e088c234d05b08d2231a2f6d2dd0bd91bde2d584e08ddb13042ad87ff0bad1b6e2ad928c8a8b15147a946d584164ef2369c4cf0dd11b26038910d07020dbc05e864b18a51aee95e876a81ef198c2a680f708611ac61a2801c8d5b17842f386e88d570f543de469b80aa160494c84cc82fb01542ec84cc82bb19442ec4009873a25b42ec886111ae00ac829817d02b600240ae469994ea2dfc35f86c7206d1a3e7be81e51c790dae1b592ae83f71d849158954802f005c0fd4267802e099a331c017146d17ce00b8a108ba3005c53d4589802e298225dc0170975161600b8be68b03005c5354569802e2bf22b3c0171391153600b8a248a8f005c4fd44f5802e2cca266c017135912d600b89e288af005c25a4431802e29fa1f5c01718210e5e00b8a5486b715bc1d9832d021a10c4891835b28a507c60f981f118a10e4e48584a729a90ca6069816c86330d1c5ef427b8d320acc13d41df8632077c3a68830855b177491b42778eca1d9c2e3424185120a1c52442158f2608fc1208e94839f1d3c37e8889195a409a0dbc55108ad06962a381a5200a10847fa41a5884a460a0d1c1a316a61c2459841a38e0e1c3459a4189839e28520a2c5730a8504e61da936e80c72f645ed83f317a1015600b8a7c809b1c940a2401d948e005e02a8139002e018c2b3804d0345005e09c80632512051c00e81a50a9a159c2c4888b10f6013400b8c470312023420680050a1215f42af8a28831300740d28567009a005c5148c470212160422c81470ec2157c2a184d50e4a13d209cc04d133d018e1f5804d8272159c645804d1fbe04e42b38589111a415c03193e7072d04e6026801d1469018e0268fdf00c6159c2c4888d0ff64dcc0318567009a04e413b8ada8273013403185d11361018e0268063002e23c40468c8b0ad253e410a4063803a2b744a28ade809b5164194804d0ace322c03193e71575018e19485670b12223c3fa888d0ff6222c829804d1916005c4d091df0f864cd4156404d8652159c2c28c8b036e516419485670b1222343fd85f312f60ca42b38063002e01344fc899b119e0e4c4d789a9111e1f344468833099a297c19f8189027117ce47894590652159c2c4888d10ea26a452f94f2865317cc00e83288be700744d9457d88b2476a1f5c01d1455085600e83ea8273223c3fa888b209e0d3444181c3021204e410a445da82a26fa150c40d01190a6ea7c808c802f4a242be85670542005c4ce93730ff6223414d42a18afa159c94480170542510c22e9459190e) (ReplayFast.packedGroup 6 0x4200ec3b500a10046003801d002205ba00ed243220a00740038509034a0c1c02a919d101a1014002814480ab490c882801d000e069418380690c26075410081d9219209740ab80d302d627543a78055019e030c01087eb21ae54c491f85d106a20ac42c3818d1f2e3e2a02ac9d520890076183801d000e06c408480bb019a01540b58a3e80ab0c1c00e832300a9033608481b1060e0074034861303aa432410090c7218a296c1918a2f019a0374a378807107e1c9c17d40dd95d62a2c5738af8819b0c8c1a780cd15e21c9c48a838907220e341718aff15c61c441cd40cda8de201c41f82fb06b60b2a05dc323002209342b483eb0b0a15bc6be912280ab296c5178a51134a0eec1b8401d860e42cc003850d2431001e18385132166001c90c90d50e324864034830721da04a486183e72a42540a003c0550ae6490c8828ca108a20c1c28980690d92001c3b0855d0b4e0f9c095812911ea0d4407183a7028a1214473400780d21b2492191051942114402a80070a260c1c046801d0176126c449812b11ea53348bc82550b1602d402681e881770154921910519421144003819e803b490c8828ca108a2001c18390b30c2601a42f38183025604a496080e303ae051425e400799420c1c85991050caa48fc3d485e7060e42cc00381292582443c90593f30039015618381b10646023408484310966198a00ec3d10d3e09ea00bc16f02ee0f1c26680bb002e1534066801d0a8e0e841f487ab05a900762668017023e08dc066801701761acc02a801d07461eac467870b0d5602cc0f78eaa819b005c2a680bb0d66133419183e70fce015400e88cf069a162425a855719921ff441a87cd0202233c26680f1072a03342a380b30d563a42066cc310dfa160416081f30c19005e05d86b3099a033400b8583185e1e941b38695130a12d439080eb0cc6007419980dc81d70e7c1518349285a1a2a00bc0bb099a005c075834907ee0542075c4cd01761acc00e8431034e198c99f88e920ae4d242c04017886217cc07b88eb107e005c1918349069e198c25a81b323861af200bc5f3086203dc475883f11d2415c3fd88ef077e1d741cf84cd028604142ac839d260a31ec3b680ef01d60a7415187050dfe21243318017044a089c19a817a820b02ec359801d057e1602066c39f019a501407480bb0f561a6a07bd26d0d7903360668431034e03a405d86b3099a0d243318017003a0eeca8840dd873a0912066c0bb01d2041434d40bb899a037407b80bb0af61e8433189850b020cd407980cd237e05f47f280110a2905f63d085d1069e0b448e784b50f2a47c430c8f9b03ee39ca066c7a10ba23c4c1a784b50f2a186479d40bb899a0a7c02a80f7099a03742e8817d260a033432987fd0dfa151c3fa80bb0cc616fc35e40f7899a153407b82d58fce015207bc0dd0f42099a06ec58101ee198c21881a70ba213342a980f3057e23a44648ccf0be60b542a68b0d173e151c3d88e8926e2037216ac33f0e1a0cf43aa88b509690afe26680f30aa61fec43a90572692015415f80dd899a154c06e86fd20de1af206ec34905460e8c3b083c7028e2c8ca3a82dd237e449c07f8ae519fe184400882f50e7e31842e081c3198a037207bc6bd0862069c1dd87270f1623ac3e6883f05ce1744277874309de10c41dd872705ce03dc19a85c3238622fc088839f0912240c14e81b10dfa12d430a834f043a3d542da82de857f33242a6429f81e61602117c7a9115504b60d9812c803b00740bb41a78ad61af2096c12d1082470a00ec5d1003a1eac02a401d80aa1b142e8829f0b02198c2b38105099a10c4079801d0a8e3ee43fc887b025a1af200ec105078e051c33183a3186219c498681a716aa501438880170be608bc1a782d50b8e12d4370801d0c3e06cc98586091e0d0a7e2e888cf0cc616242a684cd053e0c9c07883950aae4f7c3fe8835057e1bf4618854711221602362c15702dd13d635c86c485eb16dc8e341ef867e0d1c27a41e5914a079444a41e38d120bd20edc1ef03b6078a0a2c55b08b2051235ec01101191aae2c480a109991a3630293d68cef17f491345fb9346290c9fd8a4a8b1b544c4d8455fa34e3d022a4c9b1136626a438e89a08a371af479d44ada3d64b6221fc6e725a50cc6343810113f2456c788431390464b4a165cbe117dd0b267f2882f1e6909361f587270b09046e20a892a8023046c02a84cd0022047e2a694c50b01046e008854d099a05dc08d87a10f5610c42e885810e1a2ba447788d110f2088c47c86630a4653e466785f28237004413384cd002215340788101081a00762c088cf0b120e5c28d858d0499004600e82cb0592047c00894710e8a046c2a342cb803a0b2408f8745099a01542a3886511c21f447dc8580803b0b2408f801d0ba20a442a342c9823e0044a2586ab27221c8400e86b100aa47ec122d05b0b01047e008878d02ee1e8408f82c90959047e3d086770e61033e1e89363159900460bb8431002213340a3811f00aa1d842af857d09aa033c0a384cd023e01542c080f30aa6157c3b0857d09b613541cf854707324d643fe887709d21bf43c184150edd046e14285f2819f233c2e884cd20fa19ec2c086fd0596154c07985eb09d217cc43983bf0d1a413c8bf87890bf6198a008c177078e051c00880cf0cc6046c5cd90b3096a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc00b87790cca24b41e989f10ba20a1450341c1802e1e7c2ae85750ef607043bf8a1b13460da41d4879713e20a7c04691250be228b417f8a40853f005c2ae879f0efe0ea44f8857506d21e5c4d181c114361dec17e8303014228b41ae8a40853b1bf4386870714360704525429b93320a1c4ce424193b2090450342998ad611ca14bc41d0c390a3e20e84ba84f7107422b402b884e00aa139c423005509c6210802a84db107c015425d884a00aa126c61b0055091630b802a84730f343964229883e4a6a113d0450e5508961da85ec8443015c33b41ff88661cba0fbc6cb055907ce5d1862e83df054c1fa41d58a161eea0e1c47d002d07062458016828b0af400b412584ee2542066c0f1021a03d428e952a818f08fc2ea8261052e209c41288b11132124a047c22b07420f141c34049811e01242f78017018e2f1c20540c7802e15cc2f7804922f220348f9842b0852169c06381c10402184c18480cd0b8e049498e8791093a44b40e741258bde033446280170ae601248bc880d23e610ac04781c104020c2424e87cb129e073a066c0170ae617bc0249179101a47cc21581c1040245142e08645024a037c0718176818f023c01280490bde031c205880d00da121c2c78017003e15cc31884df03522f1a063c0170bde012420585730bde01248bc8025101a47cc21584290b4e0c240e081c303aa09b4206894b028a1be426f80cd2852031c0b641d588520252047c08f0bde0124012880d04e6075413588c52626184c2e3893d03d3137c0ebc145002d07560478271118a0094024880d0bde184c24180d3242a24f426f80e503ae364c64e839f02d9023e8f9840d004a012440685ef061207048f98201118a023c0ea92150856451403681e900324a0427086f1039d07a600f80df02ed06860d090dd091e143c22d8bdc83ab10a424184a70129023e4628025009220348f984290612023c25381d50906025637186990ba1023e024880d216607a4186917d118a00948f9842908560704100806d0612007c04a88ff011e327416b81ce811f023c12581eba46a06362ad801682ef05dc0c641e984e20c4485941d789be129c3e2417782ee15120eac0e3242906ce2cc89688363129c37341a792d2106a0d2c3450899067e1a28a40831b23342a2417d834a1144015417b895e00aa0bbc133026a38aa0b7c46f1f95056e48c802a82a7157400b41518d5a102a026c04d01190506335892b04ee53da09dcc2d125501ce039802a820f1ccc750846b1d4504161f9802a81df0a4c2e840d183d63412066c3e107ca0e1a05cc559073a1c1c9a584d711ba238443b87d109ca054c1f8875081171c1c938402b805628fc1cb816b0172022c52940b993820e5c066878114b60e5c3d68b19017103364d2808b14b231d4528408b872e022c0b589c081732e7c517408b817228741cb80cd0f021fec0458a5a819b29444d2928514b102e605c83970ffa1fd406880cd0f02296c3e682030dfa05ac08288f715f5034640088e320f22692066c397134a303c5a7810f01a102e6066880111c61fe48279053072e269408387a70f5a41e46098c1501de28bc0b58aff1b8e31ac9dc93bb01721c843448bb522f625745c1828f168d03be82980ef072d041e1cb89a50ffa20d40838a2f15ce28bc4d28a030dfa1c241018c0c820f0e5c0b589c1072e0ac418c80cd0ff2269452d810702020e5c4ad813b0d0e157a09dd04f2772329410193e50bca18b428d40cd934a527452c82b102020e5c4ad87af26ba233c06640efa3be03460b58afe81172c6404540bb8276148c9c487f28147116426085730d5e486425480d11885022e4888a2e8057022c01590948117269401583d9071e28241d880a314b212dc1418a1d13e6022ca9c40a3805603bc52d839704720f649ae80ba811704540ca8685145d00ae1cb808b0b7200ac1488238811703bc52d402b81de296c1cb88fd134a0e5c2dc802b14b215644f989c1047208ac14989db0a4e2874839819501362474826402b84ba03bc1cb814707a227cc52d87630b7208e406a89a5159e29640a1875b0fce287483388bb145e0a741d78b1f109a213c42187fb20ae21fc9828d05192600ac045864d0452028a08fc6730da504561a5822081df03bc0a88a5881df03bc90740f7a6ba133c33781130f52248c2ae8573098503be1da89a5022a03bc6f283451bfa1c3c07b40ef872e03bc9ae8a56822b0e5c2ae80ef098227540088a4f17660a0c5c040118cf60ea4008923081df0a4c4ed80ef134a04541cb909513aa270208ac11f02821fe442688d705223f7452c89f3064621fc982905f01360adc08a414183fe0e5a08fc397028242541488fdd13e60ea433d94d70456094c0ca93d0822b073450e40ef876a03bc08a8a2f065e1c9c4d2838f187e0ef4426851d209e45748bf87891382379414c8a08822b42544d280ef1382174c14d40ef963228bc84a94d70ade0ed41e58115038603bc08f884d20a6413c9bd815b18d60dec8f740ef867203ba0a8c3b5068a544c528412b9e823d0c3a58f3a823f504ca5b838d16c90416a0a808c81ef26942a98c0881df0a445b240eb8a5214c206ec5710e2d033e36089c2819b02cc6f28e908187290c36e8a1a8177216451f4069a3e63ba202ac3350e0e11a43aa40518ad6183a008d28d0156195a003c007081a) (ReplayFast.packedGroup 6 0x7fc3a6900d0c6e018c121cddb09d507fe32986510e0e216a0f1c5dd0bc2005c36d85e302ea3e2c3a480b31fde04fc758402f804e05d42ee85df0c4e18a401787b10f720e8c0ff8fd2805f009c0ba802e827f11c406ec24313e900be2d28fd280570da49a64027805e009c01582090bba125c06e826504c23f0206ec02b0932082424b8279027e078c00b8bc7141500be017802b0c524cca017c02b0c4e03740178027027e00ac10482130bc607647248e3f1146202c44c8221092e39e2017c5e31f2a08247de802b047e00bc0b9c497205d009e01584990c4e009c06e8eea804f18a4313802b04c605cc104919f0932178c2e480dd0b4214647688ed71d9a140411f80271de5098e24c85dd01ba3bba0b9c13f0056126410482130bc617740ec8e1f1c3a388c451880b1172125c0298e24827f00ac2f085dd0c4e037480086270bc200ac06e85d10d7225fa06ec3e70b4a05cc3dc40538d7218ec13185fd0d2500ae029802b02ea084c2f0919f01ba395478a81311eb10376029802b02ea177431485b3027e037415cc2cf061903760ba820900a6467c09f802b0bc6084c2f082e11f16177c31485c903b2234c11f881310be03741fe85170a020ae427183d085733c0c77b80271e5504fe029802b0bc605d41098f8b0bba177c7308e631c5208fc15c84e310b6037606e801680a7178c0ba82130bc20b847c582090bba18a42db81d91cba3ebc80388d3101622640299009094e3b7c0dc875f05ce17fc8069173039100ae31491e10bc21774946862905f6001409f802a85f713f42c8413f8bc617742ef862706de0e0405e878304a602d2015c5e302ea084c2f082e11f16082419185dd0c5217240ec82fb04fa12a43618461027e467c0158ff11caa0eec7ac413f9f663ed435c88fa8057467c0158f631c62128c19c402b81d218541de802b10c604fa1dec3bb1dc2405c02985fd103247e486b8eb3085a00fc5e743bb80b208fc47d9597004e13d480f8501224109f6534851683ff2434269417383fe05ca0f1c6270c52118c26980dd041218a408284970932168413c8ed51419037606e84630bc217742ef92870e9202cc2d18eb881bb18a410985e101ba16642ce81c881bb18a408283bd0412189c0f185af01b9078e3148105077a118c13e820902ea178c2ee85df0c4e18541dd8c350b2e4b4c05a89ff133617440f182788777467c10980b30776456c2338f291cc60f460988f6684fb18a408283bd0ae6118c10481750bc617742ef86270b4e1ecc13e92d3186a0eec8ad900a81bb00142b984a712c64854a8b82fb0a1203743d9910b0f7e4b4c5a48c34877b0c8c1a7834d14de456c5198a2113f215549be43bb88ce4d421cdc7090cb10e5e3cf928686f7189c2e8436b8a124c420bac62702ea1742119c2711cee168c734417582ea18a40bd85e10bba18541bd836b134e005c52e87072692235c46e904f0f9a1d643a983230e4216c45338727146205ac4e193bb277208cc505436b82f6005c255836b14ba1c1c44e88dd0f9a067c3ac437b802e12ac1bd41758c5205ec25585e10bba177c0ba801704061b6c5324175802e18a40bd84ab0bc217741b5837b14ca15740ba8389852227d21bdc5e10bba1b6a1b5c6db14810d9e6db825d1ba50d7e1ae8e531fb209748ea8fe686bb394c7e882711fb10d6e6e98542867b1e7c89243399eca09c47ae4333868e01cc09e43279fee09cc811431384e23fda170cf8b263e00d472a416f86960b82083c73302de041a188c38f071a266a186d007234a3d8a065ce5d019639a216fd02904ba403a0e4cffb201e09c4737409582a6005c2ad82df07b205b42ce85990b36048460580dd094e1cf439a94f9012a193c0e491090dca17744998633016643f41a58345021507261518635069633149694095802e0b7c1ec859d0b32166c0b683cd0242302ca7c81c9094e05f487280948393129c0419225069607244c186d5087d0b7e00b859d05be005c2ad830d221216647fd430d86220c3416f80170b32005c2ad816d1816129c37394f906263fea188c59b002d0c36186801685bf005c16f830d8b3a2e7a16fc0170ab6054c16f830d17e24fec5fb430d820a290a184c5a90399079623f81e48227555c08943038f3e13042ad8c5f06ba0d7c1c142ff894e02da17ed3fb13350bee4b4896285bf2b0c0828ac085ab121c16a42d7820a395a16ac6d702f9071e0e381c285a300dc01d836a859715cc8ab925e858f05e42fe82210c76206440f867f259109a631d82210bfa09a490242c180c247b213dd13124a609ea0a6c38f0299070626881c0855b0ab450a42bf82fa011c0bb42bdaa7620f215dc16b002d0ade4db89f70a3e2802156ca0d133a282c39189ea853f32a493f8d9f10710a169ff8524849b44fc21c8866814b44b43be80a4845f01cc66f41c18a2208ba061c24d0ead006e00b879f0382023400d8a4101860aec27683fb137d030e0e0808d053a0e9c06189a280370704046801b074e0ea44d18a1b058e27c200dc0170382023426b801b09da0f5451688d9137d07064d180170f3e449451681c10aba0a1414f86ef0be200cc3898b2e853f005c3cf82850fca27c41cc9125145a261422589be850b005c3cf8a41050a26140b64285802e1e7c8928a2d0382157437782850066429c38983a914360bfc4f842858dde)) (q (ReplayFast.packedGroup 6 0xef64b080168407080c00b43bb8b2a005a1d9cbc7002d0e6e5ad8016872f315c00b43899126005a1c0c5d7002d0dee652801686e74d7400b4369924e005a1b3c869002d0cf68bc801686731e0400b432da162005a195c571002d0c362888016861315cc00b42fd8f52005a178c7a3002d0bae3cf801685cf15dc00b42e38f5e005a170c7ad002d0b763d38016859f132400b42bd8982005a15bc5a7002d0ad62d28016854b167400b428d8b32005a13ac593002d099e4a78622837f137c0df4263802e489401b895321a1036631e85d301b1092600b84c10ab619d436c4241869227e211fc4c5002d08ee2d1801682f705ec06641f9a1a2005a07cc24501f1009e31a80270c5901d629b81f900e908be22c8579028108b687b800b24d506b69b581ad0dd102de1c18147130a03bc05b86091b3508862ae87a90b4d07fe2eb853f0982116486885c50e062cb40519091057a0caa0fac4d70cb5079e08b82a5019907761d4937f214e1994377894682f705ec2e8416b8b0e3ae44fa415d8c6a009c845415586ce312a061ceb9019902860b585d1019a25b446e87cd11ae414c328814d002e02840aa80f313f20aec5388a33138a16c419a83b90e422d5c0ee808d13be1034061415582d617440ae80cc81431744066896d11c21f44328814d073a155c00b811701661a0c0508ec302aa1e9c146416b802e05ac0a6839d2722273c51e844b14e105360f3839d03ea0534393833520b60aec4e241f596324fec51941e78012174400b87af033f2e7c2b0414d802e05ac4de400980120334328801702d6176407989c481f30cfc1cd4009819a0f0400440f1802e05ac4e640cd802e03c452080cd14ce269c3c087cf14c903360a689c301f229940668b19146103360668a1f01e229044d3814d0476270a07cc0cd143e03c452080170f5a03e45cf8a3081f3053458c89c281e30f640cf89a7029a270c1c7941305e2213a066c9a7029a270c0668a410766005c25b8a6514ba14cc0bf8ae714ce023419e8a30819b005c4d381e714ca1e0453380cd0ba205344e183c104061bf407882b114ba21a42a9949b00fe11049cf40cd802e05344e189a703ce29941d187ad019a28c49ae870b13ea277407c8a5c83cf531452e414d802e05ac52089a703ea28c40f38a6703c617440a68a65124e0e220f3c01702d629044d3819f076a079a0fac01702d629044d3832d075e079e1b88a5c83c70f541f78016829b1f9c50f81470ec6174414889f520ce0a2c505411f8e4a27a2074d1bf23e900ae8b8809b10fe200447187fd0f9a271c116819500560e946728909002e04549a4905f0dfa0b8c16e80e9007e0c8c057811f03e60534521411f8aea1e8c3cb8373023d07761a78308822f07740dc89f1022e023400b81e314021e7c8fd89ff068a27dc9a588e310aa07d41fc941313de27b412489b683c706e44f883b5068a27dc1b8899a83bb27dc0dc89f103ba27fc8fd8117011a4d2c4718855068a416c39081e30c8628020f1c017224a11ec4f783ad12f107760dc89f1022e02344cd89f70b964d843fd884f12e2280489289ef021a2b9c4db81bb13d906e60ee89ff03c60e8c00b87ad03720fa20f1c017022e02340ee89ff02d626dc4cd878114022c644f78323069a0d244e889ed01e20e540f181c1045e27da0f1c01706920d343d682030ba2186408093e521f63cea0eec2fd13ed06e61e189ef078e26dc1e48b191401045e08b89f113ee06e400b816b056d06e600b87811336022c4ff4139950e009c31a4117822e27fc8fd899b0c9227da08bc1b913da005c1d3811713de13b450085d31335045e0dc89ed022e26dc0dd8a01027223bc42a8c3f133506ee1ea81448373266c0bf89f6833b15944d0417594ca26c405089fe827f144424d412d846a35548c8411d9c26079a077c7630b06150a031ca1514762a140968a6e805f03bc12040278bba009c031802f00a7005c2d0902c804f04fc0318627005e177c2f1802700a6005c26085dd002e52d408e93450b42077449a8fe4827f018c01785df002e16848194053827e18a40028063005e178c2f085dd0bbe0764029900120863e7c01a9319101622640ba84991ddd05d600081d9092e125481f82211f8a32840ba902c80a7018c313802f027e17742ef86290bc2178c0138499092e014c6508495092e00142e886b91c1e40bc0bac5950d61014e0ec8279033a078c0298f7f1f923f1c15a823f0d722d7c5a68a2680a7014c0dc85fd044205d40dd921305da3bca0dcd0471de21d340dc904905d6484c7ba40539032206c86b88bd1146014c7d041e39f5a3b748018053118208820bac5fd04424bd4766413f8c4e018c01780270bba3fac24b8fed0d721742031c02f004e05d47ec85e302ea00bc2f08ff30bba406c0f186db1f1604fc31385df0bba178c0ba8027005e078c2f086db03fe018a09fc13f04e907fe943811d268a406c81081dc83c7178c0ba802f004e177c3138fd90d620474133402f802e168c00b85a5005d018e4f081a505464ab2017c02f002e177c2ee81750bc2189c03186db072e02d480340638bbe17740ba8027005e005c3d383970a42456c0d28fd6805f005c01781750bba16942d19006805f18a48e080170b4a178c0ba8f8b005e177c31485e106f6005c2ee86db03c6189c013900b056a3fbc6db87b3000a) (q (ReplayFast.packedGroup 6 0x4a020aec153131103660ae80d91ab9037e06f941b22c200fc0fc4451857604a2137c37504dd11360828fcd026a3d6a218c43113510a661bb83450531095626e8516820f095410a810688973dac11d8f7688830a34534443f831a11644a741e3a722078c0b64433868a290a218ca4314de29c425c8a20885b28b44d18a4b14860e7465144298f32268a162c2c50201101e35283f9065249021ddd51314e10a1e12a83ba838b0a1c506416782ce3ac209ec13d03890fe617186e68597004c20d90f70b66101c0be9501006e0b2a1ddc587022d0c462c689a885330c4414c43a5820a03320e3c1c707f90dbe0c6808906c718c49c282a9001e002c34043278d02075a190c089131d0c4e72d825d1ff90bc622c8309055d098e030915704c60eca115cf6904da3dc2018c99903ea277a012c3a104560944012909b0c960f146ac803085a3090459042b993b227a411289de855311dca9842838a5e04a415492c4823f047c0464261919e2f0405941d3868e074a042c0730109041e08389f481bb11bc06e413780c229a48ab40fb826e3faa060c9cf139a05344cb405384be0982000c053056a0002029c0530003000407d823b018109a623680cc818339dc00080fb04e208ec80d4057831a0af494640018002015c13480c1057a0e04205804304ea43648114275857a102c22c818d0b560222060c057018209a66f68da10bc2255a060c057018209d44c78001092a0eec134427581820ad480040c1818209d47f883130476400213ac98f0182015c20a8269234a1f048848f3702623dba134d1092045030602b8e591ce2178420185e12aca0e0202bc0571cd208ec73b405784ba015c1348275131e0004060427584ba000427c827504be37040eb42758f82100c2d9825f057109a612e900704c30ad481640c789f2075a060c25f1b8202261c081d7008610242db85b31329015e12e8615064e097c7f8403d807a380a016c08303b2254c030807d23d600ec016820b03f2031c7638f031e2a3a1c7c5808904c2015c0609038818f05ec35982691d0a39ec7408e7f018e09840668e8d020a1b2c21442698d660334237846d1e363c0477e8ec50d96015c11e89491e3900b677f8f251d963c640168e8a8467181415e838908b224948ea83f8842f18141678026834f0d5c4be835481db0ed4076402d8bb608f401640c788d6031a0bccf171cae04c47ad416f845e102a0abd0291ff609b4807413d80461b9a07dc233200d03867678f931ef609a47c840d98c02009a06bce6f205209cc7fd406f80de2e4c12e8766813f18f432380ed01b102164cc89e90ba62762040c067034d008e01187730102021404f4081885a0ad411d843314e60184037808100461dcc2f286fd085a09d4152823b0c9600140bd91f500fa020c171871521561a1c8da803b2662076438080bd0de208ac0b690b300b648542878157021204f43fb88d10eaa1d642fb826d1f56450476d409f856a10b411d8432810b0184a8a841a8103008c3b9842d04ea0a9415a823b000a035c3668db70bca54c4a8a871521561a1c8da817d0de244b4030921508c2106c55a8081010a490c29591eb013d02061d2898301021fc400f40d78902008a016c46d0059027e75890051dbe1dd47d7402381c2008c2d9823b085a0ad42f3817d00c2106c21285e90b920a94002817b010601f48f591f51f1610c475881d9004211043418237226e202c40887ef0a1a05e46db8fef1ec23c8c2a0951709c6216c06b80fb1dbe027c1b140e1804616cc11d842d056a179c0be8061083617a42db82a50c96001417882fd0d9a19b405e91eb01c2545c2188167019a045c236823d1f0d03860be91f501061094070816f22b503860be80830e8203820b3cead04da3ada070c1cf040e09e476a82ac80b70c8c10b834080470dbc17e842d056a08ec011843314e61094030808300fa081c070915a804708ec15a82a5085a0dbc17182fd0d9a10cc539800502ce10cc030808300b647d48f5864b017a05b4a3182d12a2e008c2fd811705060ab2168c83d181610fc9f94167856a08ec212806105fa106c34691eb010647d440a915a8047008c93a807d23d60b440b3808323ea016c190843f902a0d421b7c42d056a08ec1b78433aa6205f21b7c17b056a01841528005086646b454791eb00761104341843f2a2e0dbc870940a888346b411d850d00c22a3c01d91f504ea0a9415a800505c205b40a39517181605a4a97898d06a23f4a21fc67d246e1902219c42d056a08ec4a98431884a40343a59004885b181436b8026885309e450641eb9952231405481ea884f1234061416b84aa05aa212d00b204a09b47fc44239fa63f341388e4e8843402c73582711ff1107e3028026883b1afc2e84221aa2a46a200bc221002d07fe0ff801683bb077400b440b8db6005a1fed0a9002d04fe09f8016846708cc00b429f853e005a0e0c1c1002d0936126801685970b2c00b4285850a005a181c303002d0fee54f80168147028c00b40b98172005a0d9c1b3002d03de07b801687f349fc00b43f7a6fe005a1fac4cb002d03ae075801687e71bb400b43198632005a06ac0d5002d01fe03f801687df158c00b43ed8d6e005a1f5c3ed002d0c96192801684b3096400b43e193aa005a1e9c3d3002d0f462dc8016879316c400b43c790ce005a10dc21b002d) (ReplayFast.packedGroup 6 0x18481591eb0d9207e40d9802d019a04cc085403b807a020c027800500c201f48fa91eb0076055c14680531b9e257c09b82070461014e027803d02ae0a34002805304da36c409b86e70d8e1742029c04f007a055c14680051bee04dc81d86e70839013e4a9803d807a097c013c03d000a009c30a804f1cca318c1368e5b00a60a3428b953114d21b7c0bd405398c601ba027c615000a09cc12e8ff31b9e013c029406f800a013e0638516804f013c7398605007a145c027803d18c600140d9804f1ce600f401380730d9639e42ee863300de39948848e5b05f6389c13284a904d2033470d81050126283407e820904f101ce027803d18c60014220804f1ce61b94013406f807a013c739802718c6001403782fb02bd013e01e804f202a01cc8e28b9280df0634302806f05f602048f24073807a107c359860505f6373c002802902be01cc09a8b9306ba0a34040827d1dca12a480f84610dca17743e48fb70bfa205c8fc823701623ad2027c03d0052013c06b860505f6107c1388db1000a057c0398131026a3c841ae932d051a3e24040827d09523b74801846102de00040c780931d5d05be35985dd0f923eb440b85fd23f208dc0588eae82bf18140c6840b08b21b2c11782ae81af00f4014910902620bec20f91c5000a33dc0ed806f883e0634365930f2461013e1388313009e014e3e0806e809f00f428b8df7000a031a01ec03d008f072402382df1cdd011e023832b056e06348844047871208b201ec21701ae057c02380d7059e40a42e8844500a61ad40b94029805206d47b44029807a00a47af842b1ed900f602780291ebe05bc7b8825d1c6a00f47b6416f809e00a40db8f5e809f05bc02780291ebe347468f86051eda21ac0f286cb04e907960b7860500523d7c0278d1f1a3a3db417d886b0956076e0c683630dc905be02780291ebe3dc412e92631c69013e0148f5f08560e22014c1db009e063401483f1095634741388e350c0a098c0b7802683b700a421b8389009d00fe01f8478805300a43638f70805312ac1158f71009e118c0ed8e35005209ea0edc04f071212ac21c822a83971b1c114404f809e3db20dbc04f09560c2415b84470bc206dc19e404f809e072c71a825d04e23dc48848f5e8397013c255803d1ebe08ac91c8f7700c2020c8f5871f04163a4c7ab831d1e9a11b41768a30809f10e42158f5f086e3dc436385cf1c6a00a40fe828f10de21b43ef88a9009e0a5c76685f5094e3dd20dbc04702bd06d612f8f6c833726840508a3a83070cd451e414b86560c341fa410792ee180a05fc4a1024901ee1da896e80eb4fec4e24049817e01d40ec807b18da47dc1e5814b05c61b5c0248329217501260ec807b23aa01d402483470166041a05fc07500f6076436886a5216602fc0b683c3173e0fa41d183470661052e03a830900f6181c0ec8c6d0dca17742098277260247dc00b83c704d60ca42758560815b0b8c1cb406d949a290c52587070e4a06da033c2cf07f100be0a5802f00161044204814b005e019c1d981d9030647540058411015a032420c806d082e01242f78dd7011103262f381a8815b16dc204402f815a07640a591d503360ffc207806d057a1b240eb80c909be171c215804903064c1c1f381b508b200bc4a588a7053e0782064c2bd029607648ea819b0092060c0da8401003e072c24381eb019217420e5c14b015a07648ea819b0802007c0248183260e0f9c9b181cb141e05b2017c1d9005d072e0ec8786836b052c05681d9061247540cd840f00da10041ff818300920af422c818d05c61b2498381d706aa06d489686f50d52072c0ed86730f0d076e05682e303b20c240a591d5033601240c1930706aa100422c818d057a1b2420783ff036a44b403681d70dea1aa40e5801f246202a43c341b5857a24ac4a186e2833700140a582bd08b20c240c686c9033616ac1b7419b809207640a5845f0307018491e414b857a06340ec92550582052c05682bd047605f20a5c1d90c0a08ca064c0c91c261b1c34740ad857a06341c480ad029605240c9864b2462015c0218739003d02b61c481d90e72012422c818d015a060c91e842b03ca0c9a0c1c38903b21ce402482bd031a495422d91ed03b505961f18c66815b0e2402481d9290607940eb8255086e0592036c27707fe0012024c04903b2184c16a8c6d264e311c0b6404983b201b4056923d0c2608cc02482bd06120634364818314ee0ada0c1c1d900da02b491e8613046611640c6842b036a16ac65040ad83b2063415e806d0c2608cc92a81f100ae192c0c98459015a060c2d58ca10872012411d819a83e347b40be40ad80ae19e42db82bd031a49540f88019001e02b20f8c1d900ae192c0c982bd031a4954309823300da11648f681b50dee075a0dac1f1070a07f40da423384664c0c14a85dd00ad0b560ec830523aa07641828613057a063402b92550bba4c042ee92cd057a0c240c682b705aa18e2224c0e301ca0c6a182c1d9009201b415e818d00f648f48f692548093012422d424d8a0604a2047c309011e10dc1fa408f857602cc00994cd26ce11ac1d0825b00fe44a42e688b3089207dc834808f20ee542418291f681ff0f1c126840d275254ec65e80ff02ed08062f482010eee42bc8c3446b81660fbc9b34469931e05f222dc0571b3e07e222bcc43002a)))) (q (q (ReplayFast.packedGroup 6 0x5be313802682a3188401341378ce652ec01341358b3e00b2099c2cf0da20bc2015c391065e009c53889a90862472c076884f0c961fec12c802b02e104c607982f880ab01541ac905a823f0eec542411d935226c4188905b075a0ed43908def1365046e21480cc821f18ac013410b80a20a8207fd005056a40a2075c941003e24ec1ba93b481af0234031ca4300c626a2047c08d030e023a065c0f3014b041c1ac88e4811f04a43a1844a8093009c48d8049118a002c5524089825202340c38028803b033408b8a4314de00745384049859e0542019c2cf0dcd009e16780330d4a012401386e6809308ec024402780920b3c1728437004d021608b805d05b601ce519872714e1017622789b2809300cc167805d221e482c059804900e647540614073859e00cc35286e300930b3c01986a50612017406984a92416443c62380730092005c1e880230dae4fcc206865f28c6060439f8307039d017602e807380920c24167801700661a941cb82b70736101c19483ef078a1b949f985dd0566067c6cb404986120b3c00b8033009205b41f7810a809316cc2de82cf00661a941e882bb01a63e8c1cd840f107a1814044403380660aec0e9803303c60124042866900e626641b889de810b0b3c17380170bf501ce14d81e30cd2074c1b881c4809300cc0f18049061a01cc084808d022208ec1678085149a281c51683bf12060f3430a81b125410216334854b0ba60a6a039c049061a02340f182b9068e020c039829a810729345038199148501ce68080638ba629c2024c03303c60014024823b00c6020c167808f0da20294046808505e201ca052c08300660b3c0528c0b06aa035a052c08300660b3c9de80a50196035e1a091d50845032e18e878f0e7a11948e98422814b051c1aa8357079a0254a8b897c811f018c0418033028e0b3c6368089011e302c1e682a50686545c0d382be811f020c167835506823f6caac825d1c9d0226167808302fa0234042806700e70b3c06680230596032a033c1470112075a031c083059e08ec031808d010a31b479792130c0a39b40be811f005e035a031c033047604841aa83410a120b3c041842305fa00cc0a3833103ae3942024c083059e011c016851702420d541a0835e80670b3c18480a50066063422c8673096248c43758049283a0176171816c80931a7436891d308860e22019c0a500ce1a8412d8049006618fc68b849d086e145c14685aa80670124052806702da096c171811b059e1ba449987650066110428b403380920c340b682e3059e1ba4052806702360c2424e80330a5e0a34039403380ce31b40198049061a023408d80a502da0b8c16786e912661a8402e825b07420304722810f068e047412386a300c602842a4404980ce1a840b682e300660174167804902fa1ba46369531118a10340468e3b1c8901260b682e3014a019c35083a1006618fc02486870202095c13782d106a50126019805d014a046c0b683a100ce1a8416782e30c7e023c206862506fa03ac5cf82a703a203fc3a181290df604c402482d902ed04c61698e3a81ff1a842068130811f0b3c11382210c6610842f18c3518da094c71d84672a42068a033c16d00ce029416783f904b610dc16782e30dca02941d083f90736023c208953b225203fc12883dd035a0b0c0d5406782360294167806702da0b8c372866d0c65009e8cf823b004d04b62cf803880cf019c0b6411b80ba0b3c2078605082a145c23440a5806602943c3810b8d3a16f416782e307f21b9430f880302360bc2052c033059e1e1c9c882e3014a00bc089810b0d2e04b413b85c703ae136c098ce45011904b60c682cf0cd61ab4258410b85c60e2418482cf23ca0fe421b8284814b1e1c9c8803303720ab4140899913ce05344f4403380ba0dcc01980a50f0e054c1b982fd038e4b2c16780f706f6080c1d183e900920984080892d0dde0f0c6c784551d1e07447408b1b1d050296167869d02da18141fc403386120b3c1b9810b014a16f42d985bb025a05b40a982fd0066192c3b0820307460f7405e91330e35029617e837302a60c240e3835706f6080c1d183dd0c961974052410b85fa0dcc0a983090d2e1a740f7835706f6080c1d183dd0c96029649680bd01490176041843900ba05b4171803480bb520c041840d00b903f62bf8a0c81af436c0f04089818e14ec9c28088818f003c005951e8157063420a8417141e199c055848e80fb12b403e40b18086136203cc07900ee007a04ec1c301270e6437e8106810315b408780f30aa6077c1ac81072ac21d3404e4073829224cc336866104cd01be8598777069a0c6a02cc76503d1014e0c681bf0a7d013e048824e807b140c016403b9c963c2c0988f4e800740e411e912f000500e611d802c806b00b421a843b085e00d48148ffb201e0b2418483f508ce00e201ac02d085e10ec21a900f1ff640a401d81d9040e08347de8f950d8e072c2fc8cd7006a3afc3db8eeb08c6540201dc02d087640a42178ffb086a403c03091ed0073072c75f402d807600b401e80290106076401c9571040e097c24b806123d640a475f8f952806202c44c902f1f7a01644434039805a00f4027803911e5013e016825f059100ee016825f007a020c10982c9007a00e4479802d807a03a401e80830076084c02780290592020c1098615000a) (q (ReplayFast.packedGroup 6 0x12a005c0170002009c0e0800b07461c2c228400b802e00041b980f703820234001800b016604240f18eab068a020a001c1e30005002e000819f002e05b40b18001038231a41b98761021e009c32e800f001a002c47a823506020c2c1a582c5070e1de4023400f82da003c00b8001038222b407b8373016601ac00f93b50ec2054c1b6809700ca0fda007c01702c631a41b987610032003c00a811906a20ff41d3865d046a2c4200bc02b002a003c00c80230002067c32580bd021e06040198017051a00740da869d007600f4020804500922e7c0b640498612078c11c927305ea02fa022c001021e009c4079537283d010601e801d0002067c015810f00661a7401d808d036a192c0f1802706460d3c1a5804903e6027a01ec001033e00ac08780330d3a00ec0da8015001e006432580bd030200740f1802702021a1c01e9357128624cc2f48235008214ec0728045283e112411c9314808b05940b683ab1a520d42020c001033e043c019802b02021a7401d8687007a250c00e81b503c6009c92c880f008a0d4201ed2b50d5100ee0b8892d0202137c911402b8082008c01580b3004e000401e80790076009c939816d069a09bc9da403d8082008c000810f0066067c013803d24e605b41a6870b24fa087c1d1820080970004087804793f204aa015c0270082021c000810f005600ca020c0350002067c325801d03c601041b9808d2166011c0f9804b013e012600e808d005204440248a3a80970004087802700b606544c64049803a023421681e3003a46bc06b4047803a078c022c2bb000d010601a80230002067c0878181002e009c020955f216610e410c4041806a42cc000810f006601040238049008a0d42024c023008200040f18035008e0f5c059810f004e0874480807701d5011e000819f021e00cc01383dd030a011634e8170808300740f1803d2542001a01ec0010077043c0d84023804e06dc000810f0066067c0d48059000206d401381b70002043c019860b003a129c00b842b0872067c337808d0332192c05e868903020a340f1802308b21ce40fc8021012200ec10c821d064601040d782cd069e0eb408b806d071a2b8408f403b80de03140b64035836a0002011c3090c121164092402186120dfc17b40178002005c167810f033e00cc0648020802f0c2401182cf002e00041fa810f004e067c01993f3010e00ae0b684a724e5008e18485b7059e00041fa810f00661a940248021806a05f200ec40d00030c2400e82e30042000401e80ac80430c2400e80010a2e02b2003c04d011d0006003801d000229bc4d4814d03c629c200ec1e30002001c53789a90fce28842ac84331486009c1678a71005637f40768a330136192c08a834b022e0074aae8214800f0c2416781c880070a6408d4001800e000428b800302660e22001c309059e000428b8017000e258c0a8831f1e5e0b2c011400186120184003815102de09dc01381d9059e1acc033800301662da412d837d09b600ec02382e30dae0a94368816d000248542a190bd08c21fa406680af1daa0414010804111f63e1a01dc06700062da4167807080070184003802703b200ec0748211008a140c0258f351ff63e5475f80f3020a000a025c2cf0dae05aa022c007007601841678039006a1b5c213403b80ce001c0a882cf007604040b880450096008c038c23b008d008e0668061000e009c01182d7041e1132025c00702a2019c20b807100c205bc13b82cf0366012a022c00702a200ec080817100ce105c038816f04ee1424281912701b601140118161281e025490a4023850e008c0fb839a8077019c0308007059e00ec281804b808e1b5c061403b80ce105c0388061000e05440b78277004e01f487f81b300f60334025953f020a083c1028197184a0c7401d8ef51e3e3a14177819c80fb0e940bc407b80ce105c0388061000e05440b78277059e03340828179051a16ac5348461107a039c00f40678612018400382cf082e1b240af40618612001c0a882cf22124364987818d001604dc20d845902ee044c0a04007800e254c03081f900ae19cc0934061800e018403d823b007a019a03dc309000e2da44a981e3059e005c0b3815705c6008c03e817506ee01ec08d40678612001c4a98027059e145c00b81bd00c20c7c0fc816722ae16f42d99515027a05d43838424800f0b3c002815b008e0b8c11d816d000e019c2344007859e011c171816d18d208ec152815b000a10540038c4701ba1fa485984a70686010c07085e702e5038618482cf080604ec0d040dd82b647cc10c8026800f0c24167804705c605b4634823b054a056c8f98005004e0764359850902c204844c981d7037e0aa424e840508062c54822800706a2000401085c9031e0ac407081911016226409a80dd1cfa3adc74e8e19192e3aea09ac02703b20b3c8048edf1f5e071c8054047826a011a0adc2cf02fa08ec0ad41c985fa04d400b416b891a05aa0d0c18d0341071e2ea82c683630b3c0d841c582a61d1a037c06f18d906fe10f802682930d2412140c78802031a029c14900a506de16784e6836b043c32a41ad831a15f20d5c1ed004d069e283845681df051c07741a3831a14fa0cfd4ad004d06662638026831f0b3c50c4181859e24120bbc2bd246105ce16786e280b3052402c417185fa071a03fc3fb00fd) (ReplayFast.packedGroup 6 0x1c4d983df1479001e0008007068a17441ec83b5087a0c4402e89a10bd60a4c4cc815900220e2c4cf890906520cda008c84d10a2413c3e687dd0f11001e00085d10cd210f400e4005802e001400383d90062004402b83ff080200a4179816d0612051c00f8053087e350200fc411141d004600080070ba2008c00f800707b2001400b803108b21d8c0c6840d0822103c33380590022051c1ea84bf01de283c010804f0496037c379401f800e0f64002801700621044207842f03f200dc00f80298052045a00fc0a90cce016400f4031806200cc54e81bd03f100ce00082bd077a063420f817d02aa47749c281a3018e14240d384db082a1efc33381fe8063000415e876300ae0e049878043006205540d183210146137420b80b112624b4a018c1bd0701005e0088309002e001c1ec818d028e116415e840d07c2264c26d84dd01560004969402fa0ce28aa014c0010ba20a440034017802e29c40468001000e17444d9838f03ea041c1f886fd03f2015c04d864b10c22a1483e8022802f000400385d1002e008e1488116802f00040028389000e0f6400b87b2803b0a2c4ce401786120634008814708b200bc04680070ec241f433d83a9014e075c896805701be13540e283f10062026438085d31341002e0008770800b004422c818d028e00143b185ab0a2e001425f800b08b2001c0c6830d135228341a283b1043629bc1758249016d0016005800707b2001418680d6800b145c002814708b2063400b400b88b2063400580050a2e00440a385aa802f13fc01c400b80160046907800680170c340468459031a08ec00580ef05fe26140ea86908017001c00589b3087a172c99a86688017000400385d1076a0a4408b87e5068a174c1884007803a08ec0038017148600040038017005e27640118147001600743d9876103ae004404689a3079a293439280f302fe037c50d8f3305460d2c37a81d5062d008e003801700162934008808d137e5084475909f000e005c0058a4d00220234392856b09e2290a00ec007002e004404689a3148617ec0bf87e5143602744f84011881a0af40008309000e005c002800b031a007415b8c69035a136c3d9801102da302c20a876f07e500760118006801700742068007003a449411d80010612001c00b801d079e04e42e882450e761d8c0058dd3064606941b581ac803b001c00b8a43000e005c1818a4b011a02e44d14017802e0c64046802f057600744da89990102277a00ec309002e0c6416e911907920ce43b183c3069a021c00e8561073e0a8c2d694e1108e04bc8b0803f0659007600085d105ba00a4184800107ea091409c9028802f00740468017057650544e2899727f627341fd82030126045a015c08b13bd00a615d823b050600b2013c9f922b61a1c0808f38803b00741868023800a08ec12f802d024613ec36481d6803b0e2401782e107ce00741f282bb0046273403a899680470a8c00b89110ff6008c4d889e714de3ee40a781b9013606540fc840d1dd1008e82b82a318f626a438393090c9610340348056803b0cc419f82e8802f000400b801d0ba209144d98019150a1d841fd82e106f6080c08b86fd14e203cc2a98fb90ffa21dc27484d5025a0004184818d056e107c23a835a802f023415d89cf136600360408a70800f001c00682bb002e28f419a89cf077204344d98a712ac204c41ce808507f62a1200ec14b05c22b2a00cd5491365005e16e82bb002e052c044401780020c242e882bb07920b7488c8609031a091406c845907121a9c00b808d1ae204a40c38d0d0249005e1e482dd0a0a00b200ac10d02610036006808d145a00544df8379148500565168335000e29341ea800d011a044400a8a4b05d605140148a1b06a2040c29a89a2802b00340468a2d0e520444521800f866a0152006c40d0002001c52689e10ba20914521801b149609fc4d1400b80020af42e88245083e0ef46348a4b0346290c26d829d0aa2409435d95290031001e003816d0002001c0068a2d0ba20f84503800b268e45fa006c007145a00340a58a4328660232006c007145a10344d1808d18b623a447587fb0f9a00043c287b304461bf483e81171f72290a003c0010f0a0aec003800f057a103420f8417000a003400a86c90359005600085d1048a13e40d39026801f0b84007824d0711003e0a5802c801b1e14039872700ba4fec51d40038002000c2e8400b800228b42e889e10007091424f4001801a000c00082e3002a078c00584a4801b005400b800f03c6009c0068115136500360068345002e009c0ca8015001e0e440f1801d07b60d94427401d80020b8c63481e3075a06ac0f940038002007404682e30166000c00b800d0002007411d81e3004e0d14752834b0e86013475e4015801a003c1c88014802f00340078391003a023402880168033192c02b4017802e078c5154017801e078c3f389b2801f003c00082fd1361005600e80510119003e0068001003a023417e81e3001d003600082e305fa17ea005c30900020b8c194946a800300d4006801d011a000400b810903c600544d9822513450006005800d003a023400080f300290006000808c802b078c03140018002078c0cf864b0bb2292c007c5d315090036000840d0002067c08782bb0016005c013845121e60d345cf80870e164a743438185062a))) (q (ReplayFast.packedGroup 5 0x4004800b0ba226c44cb82e104060e8c58c94150dfa268404683c3001a231c206824521721d62006c00b20a651bc084840d00590026000800500161e1406685d10ed200242aa80c1282a0234006899f081a03e2006c0010ba2002c00287850ed203040048b19134203342aa86511222415c3b587071351002e0008005019a1744005800f001a0b84542865107ce26cc43087e701360ddc5158025039a285c14489e8801b003c53880010612001400580cd001e26cc2ab8013145633243fe8877072a0cfc0088a850576273c006808d04061bf40a9956127fa0d9c9f28109020a0c340ee401380162e7c007800b00222a1415d89cf04061bf400280cd147a060c1dc810d1366155c53880f301761242008c019001f002c1e4800f0e76023419c8011136229bc04080f080230004184800b05ba003c1928011010e0e0c00283c90e76023488c83390ec6004c9c981f70bd2000400280cd0ba2194400a861903260524013401580562662009c0010ba20014066865100160b7400783250022021c1e4873b205a145c11f901b085640042368ec30026119c8f68f3f1cee090407d40118002001400583c9001e1cec046833905ba03340dc80b50d0602cc00893a31d86235c367905305760cec0674011800200140598683016a05d4761400f80160c94002833903360f2439082bb00220284007810d132d004619a89b114de28544e683b70029003e1e48721067200140cd80a1001e26a2005c003149a002c001801b1485002e00185fa800f0004002800b0199000e0008017000600142e883d9019a0a4408b825b00221da43b08007146603f45389067076a28844c889a8802300042e88291022e0a4c00b8005068a0f6406680110f660e4468288e10fa2007c00e93610239007e00085d1000a03340088d0511c621541c8801700060d143218a3c802f000400180050ba2033400b80111a0a23843e8801f14664d844d0401f8002174400280cd002e004468288e10fa20a4408b828b05260f6400e9361133a0e4c4cc401d8002174407e839313bd005e00080030ba21da40038a3306d2008a001c001002e1da4003830f002e1da400383af000a0d14066801d138a26a41c785570a5a30fc510885103761f34538810b00050076000801707521da400383d90ba22c6453883d301f9005e00080050ba203340688011800e29ba005c17b020a0fac1f68fee800f483c00085d10016045c00383d501aa26c421e83af0526062451d839313cd001e0058117028e0d14003801113662a1421e876106c219a4831802e8023000418483cd0ba20ed421e801102d2034c00e401182120484112808c800f) (q (ReplayFast.packedGroup 4 0x4400288e910fa485c5038c47021213da002c0010612001406680090006268c2ab814318d2003c005800d011a15ac00382a50eba174482b896d14961d842a18453105a135c521401180120034046800b00061172007c00f09aa0004005800d011a15ac00480030ba205b46238a07242e1c94a1c400f8612000429e853b0a72002c0068007056a0a9400487850006001406685d101c632f4a1489a30aae003c3fd90571992062c4b68a1b149607ec833805e801f0034005808d0ad6135408484f2801b0004002800704761744206817b00020032003c0090006001c521400d848a004a003c003001217ec0a98007001a04fc046400d8012000c4d180f3001617ec00280cd0a9e05fc50d81c30dfa0292003c003001217ec00280068013001415d800b0f0a003c0609415011a1034000800b05761e14002800f0182003400485d102f609140088109005a08ec009c41f01fd004600085d10016001458c8a3b019a155ca3787d901ea201450a8a290ff6415c58681e6801f001400682e1001e00444e2800782ba001a008c2030dfa0b840a98005019a155c005813f011a032c4e2400f801a003c00594150541003e000800b0ade0f041708005019a1744016810928de1f64402880710121fec3fa88ed18fe1e2c0dc807f05560ccc04389d2801b) (ReplayFast.packedGroup 0 0x800d011a002400580030ba2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36745 : (runProg 6 (evenMask 217) (s36745,get4 s36745 0) p36745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h44 h60 h64 h72 h76 h78 h80 h99 h103 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s36745 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3458,(R Z7762 u64 64),(R u1 Z3 1)⟩,⟨Z1017,(R (R Z4812 u8 8) u72 72),Z1017,Z1017⟩,⟨Z1751,Z5739,Z1751,Z1751⟩,⟨(R u113 Z2602 113),Z6682,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3722,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1202 24),(R (R Z4899 u8 8) u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1966,(R Z6076 u44 44),Z1966,Z1966⟩,⟨Z2783,Z6904,Z2783,Z2783⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z3998 u8 8) u72 72),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1389,(R Z5278 u106 106),Z1389,Z1389⟩,⟨(R u99 Z2223 99),Z6252,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u60 Z2949 60),Z7217,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4546,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1496 93),Z5469,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6514,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3208,Z7516,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z35,Z3519,(R Z7816 u64 64),Z35⟩,⟨Z1042,(R (R (R Z4831 u8 8) u72 72) u106 106),Z1042,Z1042⟩,⟨Z1831,Z5816,Z1831,Z1831⟩,⟨Z2661,(R Z6741 u44 44),Z2661,Z2661⟩⟩,⟨⟨Z267,Z3774,Z267,Z267⟩,⟨Z1278,(R Z5092 u78 78),Z1278,Z1278⟩,⟨(R u103 Z2019 103),Z6118,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2821 103),Z6982,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z557,(R Z4122 u78 78),Z557,Z557⟩,⟨Z1412,Z5330,Z1412,Z1412⟩,⟨(R u45 Z2300 45),Z6350,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2999,(R Z7256 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z926,(R (R (R Z4756 u8 8) u72 72) u78 78),Z926,Z926⟩,⟨(R u93 Z1528 93),Z5530,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2479 80),Z6552,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3294,(R Z7563 u64 64),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,Z7846,(R u65 Z67 65)⟩,⟨(R u24 Z1111 24),(R (R Z4850 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1857,Z5988,Z1857,Z1857⟩,⟨(R u113 Z2713 113),Z6807,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3825,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1333,(R Z5139 u78 78),Z1333,Z1333⟩,⟨(R u103 Z2058 103),Z6158,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2852,Z7029,Z2852,Z2852⟩⟩,⟨⟨Z618,Z4314,Z618,Z618⟩,⟨(R u12 Z1430 12),Z5367,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2326 109),Z6394,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3047 u124 124),(R Z7291 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z962,(R (R Z4774 u8 8) u72 72),Z962,Z962⟩,⟨(R u29 Z1569 29),Z5583,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),Z6612,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3320,Z7623,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3641,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u24 Z1154 24),(R (R Z4871 u8 8) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6024,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2764,Z6858,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,Z5198,Z1357,Z1357⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6206 u44 44),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R Z2888 u88 88),Z7147,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u80 Z755 80),Z4386,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1473 29),Z5429,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6434,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7370 u44 44),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z993,(R (R Z4793 u8 8) u72 72),Z993,Z993⟩,⟨(R u80 Z1642 80),Z5653,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2551 113),(R Z6646 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3372,(R Z7715 u44 44),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,(R Z7799 u44 44),(R u1 Z18 1)⟩,⟨Z1024,(R (R Z4816 u8 8) u72 72),Z1024,Z1024⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z5754 u106 106),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u113 Z2612 113),Z6692,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3756,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1208 24),(R Z5062 u78 78),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1971,Z6084,Z1971,Z1971⟩,⟨Z2787,(R Z6910 u44 44),Z2787,Z2787⟩⟩,⟨⟨Z512,(R (R Z4013 u8 8) u72 72),Z512,Z512⟩,⟨Z1395,Z5312,Z1395,Z1395⟩,⟨(R u99 Z2230 99),Z6264,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u60 Z2959 60),(R Z7226 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z883,(R Z4670 u106 106),Z883,Z883⟩,⟨Z1500,Z5475,Z1500,Z1500⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6524,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R Z3233 u64 64),(R Z7530 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R (R Z7822 u44 44) u64 64),(R u1 Z39 1)⟩,⟨Z1065,(R (R Z4836 u8 8) u72 72),Z1065,Z1065⟩,⟨(R u99 Z1845 99),Z5956,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2670,Z6756,Z2670,Z2670⟩⟩,⟨⟨Z283,Z3799,Z283,Z283⟩,⟨(R u93 Z1292 93),(R Z5098 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2027 103),Z6130,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2829 103),Z6990,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4186 u78 78),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u60 Z1417 60),Z5339,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2314 109),Z6362,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3009 60),Z7269,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z931,(R (R (R (R Z4761 u8 8) u72 72) u78 78) u106 106),Z931,Z931⟩,⟨(R u93 Z1535 93),Z5536,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),Z6560,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3304,(R Z7587 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,(R Z7851 u64 64),(R u65 Z71 65)⟩,⟨Z1131,(R (R Z4855 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1861,Z6000,Z1861,Z1861⟩,⟨Z2731,(R Z6817 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u103 Z341 103),Z3859,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1341,(R Z5146 u78 78),Z1341,Z1341⟩,⟨(R u103 Z2064 103),(R Z6166 u64 64),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2861 u64 64),(R Z7046 u44 44),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4330,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1440,Z5381,Z1440,Z1440⟩,⟨(R u45 Z2331 45),Z6406,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3051,Z7318,Z3051,Z3051⟩⟩,⟨⟨Z971,(R (R Z4779 u8 8) u72 72),Z971,Z971⟩,⟨(R u93 Z1583 93),Z5589,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,Z6620,Z2522,Z2522⟩,⟨Z3328,(R Z7631 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3690,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R (R (R Z4883 u8 8) u72 72) u106 106),Z1167,Z1167⟩,⟨Z1931,Z6034,Z1931,Z1931⟩,⟨Z2771,(R Z6864 u44 44),Z2771,Z2771⟩⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,⟨Z1363,Z5220,Z1363,Z1363⟩,⟨(R Z2159 u44 44),Z6214,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2892 u88 88),(R Z7154 u44 44),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z776,Z4418,Z776,Z776⟩,⟨(R u93 Z1484 93),(R Z5436 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),Z6442,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3158,(R Z7376 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z997,(R (R Z4798 u8 8) u72 72),Z997,Z997⟩,⟨(R Z1654 u88 88),Z5678,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2555 113),(R (R Z6652 u44 44) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3382,Z7725,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,Z7803,(R u65 Z22 65)⟩,⟨Z1031,(R (R Z4821 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5782,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2616 113),(R Z6700 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1216 24),(R Z5075 u78 78),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1975,Z6092,Z1975,Z1975⟩,⟨Z2805,(R Z6916 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4031 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1403,Z5316,Z1403,Z1403⟩,⟨Z2273,Z6274,Z2273,Z2273⟩,⟨Z2979,Z7245,Z2979,Z2979⟩⟩,⟨⟨Z907,Z4714,Z907,Z907⟩,⟨(R u29 Z1504 29),Z5495,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2468 80),(R Z6532 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3242,(R Z7547 u44 44),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,(R Z7830 u44 44),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),(R (R Z4840 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u99 Z1849 99),Z5964,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2677,Z6771,Z2677,Z2677⟩⟩,⟨⟨(R Z296 u72 72),Z3811,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1307,(R Z5104 u78 78),Z1307,Z1307⟩,⟨Z2044,(R Z6142 u44 44),Z2044,Z2044⟩,⟨Z2835,(R Z7009 u44 44),Z2835,Z2835⟩⟩,⟨⟨(R u12 Z567 12),Z4219,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1421 12),(R Z5345 u106 106),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2318 109),Z6378,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3037,(R Z7275 u44 44),Z3037,Z3037⟩⟩,⟨⟨Z936,(R (R (R Z4766 u8 8) u72 72) u78 78),Z936,Z936⟩,⟨(R u29 Z1555 29),Z5542,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R Z6566 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3311 u124 124),Z7606,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z4861 u8 8) u72 72) u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1870,Z6008,Z1870,Z1870⟩,⟨Z2748,Z6833,Z2748,Z2748⟩⟩,⟨⟨(R u103 Z345 103),Z3864,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1347,(R (R Z5158 u78 78) u106 106),Z1347,Z1347⟩,⟨Z2073,Z6180,Z2073,Z2073⟩,⟨Z2871,(R Z7094 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R Z694 u16 16),Z4350,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5389,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2335 45),Z6418,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u60 Z3067 60),Z7345,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z984,(R (R Z4784 u8 8) u72 72),Z984,Z984⟩,⟨(R u93 Z1593 93),Z5615,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),(R Z6628 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3337,(R Z7696 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3706,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1191,(R (R (R Z4888 u8 8) u72 72) u106 106),Z1191,Z1191⟩,⟨Z1943,Z6050,Z1943,Z1943⟩,⟨Z2775,Z6869,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z471 12),(R (R (R Z3978 u8 8) u72 72) u78 78),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1376,Z5258,Z1376,Z1376⟩,⟨(R (R Z2210 u35 35) u44 44),Z6222,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨(R u113 Z2927 113),(R Z7169 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4454,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1488 93),Z5442,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),Z6494,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3183,(R Z7387 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z4802 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1712,(R Z5718 u106 106),Z1712,Z1712⟩,⟨Z2574,Z6660,Z2574,Z2574⟩,⟨Z3432,Z7743,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,Z7810,(R u65 Z28 65)⟩,⟨(R Z1038 u88 88),(R (R Z4826 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 (R u99 Z1810 99) 103),(R Z5800 u106 106),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u60 Z2646 60),(R Z6724 u44 44),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z244,Z3765,Z244,Z244⟩,⟨(R u24 (R Z1226 u8 8) 24),(R (R Z5081 u78 78) u106 106),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6106,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2817,(R Z6952 u44 44),Z2817,Z2817⟩⟩,⟨⟨Z550,(R (R Z4042 u8 8) u72 72),Z550,Z550⟩,⟨Z1408,Z5323,Z1408,Z1408⟩,⟨(R (R Z2293 u76 76) u124 124),Z6284,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R (R Z2995 u106 106) u124 124),Z7251,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z922,(R (R (R Z4752 u8 8) u72 72) u78 78),Z922,Z922⟩,⟨(R u29 Z1508 29),Z5521,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2474 80),(R Z6544 u44 44),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3261,Z7553,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3570,Z7835,(R u65 Z63 65)⟩,⟨(R u24 Z1096 24),(R (R Z4845 u8 8) u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u99 Z1853 99),Z5976,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2681,Z6795,Z2681,Z2681⟩⟩,⟨⟨Z300,Z3818,Z300,Z300⟩,⟨Z1327,(R Z5129 u78 78),Z1327,Z1327⟩,⟨(R (R Z2054 u8 8) u39 39),Z6150,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u24 Z2844 24),(R Z7017 u44 44),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4254,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u60 Z1426 60),Z5354,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2322 109),Z6386,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3043,Z7280,Z3043,Z3043⟩⟩,⟨⟨Z957,(R (R Z4770 u8 8) u72 72),Z957,Z957⟩,⟨(R u29 Z1565 29),Z5553,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),(R Z6604 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3315 u124 124),(R Z7612 u44 44),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1146,(R (R Z4866 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6016,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2754,Z6843,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1353,(R Z5164 u78 78),Z1353,Z1353⟩,⟨Z2107,Z6192,Z2107,Z2107⟩,⟨Z2878,(R Z7121 u44 44),Z2878,Z2878⟩⟩,⟨⟨(R Z746 u16 16),Z4366,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1468 29),Z5421,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2339 45),Z6426,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7354,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z989,(R (R Z4788 u8 8) u72 72),Z989,Z989⟩,⟨Z1606,Z5623,Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R Z6636 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3352,(R Z7711 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z183,Z3715,Z183,Z183⟩,⟨(R Z1197 u88 88),(R (R Z4893 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1957,Z6064,Z1957,Z1957⟩,⟨Z2779,(R Z6880 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z478,(R (R Z3986 u8 8) u72 72),Z478,Z478⟩,⟨Z1383,(R Z5270 u106 106),Z1383,Z1383⟩,⟨(R u99 Z2217 99),(R Z6232 u64 64),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u113 Z2939 113),(R Z7181 u44 44),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4494,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1492 93),Z5455,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6506 u44 44),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3202,Z7490,Z3202,Z3202⟩⟩,⟨⟨(R u24 Z1006 24),(R (R Z4807 u8 8) u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1735,Z5724,Z1735,Z1735⟩,⟨(R u49 Z2579 49),(R Z6672 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3451,(R Z7751 u44 44),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R Z7765 u64 64),(R u1 Z4 1)⟩,⟨Z1018,(R (R Z4813 u8 8) u72 72),Z1018,Z1018⟩,⟨(R (R Z1759 u97 97) u106 106),Z5741,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u113 Z2603 113),Z6684,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3733,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u24 Z1203 24),(R (R Z4900 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1967,Z6078,Z1967,Z1967⟩,⟨Z2784,Z6906,Z2784,Z2784⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4002 u8 8) u72 72),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1390,Z5279,Z1390,Z1390⟩,⟨(R u99 Z2224 99),Z6254,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u60 Z2950 60),Z7219,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4547,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1497 93),Z5471,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2424 109),Z6516,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3209,Z7517,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R Z7818 u44 44),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),(R (R Z4832 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R Z5852 u106 106),Z1834,Z1834⟩,⟨Z2664,Z6743,Z2664,Z2664⟩⟩,⟨⟨(R Z270 u8 8),Z3793,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1281 93),(R Z5093 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6120,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2822,Z6984,Z2822,Z2822⟩⟩,⟨⟨Z558,(R Z4130 u78 78),Z558,Z558⟩,⟨Z1413,Z5331,Z1413,Z1413⟩,⟨(R u45 Z2302 45),Z6352,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3000 60),(R Z7265 u44 44),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z927,(R (R (R Z4757 u8 8) u72 72) u78 78),Z927,Z927⟩,⟨(R u93 Z1530 93),Z5531,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2480 80),Z6554,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3298,(R Z7581 u44 44),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R Z7847 u64 64),(R u65 Z68 65)⟩,⟨Z1114,(R (R (R Z4852 u8 8) u72 72) u106 106),Z1114,Z1114⟩,⟨Z1858,Z5990,Z1858,Z1858⟩,⟨(R u113 Z2714 113),Z6810,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3829,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1335,(R (R Z5141 u78 78) u106 106),Z1335,Z1335⟩,⟨(R u103 Z2059 103),Z6160,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u24 Z2853 24),(R Z7030 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4318,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1431 60),Z5373,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2328 109),Z6396,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3048 u124 124),(R Z7292 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z967,(R (R Z4775 u8 8) u72 72),Z967,Z967⟩,⟨(R u93 Z1580 93),Z5586,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),Z6614,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3321,Z7625,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3660,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1155 24),(R (R Z4872 u8 8) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1924,(R Z6026 u64 64),Z1924,Z1924⟩,⟨Z2768,Z6860,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1358,Z5212,Z1358,Z1358⟩,⟨Z2156,(R Z6208 u44 44),Z2156,Z2156⟩,⟨(R Z2889 u88 88),Z7148,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4394 u106 106),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1476 29),Z5430,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2382,Z6436,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7372,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u24 Z994 24),(R (R Z4794 u8 8) u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u80 Z1644 80),Z5654,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2552 113),(R Z6648 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3373,(R Z7716 u44 44),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R Z7800 u44 44),(R u65 Z19 65)⟩,⟨Z1025,(R (R Z4817 u8 8) u72 72),Z1025,Z1025⟩,⟨(R (R Z1763 u97 97) u106 106),Z5757,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6694,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3758,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1210 24),(R Z5063 u78 78),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1972,Z6086,Z1972,Z1972⟩,⟨Z2789,Z6911,Z2789,Z2789⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4015 u8 8) u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1396,Z5313,Z1396,Z1396⟩,⟨Z2231,(R Z6268 u44 44),Z2231,Z2231⟩,⟨(R u60 Z2961 60),Z7238,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z894,(R Z4671 u106 106),Z894,Z894⟩,⟨(R u29 Z1501 29),Z5477,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6525,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),(R Z7539 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3551,(R Z7825 u44 44),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),(R (R Z4837 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u99 Z1846 99),Z5958,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2673,(R Z6757 u44 44),Z2673,Z2673⟩⟩,⟨⟨Z292,Z3800,Z292,Z292⟩,⟨(R u93 Z1293 93),(R Z5100 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,Z6132,Z2030,Z2030⟩,⟨(R u103 Z2830 103),(R Z6991 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z562 u76 76),Z4190,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1418,Z5340,Z1418,Z1418⟩,⟨(R u109 Z2315 109),Z6364,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3011,Z7270,Z3011,Z3011⟩⟩,⟨⟨Z932,(R (R (R Z4762 u8 8) u72 72) u78 78),Z932,Z932⟩,⟨(R Z1552 u78 78),Z5538,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2491 49),Z6562,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3305,(R Z7590 u44 44),Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z87,Z3613,Z87,Z87⟩,⟨Z1139,(R (R Z4857 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1862,(R Z6002 u44 44),Z1862,Z1862⟩,⟨Z2734,Z6829,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z342 103),Z3860,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1342,(R Z5148 u78 78),Z1342,Z1342⟩,⟨Z2067,(R Z6168 u64 64),Z2067,Z2067⟩,⟨Z2867,Z7047,Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4331,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1441,Z5384,Z1441,Z1441⟩,⟨(R u45 Z2332 45),Z6408,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u60 Z3054 60),Z7330,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z979,(R (R Z4780 u8 8) u72 72),Z979,Z979⟩,⟨(R u93 Z1590 93),Z5599,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6622,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3331,Z7689,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3691,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1186,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1186,Z1186⟩,⟨Z1936,Z6038,Z1936,Z1936⟩,⟨Z2772,(R Z6866 u44 44),Z2772,Z2772⟩⟩,⟨⟨(R u12 Z460 12),Z3883,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1368,Z5237,Z1368,Z1368⟩,⟨(R Z2160 u44 44),Z6216,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2893,(R (R Z7157 u44 44) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z813 80),Z4422,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1485 93),Z5438,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),Z6444,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3179 u64 64),(R Z7381 u44 44),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z998,(R (R Z4799 u8 8) u72 72),Z998,Z998⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5679,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),Z6654,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3384,(R Z7726 u64 64),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,Z7804,(R u65 Z24 65)⟩,⟨Z1035,(R (R Z4822 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u99 Z1800 99),Z5784,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6704,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1219 24),(R Z5076 u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1976,Z6094,Z1976,Z1976⟩,⟨(R Z2810 u39 39),(R Z6931 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z524,(R (R Z4034 u8 8) u72 72),Z524,Z524⟩,⟨Z1404,Z5317,Z1404,Z1404⟩,⟨(R (R Z2290 u76 76) u106 106),Z6276,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2990,(R Z7247 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z908,Z4718,Z908,Z908⟩,⟨(R u29 Z1505 29),Z5497,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2471 80),Z6538,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3258,(R Z7548 u44 44),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R (R Z7831 u44 44) u64 64),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z4842 u8 8) u72 72) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u99 Z1850 99),Z5966,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R Z2678 u124 124),(R Z6772 u44 44),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3813,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1321,(R Z5111 u78 78),Z1321,Z1321⟩,⟨Z2047,(R Z6144 u44 44),Z2047,Z2047⟩,⟨Z2840,Z7011,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z568 12),Z4234,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u60 Z1422 60),Z5347,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2319 109),Z6380,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3038,(R Z7276 u44 44),Z3038,Z3038⟩⟩,⟨⟨Z941,(R (R (R Z4767 u8 8) u72 72) u78 78),Z941,Z941⟩,⟨(R u29 Z1556 29),Z5547,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),(R Z6567 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3312 u124 124),Z7607,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1143 u88 88),(R (R Z4862 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1871,Z6010,Z1871,Z1871⟩,⟨Z2749,(R Z6838 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u103 Z346 103),Z3866,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1348,(R Z5159 u78 78),Z1348,Z1348⟩,⟨(R Z2082 u72 72),Z6182,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2872,Z7099,Z2872,Z2872⟩⟩,⟨⟨(R Z695 u16 16),Z4354,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5401 u106 106),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2336 45),Z6420,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7346 u44 44),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z985,(R (R Z4785 u8 8) u72 72),Z985,Z985⟩,⟨(R u93 Z1594 93),(R Z5618 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),(R Z6630 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3339,(R Z7705 u44 44),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3707,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1193,(R (R Z4889 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1951,Z6052,Z1951,Z1951⟩,⟨Z2776,(R Z6873 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u12 Z472 12),(R (R (R Z3979 u8 8) u72 72) u78 78),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1380,(R Z5261 u106 106),Z1380,Z1380⟩,⟨(R (R Z2211 u35 35) u44 44),Z6224,(R (R Z2211 u35 35) u44 44),(R (R Z2211 u35 35) u44 44)⟩,⟨(R u113 Z2928 113),(R Z7172 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4463,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u93 Z1489 93),Z5445,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6496,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3195,Z7390,Z3195,Z3195⟩⟩,⟨⟨(R u24 Z1002 24),(R (R Z4803 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1723,Z5719,Z1723,Z1723⟩,⟨Z2575,Z6664,Z2575,Z2575⟩,⟨Z3433,(R Z7747 u64 64),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3501,(R Z7811 u64 64),(R u65 Z29 65)⟩,⟨Z1039,(R (R Z4827 u8 8) u72 72),Z1039,Z1039⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5801 u106 106),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u60 Z2648 60),(R Z6730 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z247,Z3767,Z247,Z247⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z5087 u78 78),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u103 Z2013 103),Z6108,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2818,(R Z6958 u64 64),Z2818,Z2818⟩⟩,⟨⟨Z551,(R (R Z4043 u8 8) u72 72),Z551,Z551⟩,⟨Z1409,Z5325,Z1409,Z1409⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6288,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7252,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z923,(R (R (R Z4753 u8 8) u72 72) u78 78),Z923,Z923⟩,⟨(R u29 Z1509 29),Z5522,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2476 80),Z6546,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3263,(R Z7556 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R Z7839 u64 64),(R u65 Z64 65)⟩,⟨(R u24 Z1099 24),(R (R Z4847 u8 8) u72 72),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u99 Z1854 99),Z5978,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u49 Z2682 49),(R Z6799 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z314,Z3820,Z314,Z314⟩,⟨Z1328,(R (R Z5131 u78 78) u106 106),Z1328,Z1328⟩,⟨(R (R Z2055 u8 8) u39 39),Z6152,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2846,(R Z7018 u44 44),Z2846,Z2846⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4258,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u12 Z1427 12),(R Z5356 u106 106),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2323 109),Z6388,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3044,(R Z7282 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z958,(R (R Z4771 u8 8) u72 72),Z958,Z958⟩,⟨(R u29 Z1566 29),Z5555,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),Z6606,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3317,(R Z7614 u44 44),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1147 u88 88),(R (R Z4867 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1905 109),Z6018,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,(R Z6847 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,(R (R Z5176 u78 78) u106 106),Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z6194,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2880,(R Z7130 u44 44),Z2880,Z2880⟩⟩,⟨⟨(R Z747 u16 16),Z4370,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1469 29),Z5422,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2357 109),Z6428,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7355 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z4789 u8 8) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5636 u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6638 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3353,(R Z7712 u44 44),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3716,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1198 u88 88),(R (R Z4894 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1961,Z6070,Z1961,Z1961⟩,⟨Z2780,Z6884,Z2780,Z2780⟩⟩,⟨⟨Z484,(R (R Z3990 u8 8) u72 72),Z484,Z484⟩,⟨Z1384,Z5271,Z1384,Z1384⟩,⟨Z2219,Z6238,Z2219,Z2219⟩,⟨Z2942,(R Z7187 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4498,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1493 93),(R Z5457 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),(R Z6508 u44 44),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3205,(R Z7494 u44 44),Z3205,Z3205⟩⟩,⟨⟨(R u24 Z1007 24),(R (R Z4808 u8 8) u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1736,(R Z5732 u106 106),Z1736,Z1736⟩,⟨(R u49 Z2586 49),Z6674,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3452,(R (R Z7753 u44 44) u64 64),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3462,(R Z7797 u44 44),(R u1 Z8 1)⟩,⟨Z1019,(R (R Z4814 u8 8) u72 72),Z1019,Z1019⟩,⟨(R (R Z1760 u97 97) u106 106),Z5748,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6688 u64 64),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3735,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 Z1205 24),(R (R Z4903 u8 8) u72 72),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1968,Z6080,Z1968,Z1968⟩,⟨Z2785,Z6907,Z2785,Z2785⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4006 u8 8) u72 72),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1391,Z5283,Z1391,Z1391⟩,⟨Z2225,Z6256,Z2225,Z2225⟩,⟨(R u60 Z2957 60),(R Z7220 u44 44),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4574,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1498 93),Z5472,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,Z6518,Z2435,Z2435⟩,⟨Z3211,Z7520,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,(R Z7820 u44 44),(R u1 Z37 1)⟩,⟨(R u29 Z1056 29),(R (R Z4833 u8 8) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1837,Z5879,Z1837,Z1837⟩,⟨Z2666,Z6744,Z2666,Z2666⟩⟩,⟨⟨(R Z271 u8 8),Z3794,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u93 Z1286 93),(R (R Z5095 u78 78) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6126,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u103 Z2823 103),(R Z6985 u44 44),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4134 u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1414,(R Z5333 u106 106),Z1414,Z1414⟩,⟨(R u45 Z2312 45),Z6358,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3005 60),Z7266,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z929,(R (R (R Z4758 u8 8) u72 72) u78 78),Z929,Z929⟩,⟨(R u93 Z1531 93),Z5533,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2481 80),Z6556,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3299,Z7582,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R Z7848 u64 64),(R u65 Z69 65)⟩,⟨Z1127,(R (R Z4853 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1859,Z5992,Z1859,Z1859⟩,⟨(R u113 Z2719 113),(R Z6811 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3854,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1336,(R Z5142 u78 78),Z1336,Z1336⟩,⟨(R u103 Z2061 103),Z6162,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u24 Z2856 24),Z7043,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4319,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5378,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨Z2329,(R Z6398 u64 64),Z2329,Z2329⟩,⟨(R Z3049 u124 124),Z7307,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z968,(R (R (R Z4777 u8 8) u72 72) u106 106),Z968,Z968⟩,⟨(R u93 Z1581 93),Z5587,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z6616,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3325,(R Z7626 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1158 24),(R (R Z4874 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1925,(R Z6028 u64 64),Z1925,Z1925⟩,⟨Z2769,(R Z6862 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z452 65),Z3880,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1359,Z5213,Z1359,Z1359⟩,⟨(R Z2157 u44 44),Z6210,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2890 u88 88),(R Z7151 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u80 Z757 80),Z4402,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1477 29),Z5433,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),Z6438,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7373,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z4795 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u80 Z1648 80),Z5662,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2553 113),(R (R Z6650 u44 44) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3375,(R (R Z7717 u44 44) u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R Z7801 u44 44),(R u65 Z20 65)⟩,⟨Z1029,(R (R (R Z4819 u8 8) u72 72) u106 106),Z1029,Z1029⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5772 u106 106),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2614 113),Z6696,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3759,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1212 24),(R Z5064 u78 78),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1973,Z6088,Z1973,Z1973⟩,⟨Z2796,Z6912,Z2796,Z2796⟩⟩,⟨⟨(R u12 Z518 12),(R (R (R Z4022 u8 8) u72 72) u106 106),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1400,Z5314,Z1400,Z1400⟩,⟨(R u99 Z2235 99),Z6270,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u60 Z2962 60),Z7240,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z904,Z4687,Z904,Z904⟩,⟨(R u29 Z1502 29),Z5479,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6528,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R Z3235 u64 64),(R Z7545 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3559,(R (R Z7826 u44 44) u64 64),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),(R (R Z4838 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u99 Z1847 99),Z5960,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2675 u124 124),Z6761,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3803,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1299 93),(R Z5101 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2041,Z6138,Z2041,Z2041⟩,⟨(R u103 Z2832 103),(R Z6994 u44 44),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z563 u76 76),Z4194,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u12 Z1419 12),Z5341,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2316 109),(R Z6374 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3016,(R Z7271 u64 64),Z3016,Z3016⟩⟩,⟨⟨Z933,(R (R (R Z4763 u8 8) u72 72) u78 78),Z933,Z933⟩,⟨Z1553,Z5540,Z1553,Z1553⟩,⟨(R u49 Z2495 49),Z6564,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3306,(R Z7596 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z88,Z88⟩,⟨Z1140,(R (R Z4858 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1863,(R Z6004 u44 44),Z1863,Z1863⟩,⟨Z2736,Z6831,Z2736,Z2736⟩⟩,⟨⟨Z343,Z3861,Z343,Z343⟩,⟨Z1344,(R (R Z5150 u78 78) u106 106),Z1344,Z1344⟩,⟨Z2068,Z6170,Z2068,Z2068⟩,⟨Z2868,(R Z7067 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R Z692 u16 16),Z4334,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1444,Z5386,Z1444,Z1444⟩,⟨(R u45 Z2333 45),Z6410,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u60 Z3056 60),(R Z7331 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z980,(R (R Z4782 u8 8) u72 72),Z980,Z980⟩,⟨(R u93 Z1591 93),(R Z5610 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),Z6624,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3333,(R Z7690 u44 44),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3694,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1187,(R (R (R Z4885 u8 8) u72 72) u106 106),Z1187,Z1187⟩,⟨Z1937,Z6046,Z1937,Z1937⟩,⟨Z2773,(R Z6867 u44 44),Z2773,Z2773⟩⟩,⟨⟨Z465,Z3885,Z465,Z465⟩,⟨Z1369,Z5238,Z1369,Z1369⟩,⟨(R Z2162 u44 44),Z6218,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u49 Z2895 49),Z7165,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4426,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1486 93),Z5439,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),(R Z6446 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3181 u64 64),(R (R Z7382 u44 44) u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z999,(R (R Z4800 u8 8) u72 72),Z999,Z999⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5707,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),Z6656,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3385,(R Z7729 u64 64),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R Z7807 u64 64),(R u65 Z25 65)⟩,⟨(R Z1036 u88 88),(R (R Z4824 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5788,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2628,(R Z6708 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1223 24),(R Z5077 u78 78),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u103 (R u99 Z2004 99) 103),(R Z6100 u64 64),(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2815,Z6948,Z2815,Z2815⟩⟩,⟨⟨Z529,(R (R Z4035 u8 8) u72 72),Z529,Z529⟩,⟨Z1406,Z5318,Z1406,Z1406⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6278,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R (R Z2993 u106 106) u124 124),Z7249,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z920,Z4731,Z920,Z920⟩,⟨(R u29 Z1506 29),Z5508,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2472,Z6540,Z2472,Z2472⟩,⟨Z3259,(R (R Z7551 u44 44) u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R (R Z7832 u44 44) u64 64),(R u1 Z45 1)⟩,⟨Z1091,(R (R Z4843 u8 8) u72 72),Z1091,Z1091⟩,⟨(R u99 Z1851 99),Z5968,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2679 u124 124),(R Z6778 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z298 u78 78),Z3816,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1322,(R Z5117 u78 78),Z1322,Z1322⟩,⟨(R Z2051 u39 39),Z6146,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2841,(R Z7015 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z573 12),Z4235,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5350,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2320 109),Z6382,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3041,(R (R Z7277 u44 44) u64 64),Z3041,Z3041⟩⟩,⟨⟨Z953,(R (R Z4768 u8 8) u72 72),Z953,Z953⟩,⟨(R u29 Z1557 29),Z5549,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),(R Z6568 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3313 u124 124),Z7608,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3619,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1144 u88 88),(R (R Z4863 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1879 45),Z6012,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2750,Z6840,Z2750,Z2750⟩⟩,⟨⟨(R Z347 u72 72),Z3868,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1349,(R Z5161 u78 78),Z1349,Z1349⟩,⟨Z2083,Z6184,Z2083,Z2083⟩,⟨Z2874,(R Z7100 u44 44),Z2874,Z2874⟩⟩,⟨⟨Z696,Z4355,Z696,Z696⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5402 u106 106),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2337 45),(R Z6422 u44 44),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7351,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z986,(R (R Z4786 u8 8) u72 72),Z986,Z986⟩,⟨(R u93 Z1595 93),Z5619,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),(R Z6632 u44 44),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3341,Z7707,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3708,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1195 u88 88),(R (R Z4890 u8 8) u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1953,Z6058,Z1953,Z1953⟩,⟨Z2777,Z6876,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z3982 u8 8) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1381,Z5264,Z1381,Z1381⟩,⟨(R Z2212 u44 44),Z6226,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2933 113),Z7178,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4466,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1490 93),(R Z5447 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2411 109),Z6502,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3196,(R Z7394 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z1004,(R (R Z4804 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1729,Z5721,Z1729,Z1729⟩,⟨(R u49 Z2576 49),Z6668,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3434,(R Z7748 u44 44),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3505,Z7813,(R u65 Z31 65)⟩,⟨(R Z1040 u88 88),(R (R Z4828 u8 8) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1818,Z5803,Z1818,Z1818⟩,⟨Z2651,Z6734,Z2651,Z2651⟩⟩,⟨⟨Z255,Z3771,Z255,Z255⟩,⟨Z1254,(R Z5088 u78 78),Z1254,Z1254⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6114,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u103 Z2819 103),(R Z6964 u44 44),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z555,(R (R Z4046 u8 8) u72 72),Z555,Z555⟩,⟨Z1410,Z5326,Z1410,Z1410⟩,⟨(R u45 Z2297 45),(R Z6290 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2997 u106 106),Z7253,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z924,(R (R (R Z4754 u8 8) u72 72) u78 78),Z924,Z924⟩,⟨(R u29 Z1510 29),Z5523,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2477 80),Z6548,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3292,Z7559,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,Z7844,(R u65 Z65 65)⟩,⟨(R u24 Z1107 24),(R (R Z4848 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1855,Z5980,Z1855,Z1855⟩,⟨Z2705,Z6800,Z2705,Z2705⟩⟩,⟨⟨(R Z321 u8 8),Z3821,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1329,(R Z5136 u78 78),Z1329,Z1329⟩,⟨(R Z2056 u8 8),Z6154,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u24 Z2847 24),(R Z7020 u44 44),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4266,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u60 Z1428 60),Z5364,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2324 109),Z6390,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3045,Z7285,Z3045,Z3045⟩⟩,⟨⟨Z959,(R (R Z4772 u8 8) u72 72),Z959,Z959⟩,⟨(R u29 Z1567 29),Z5557,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),Z6608,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3318,(R (R Z7617 u44 44) u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,(R (R (R Z4869 u8 8) u72 72) u106 106),Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z6020,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2762,(R Z6856 u44 44),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z440 65),Z3876,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,(R (R Z5177 u78 78) u106 106),Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z6196,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2883,(R Z7136 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R Z748 u16 16),Z4374,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1471 29),(R Z5424 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2358 109),Z6430,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7358,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z991,(R (R Z4790 u8 8) u72 72),Z991,Z991⟩,⟨(R u80 Z1638 80),Z5648,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2549 113),(R Z6640 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3357,(R Z7713 u44 44),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3718,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1199 u88 88),(R (R Z4896 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1962,Z6072,Z1962,Z1962⟩,⟨Z2781,(R Z6894 u44 44),Z2781,Z2781⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z3991 u8 8) u72 72),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1385,Z5272,Z1385,Z1385⟩,⟨(R u99 Z2220 99),Z6240,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2946,Z7205,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4507,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1494 93),Z5462,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z6510,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3206,Z7495,Z3206,Z3206⟩⟩,⟨⟨(R u24 Z1008 24),(R (R Z4809 u8 8) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1737,(R Z5734 u106 106),Z1737,Z1737⟩,⟨(R u49 Z2588 49),Z6676,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3454,(R Z7758 u64 64),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3463,(R Z7798 u44 44),(R u1 Z11 1)⟩,⟨Z1023,(R (R Z4815 u8 8) u72 72),Z1023,Z1023⟩,⟨(R Z1761 u97 97),Z5752,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2605 113),Z6690,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z194,Z3737,Z194,Z194⟩,⟨(R u24 Z1206 24),(R Z5058 u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1969,Z6082,Z1969,Z1969⟩,⟨Z2786,Z6909,Z2786,Z2786⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z4007 u8 8) u72 72),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1394,(R Z5297 u106 106),Z1394,Z1394⟩,⟨(R u99 Z2229 99),Z6262,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u60 Z2958 60),Z7225,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4593 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1499 93),(R Z5474 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6520,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3232 u64 64),(R Z7524 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R Z7821 u44 44),(R u1 Z38 1)⟩,⟨(R u29 Z1057 29),(R (R Z4834 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1843 u35 35) u44 44),Z5954,(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,⟨Z2667,(R Z6747 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R Z273 u8 8),Z3795,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u93 Z1287 93),(R Z5096 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6128,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u103 Z2827 103),Z6987,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4162 u78 78) u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1416 12),Z5334,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2313 109),Z6360,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3006 60),Z7267,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z930,(R (R (R Z4759 u8 8) u72 72) u78 78),Z930,Z930⟩,⟨(R u93 Z1533 93),(R Z5535 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2482,Z6558,Z2482,Z2482⟩,⟨Z3300,Z7586,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,(R Z7850 u64 64),(R u65 Z70 65)⟩,⟨Z1128,(R (R Z4854 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1860,Z5998,Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z6812,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z340,Z3858,Z340,Z340⟩,⟨Z1337,(R Z5144 u78 78),Z1337,Z1337⟩,⟨(R u103 Z2062 103),Z6164,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u24 Z2859 24),Z7045,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4322,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5380,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2330 45),(R Z6400 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3050 u124 124),Z7314,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z969,(R (R Z4778 u8 8) u72 72),Z969,Z969⟩,⟨(R u93 Z1582 93),Z5588,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6618,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3327,(R Z7629 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3689,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1161,(R (R Z4875 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1930,Z6030,Z1930,Z1930⟩,⟨Z2770,(R Z6863 u44 44),Z2770,Z2770⟩⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,⟨Z1360,(R Z5215 u106 106),Z1360,Z1360⟩,⟨(R Z2158 u44 44),Z6212,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2891 u88 88),(R Z7152 u44 44),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u80 Z758 80),Z4407,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1483 29),Z5434,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2385 45),Z6440,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7374,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z4797 u8 8) u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u80 Z1651 80),Z5667,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2554 113),(R (R Z6651 u44 44) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3378,(R Z7722 u64 64),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R (R Z7802 u44 44) u64 64),(R u65 Z21 65)⟩,⟨Z1030,(R (R Z4820 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5777,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6698 u64 64),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1214 24),(R Z5073 u78 78),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1974,Z6090,Z1974,Z1974⟩,⟨Z2802,Z6915,Z2802,Z2802⟩⟩,⟨⟨(R u12 Z519 12),(R (R (R Z4023 u8 8) u72 72) u106 106),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1401,Z5315,Z1401,Z1401⟩,⟨Z2238,Z6272,Z2238,Z2238⟩,⟨Z2965,(R Z7241 u44 44),Z2965,Z2965⟩⟩,⟨⟨Z906,Z4706,Z906,Z906⟩,⟨(R u29 Z1503 29),(R Z5493 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6530 u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3237,(R Z7546 u44 44),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3561,(R (R Z7829 u44 44) u64 64),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),(R (R Z4839 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u99 Z1848 99),Z5962,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2676 u124 124),(R Z6763 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3810,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1304,(R Z5103 u78 78),Z1304,Z1304⟩,⟨Z2042,Z6140,Z2042,Z2042⟩,⟨(R u103 Z2833 103),(R Z7000 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z564,Z4198,Z564,Z564⟩,⟨(R u60 Z1420 60),Z5342,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2317 109),(R Z6376 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3018,(R Z7273 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z934,(R (R (R Z4764 u8 8) u72 72) u78 78),Z934,Z934⟩,⟨(R u29 Z1554 29),Z5541,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),(R Z6565 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3310,(R Z7605 u44 44),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1141,(R (R Z4859 u8 8) u72 72),Z1141,Z1141⟩,⟨Z1864,Z6006,Z1864,Z1864⟩,⟨Z2742,(R Z6832 u44 44),Z2742,Z2742⟩⟩,⟨⟨(R u103 Z344 103),Z3863,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1345,(R Z5155 u78 78),Z1345,Z1345⟩,⟨Z2070,Z6178,Z2070,Z2070⟩,⟨Z2869,(R Z7088 u44 44),Z2869,Z2869⟩⟩,⟨⟨(R Z693 u16 16),(R Z4342 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1450,Z5388,Z1450,Z1450⟩,⟨(R u45 Z2334 45),Z6412,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u60 Z3061 60),Z7343,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z983,(R (R Z4783 u8 8) u72 72),Z983,Z983⟩,⟨(R u93 Z1592 93),Z5613,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),(R Z6626 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3335,Z7692,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z141,Z3696,Z141,Z141⟩,⟨Z1190,(R (R (R Z4887 u8 8) u72 72) u106 106),Z1190,Z1190⟩,⟨Z1940,Z6048,Z1940,Z1940⟩,⟨Z2774,(R (R Z6868 u44 44) u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u12 Z470 12),Z3886,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1370,Z5249,Z1370,Z1370⟩,⟨Z2189,Z6220,Z2189,Z2189⟩,⟨(R u113 Z2921 113),(R Z7166 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4450,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1487 93),Z5441,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),(R Z6448 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3182 u64 64),Z7383,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u24 Z1000 24),(R (R Z4801 u8 8) u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5716,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),Z6658,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3417,(R Z7741 u44 44),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,Z7808,(R u65 Z26 65)⟩,⟨(R Z1037 u88 88),(R (R Z4825 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z5798 u106 106),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u60 Z2645 60),(R Z6712 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3764,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z5078 u78 78),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6102,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u103 Z2816 103),Z6951,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z531,(R (R Z4041 u8 8) u72 72),Z531,Z531⟩,⟨Z1407,(R Z5320 u106 106),Z1407,Z1407⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6280,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R Z2994 u124 124),(R Z7250 u44 44),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z921,(R (R (R Z4751 u8 8) u72 72) u78 78),Z921,Z921⟩,⟨(R u29 Z1507 29),Z5512,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2473,(R Z6542 u44 44),Z2473,Z2473⟩,⟨Z3260,Z7552,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3569,Z7833,(R u65 Z62 65)⟩,⟨Z1095,(R (R Z4844 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u99 Z1852 99),Z5974,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R Z2680 u124 124),Z6793,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3817,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1323,(R Z5118 u78 78),Z1323,Z1323⟩,⟨(R (R Z2053 u8 8) u39 39),Z6148,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2843,(R Z7016 u44 44),Z2843,Z2843⟩⟩,⟨⟨(R u12 Z579 12),Z4239,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1425 12),Z5353,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2321 109),Z6384,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3042,Z7278,Z3042,Z3042⟩⟩,⟨⟨Z954,(R (R Z4769 u8 8) u72 72),Z954,Z954⟩,⟨(R u29 Z1564 29),(R Z5552 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),(R Z6602 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3314,(R Z7611 u64 64),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1145 u88 88),(R (R Z4864 u8 8) u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1894 u39 39),Z6014,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2752,(R Z6841 u44 44),Z2752,Z2752⟩⟩,⟨⟨(R u1 Z408 1),Z3873,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1351,(R Z5163 u78 78),Z1351,Z1351⟩,⟨(R u45 Z2084 45),Z6190,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2877,(R Z7106 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z724,Z4362,Z724,Z724⟩,⟨(R (R Z1465 u76 76) u124 124),Z5418,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2338 45),(R Z6424 u44 44),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7352 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z988,(R (R Z4787 u8 8) u72 72),Z988,Z988⟩,⟨Z1604,Z5621,Z1604,Z1604⟩,⟨(R u49 Z2530 49),(R Z6634 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3351,Z7709,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z177,Z3710,Z177,Z177⟩,⟨(R Z1196 u88 88),(R (R Z4892 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1956,Z6062,Z1956,Z1956⟩,⟨Z2778,(R Z6877 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z476,(R (R Z3983 u8 8) u72 72),Z476,Z476⟩,⟨Z1382,Z5266,Z1382,Z1382⟩,⟨(R (R Z2214 u35 35) u44 44),(R Z6230 u64 64),(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨(R u113 Z2934 113),Z7180,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z4486 u106 106),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1491 93),Z5452,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),Z6504,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3198,(R Z7397 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z1005,(R (R (R Z4806 u8 8) u72 72) u106 106),Z1005,Z1005⟩,⟨Z1730,Z5723,Z1730,Z1730⟩,⟨(R u49 Z2577 49),(R Z6670 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3439,(R Z7749 u44 44),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3506,(R Z7814 u64 64),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1041 u88 88),(R (R Z4829 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1830,Z5806,Z1830,Z1830⟩,⟨Z2660,Z6735,Z2660,Z2660⟩⟩,⟨⟨Z256,Z3773,Z256,Z256⟩,⟨(R u29 Z1255 29),(R Z5089 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6116,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2820,Z6965,Z2820,Z2820⟩⟩,⟨⟨Z556,(R (R Z4047 u8 8) u72 72),Z556,Z556⟩,⟨Z1411,Z5328,Z1411,Z1411⟩,⟨(R u45 Z2298 45),(R Z6292 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7255,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z925,(R (R (R Z4755 u8 8) u72 72) u78 78),Z925,Z925⟩,⟨(R u93 Z1527 93),Z5528,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2478,Z6550,Z2478,Z2478⟩,⟨Z3293,(R Z7560 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R Z7845 u64 64),(R u65 Z66 65)⟩,⟨(R u24 Z1108 24),(R (R Z4849 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1856,Z5986,Z1856,Z1856⟩,⟨(R u113 Z2708 113),(R Z6805 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3823,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1330,(R Z5137 u78 78),Z1330,Z1330⟩,⟨(R u103 Z2057 103),Z6156,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u24 Z2850 24),(R (R Z7021 u44 44) u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4310,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5366 u106 106),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2325 109),Z6392,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3046 u124 124),(R Z7286 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z960,(R (R Z4773 u8 8) u72 72),Z960,Z960⟩,⟨(R u29 Z1568 29),Z5582,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),Z6610,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3319,(R Z7622 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1149 24),(R (R Z4870 u8 8) u72 72),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6022,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2763,Z6857,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z441 65),Z3877,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R Z5192 u78 78),Z1356,Z1356⟩,⟨(R u109 Z2128 109),Z6202,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2887,(R Z7145 u44 44),Z2887,Z2887⟩⟩,⟨⟨Z750,Z4382,Z750,Z750⟩,⟨(R u29 Z1472 29),Z5427,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2363 109),Z6432,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7361 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z992,(R (R (R Z4792 u8 8) u72 72) u106 106),Z992,Z992⟩,⟨Z1639,Z5652,Z1639,Z1639⟩,⟨(R u113 Z2550 113),(R Z6644 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3359,(R Z7714 u44 44),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3719,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1200,(R (R Z4897 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1963,(R Z6074 u44 44),Z1963,Z1963⟩,⟨Z2782,Z6903,Z2782,Z2782⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z3994 u8 8) u72 72),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1388,Z5275,Z1388,Z1388⟩,⟨Z2222,Z6242,Z2222,Z2222⟩,⟨(R u60 Z2947 60),Z7209,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4526 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1495 93),Z5464,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6512,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3207,(R Z7500 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z1009,(R (R Z4811 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1750,(R Z5736 u106 106),Z1750,Z1750⟩,⟨(R u49 Z2590 49),Z6680,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3456,Z7761,Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36745 ok36745)
