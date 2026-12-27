import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s23238 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100060054945846) (lf 57349) (lf 57349)) (node (lf 62126769446957) (lf 9298059833138968330294) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804250415255) (lf 5239505895649074839560) (lf 135804250415255) (lf 135804250415255)) (lf 136905641320629)) (node (node (lf 13624254603) (lf 112156629106755) (lf 13624254603) (lf 13624254603)) (node (lf 1564843) (lf 918844280381472840) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 91269397528596) (lf 8523620447) (lf 8523620447)) (lf 136905708437720)) (node (node (lf 1220749) (lf 6715425585324827770924) (lf 1220749) (lf 1220749)) (node (lf 1035937878814244998) (lf 1144050653250650208) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 129755526299716) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 127555161325704) (lf 95663954706478) (lf 127555161325704) (lf 127555161325704)) (node (lf 61028197556295) (lf 16845668388) (lf 61028197556295) (lf 61028197556295)) (lf 9298240007368016167116) (lf 3473789))) (node (node (node (lf 1597587) (lf 1116999922186387510) (lf 1597587) (lf 1597587)) (node (lf 3557072917) (lf 8855401025763917086774) (lf 3557072917) (lf 3557072917)) (node (lf 5973401673) (lf 127552476479496) (lf 5973401673) (lf 5973401673)) (lf 9298276040563618382004)) (node (node (lf 11745222795) (lf 138549404860494) (lf 11745222795) (lf 11745222795)) (node (lf 1548461) (lf 1144026463994495052) (lf 1548461) (lf 1548461)) (node (lf 106994141370981130044981282) (lf 118757322850326) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 114852565098911132447113276)) (node (node (lf 1368227) (lf 900814489917128748) (lf 1368227) (lf 1368227)) (node (lf 4899512329) (lf 1130534357481406472) (lf 4899512329) (lf 4899512329)) (lf 136905372803303) (lf 3359055)) (node (node (lf 90673421238059478307651596) (lf 8855256909476329340980) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 925769) (lf 1130531061630828592) (lf 925769) (lf 925769)) (lf 140203907735783) (lf 954857684640227372))) (node (node (node (lf 13221601413) (lf 13086867520) (lf 13221601413) (lf 13221601413)) (node (lf 3691307031) (lf 954873077803057216) (lf 3691307031) (lf 3691307031)) (node (lf 778333) (lf 118756651761676) (lf 778333) (lf 778333)) (lf 136905775538359)) (node (node (lf 12013707411) (lf 1080981565829988419) (lf 12013707411) (lf 12013707411)) (node (lf 1441187619047702576) (lf 9372081008709192351820) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876069) (lf 8560172045895129923620) (lf 1876069) (lf 1876069)) (lf 1148555360443547838)) (node (node (lf 8412526040113556504708) (lf 1144008871808598060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595131529) (lf 1130531059349127182) (lf 128106595131529) (lf 128106595131529)) (lf 9150666052579048063176) (lf 3539297)) (node (node (lf 1433647) (lf 918833286473154612) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 1130538759554515012) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 62129856913457) (lf 107214061436974))) (node (node (node (lf 10134560903) (lf 918844288233209928) (lf 10134560903) (lf 10134560903)) (node (lf 8120705079) (lf 138546787237952) (lf 8120705079) (lf 8120705079)) (node (lf 1126021967398977738) (lf 90169483231246) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 9372063017957162926262)) (node (node (lf 12282159251) (lf 1144046257687216240) (lf 12282159251) (lf 12282159251)) (node (lf 125908377247941) (lf 1135039055815114830) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 96768163708966) (lf 15906676901) (lf 15906676901)) (lf 3260709)) (node (node (lf 127005875298439) (lf 918829986595995694) (lf 127005875298439) (lf 127005875298439)) (node (lf 7315496973) (lf 1130538756333289492) (lf 7315496973) (lf 7315496973)) (lf 139104396091627) (lf 3228021)) (node (node (lf 96218744414351) (lf 1144013269855109172) (lf 96218744414351) (lf 96218744414351)) (node (lf 9002984002601856041108) (lf 1130538760896692312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577896691) (lf 98966985883700)))) (node (node (node (node (lf 1138821) (lf 900827140072210486) (lf 1138821) (lf 1138821)) (node (lf 132503030849709) (lf 8855355989767643299894) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061571270) (lf 81372987424776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139104933028069)) (node (node (lf 909820592747806859) (lf 1144026463994478659) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 2056363) (lf 1135017065582280776) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 118757188632596) (lf 17114587351) (lf 17114587351)) (lf 2056315)) (node (node (lf 120958896734348) (lf 9150395803058917769260) (lf 120958896734348) (lf 120958896734348)) (node (lf 4899528773) (lf 2056219) (lf 4899528773) (lf 4899528773)) (node (lf 16040911047) (lf 134153707094086) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 11611234443) (lf 9371900848231422787630) (lf 11611234443) (lf 11611234443)) (node (lf 647245) (lf 1130522264866586662) (lf 647245) (lf 647245)) (lf 9298226494919463764140) (lf 3383707))) (node (node (node (lf 2483101701) (lf 1144014371850010678) (lf 2483101701) (lf 2483101701)) (node (lf 134702322573477) (lf 1080963973644025910) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385289) (lf 6051171644292049518604) (lf 5973385289) (lf 5973385289)) (lf 2023543)) (node (node (lf 3288457229) (lf 139646433083459) (lf 3288457229) (lf 3288457229)) (node (lf 4362592311) (lf 9298113888429124780108) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 7305658340891777351716) (lf 1876163) (lf 1876163)) (lf 1139548161054572732)) (node (node (lf 10773348927599370608674) (lf 9371864818334892130348) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7047159881) (lf 1130494775330652172) (lf 7047159881) (lf 7047159881)) (lf 16712016103) (lf 3359063)) (node (node (lf 130303739125901) (lf 98961281515572) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430150867) (lf 1130538758212337712) (lf 14430150867) (lf 14430150867)) (lf 140203773452463) (lf 1080958479508570156))) (node (node (node (lf 1105927) (lf 10939531328) (lf 1105927) (lf 1105927)) (node (lf 135801968418967) (lf 112155421147200) (lf 135801968418967) (lf 135801968418967)) (node (lf 778267) (lf 81373390077966) (lf 778267) (lf 778267)) (lf 136905775440087)) (node (node (lf 1220629) (lf 131952334995552) (lf 1220629) (lf 1220629)) (node (lf 680003) (lf 1135023662652096590) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 8707755005684329529380) (lf 7047258149) (lf 7047258149)) (lf 3195139)) (node (node (lf 10847144912193109418018) (lf 810743596881182766) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8560262138234951729288) (lf 16845488142) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726091) (lf 3309923)) (node (node (lf 61026049810471) (lf 9371864822732938641460) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311307530389) (lf 972886377069330459) (lf 119311307530389) (lf 119311307530389)) (lf 7584194609) (lf 1116999921649516590))) (node (node (node (lf 11208351879) (lf 963880284506996808) (lf 11208351879) (lf 11208351879)) (node (lf 991285) (lf 1135023662652096576) (lf 991285) (lf 991285)) (node (lf 8389402717) (lf 96766553096206) (lf 8389402717) (lf 8389402717)) (lf 66528440393817)) (node (node (lf 14429905047) (lf 1135043458626453624) (lf 14429905047) (lf 14429905047)) (node (lf 8412670172895966150788) (lf 1144052852273938510) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 129753513033766) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211559)) (node (node (lf 15637733541) (lf 1116988373153087534) (lf 15637733541) (lf 15637733541)) (node (lf 130305886871693) (lf 882787994900324374) (lf 130305886871693) (lf 130305886871693)) (lf 139104127639725) (lf 3211639)) (node (node (lf 7010555477762724118670) (lf 918834384642506806) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 65426915254343) (lf 1130534363923857512) (lf 65426915254343) (lf 65426915254343)) (lf 16577880243) (lf 963869282075697204)))) (node (node (node (node (lf 1138823) (lf 963870381587324982) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 100062001217590) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 90169080578056) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905641205941)) (node (node (lf 13758472331) (lf 10939531342) (lf 13758472331) (lf 13758472331)) (node (lf 4362575917) (lf 1144024264971386952) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 6493992586751244533782) (lf 843877) (lf 843877)) (lf 2089211)) (node (node (lf 1564815) (lf 7527091331768779194412) (lf 1564815) (lf 1564815)) (node (lf 5973286983) (lf 882780298318929928) (lf 5973286983) (lf 5973286983)) (node (lf 15503777959) (lf 134154915053656) (lf 15503777959) (lf 15503777959)) (lf 3227973)) (node (node (lf 8633859947400709554314) (lf 1135002771931267118) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 794703) (lf 1130537658029604902) (lf 794703) (lf 794703)) (lf 69826572574767) (lf 783720896249823267))) (node (node (node (lf 2483200005) (lf 109955995164736) (lf 2483200005) (lf 2483200005)) (node (lf 134702322458773) (lf 9150666024534118629430) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441764553) (lf 7305649320498383061004) (lf 119311441764553) (lf 119311441764553)) (lf 66528440148023)) (node (node (lf 401423) (lf 1080980466318344259) (lf 401423) (lf 401423)) (node (lf 8523341879) (lf 9371909871923351961676) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 7231916400593078714404) (lf 1892547) (lf 1892547)) (lf 14093884496544902529118)) (node (node (lf 11611185285) (lf 1080958476085739564) (lf 11611185285) (lf 11611185285)) (node (lf 119310502125765) (lf 16845471756) (lf 119310502125765) (lf 119310502125765)) (lf 16175145189) (lf 3391835)) (node (node (lf 130304812884133) (lf 1144013269854847028) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134419) (lf 1130512371275055172) (lf 14430134419) (lf 14430134419)) (lf 1144046262788374702) (lf 1135014320024813612))) (node (node (node (lf 4764803079) (lf 131948912074816) (lf 4764803079) (lf 4764803079)) (node (lf 1107989974220161174) (lf 1117004865827602496) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810635) (lf 6493992582353198022670) (lf 1810635) (lf 1810635)) (lf 140204310421687)) (node (node (lf 117110136283283) (lf 138549404860512) (lf 117110136283283) (lf 117110136283283)) (node (lf 1728707) (lf 1117010363385823310) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 118758262374436) (lf 7852564517) (lf 7852564517)) (lf 3449251)) (node (node (lf 11745419399) (lf 7527091332868290822190) (lf 11745419399) (lf 11745419399)) (node (lf 5302231115) (lf 882786895388696596) (lf 5302231115) (lf 5302231115)) (lf 9224444023324234301610) (lf 3342697)) (node (node (lf 91277957943850287122169870) (lf 1080962874132250676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704738771141) (lf 1130534361642156102) (lf 134704738771141) (lf 134704738771141)) (lf 132507057856689) (lf 819754099167117364))) (node (node (node (lf 13356032135) (lf 1135017070347386952) (lf 13356032135) (lf 13356032135)) (node (lf 516139) (lf 131948912312384) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 127552879132686) (lf 14832804045) (lf 14832804045)) (lf 8121131113)) (node (node (lf 188437) (lf 1144052852273938499) (lf 188437) (lf 188437)) (node (lf 98531217821732469624815622) (lf 9298239993616737894484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 108863462883376) (lf 7047274567) (lf 7047274567)) (lf 3375405)) (node (node (lf 11879620745) (lf 9150485876150976970798) (lf 11879620745) (lf 11879620745)) (node (lf 1062970472097464516) (lf 1130531059885998102) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507057823917) (lf 3342711)) (node (node (lf 8781505959783715618958) (lf 1116992771199598646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038939215151174) (lf 1130537662727225452) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 68727329415221) (lf 1080971125033140276)))) (node (node (node (node (lf 1204363) (lf 1080963977066709046) (lf 1204363) (lf 1204363)) (node (lf 12282388627) (lf 1144014369366589494) (lf 12282388627) (lf 12282388627)) (node (lf 5973401685) (lf 96766150443016) (lf 5973401685) (lf 5973401685)) (lf 139104664330421)) (node (node (lf 918828891447050372) (lf 131954482479182) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8389107757) (lf 112156629123148) (lf 8389107757) (lf 8389107757)) (node (lf 942183) (lf 7305658333195195957270) (lf 942183) (lf 942183)) (lf 14020088513050675347548)) (node (node (lf 303139) (lf 918828887084367916) (lf 303139) (lf 303139)) (node (lf 48933166964745) (lf 972852292208517128) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282160193960349040712) (lf 135255768875116) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162439)) (node (node (lf 59926672416805) (lf 7527091336166825705524) (lf 59926672416805) (lf 59926672416805)) (node (lf 7584096333) (lf 1130512369932877872) (lf 7584096333) (lf 7584096333)) (lf 69826438094895) (lf 878301994438541356))) (node (node (node (lf 10000343173) (lf 112163272884288) (lf 10000343173) (lf 10000343173)) (node (lf 1098977826827436180) (lf 9372062982216054931510) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311374647496) (lf 96766418878476) (lf 119311374647496) (lf 119311374647496)) (lf 69826975031351)) (node (node (lf 401417) (lf 1135023667417153620) (lf 401417) (lf 401417)) (node (lf 17114325175) (lf 9150666036628746534988) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 9002803831672416895012) (lf 1925283) (lf 1925283)) (lf 115457101795695841518534718)) (node (node (lf 15369281669) (lf 963864884700430380) (lf 15369281669) (lf 15369281669)) (node (lf 119310502125705) (lf 1130500273023090702) (lf 119310502125705) (lf 119310502125705)) (lf 136905372803273) (lf 3408225)) (node (node (lf 8707655931444491223180) (lf 8855337974269622157364) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 64327403610181) (lf 1130531062973005892) (lf 64327403610181) (lf 64327403610181)) (lf 62129856946281) (lf 95668450885678))) (node (node (node (lf 2617434119) (lf 138546787147840) (lf 2617434119) (lf 2617434119)) (node (lf 4362526773) (lf 117653516173376) (lf 4362526773) (lf 4362526773)) (node (lf 2056415) (lf 8560027918612425900046) (lf 2056415) (lf 2056415)) (lf 9372063017957968363734)) (node (node (lf 117110136283269) (lf 139646433230915) (lf 117110136283269) (lf 117110136283269)) (node (lf 97926681079912863791333380) (lf 136347495694414) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 9076861023945032040484) (lf 15638241477) (lf 15638241477)) (lf 3490065)) (node (node (lf 15503515783) (lf 8855256906177794457646) (lf 15503515783) (lf 15503515783)) (node (lf 1053954476615417994) (lf 1130531059751780372) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 68727060930605) (lf 3244399)) (node (node (lf 131403519221931) (lf 963869282746941492) (lf 131403519221931) (lf 131403519221931)) (node (lf 134704470204565) (lf 1130531064315183192) (lf 134704470204565) (lf 134704470204565)) (lf 132507124990128) (lf 900818892459933748))) (node (node (node (lf 13490004101) (lf 112163272900684) (lf 13490004101) (lf 13490004101)) (node (lf 1548467) (lf 1144046255204073536) (lf 1548467) (lf 1548467)) (node (lf 1810637) (lf 6125057704176870785044) (lf 1810637) (lf 1810637)) (lf 136905775456473)) (node (node (lf 172041) (lf 7527055302971760164908) (lf 172041) (lf 172041)) (node (lf 127007083520135) (lf 9150666042126304673878) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798663) (lf 108864805060676) (lf 7986798663) (lf 7986798663)) (lf 3408175)) (node (node (lf 96768164659336) (lf 9150503890549486485550) (lf 96768164659336) (lf 96768164659336)) (node (lf 8707854107422429315212) (lf 1130538756467507222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104127590605) (lf 3375485)) (node (node (lf 3288719405) (lf 7896107283534492270646) (lf 3288719405) (lf 3288719405)) (node (lf 135804250415315) (lf 16846274670) (lf 135804250415315) (lf 135804250415315)) (lf 68727329169461) (lf 1135006070465912884))))) (node (node (node (node (node (lf 548871) (lf 107214598045750) (lf 548871) (lf 548871)) (node (lf 7583703085) (lf 9371846809433940754486) (lf 7583703085) (lf 7583703085)) (node (lf 118211661586583) (lf 7969624018563054534664) (lf 118211661586583) (lf 118211661586583)) (lf 139104664576213)) (node (node (lf 11476787339) (lf 112163273048140) (lf 11476787339) (lf 11476787339)) (node (lf 2056383) (lf 8855355999663247949896) (lf 2056383) (lf 2056383)) (node (lf 6376054863) (lf 96766955749396) (lf 6376054863) (lf 6376054863)) (lf 1121531563521933528)) (node (node (lf 1810581) (lf 7379508371979579588652) (lf 1810581) (lf 1810581)) (node (lf 8486466154191170060422) (lf 1144052852273938528) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 118760544075846) (lf 15638257863) (lf 15638257863)) (lf 3375425)) (node (node (lf 1400875) (lf 1116988373153202222) (lf 1400875) (lf 1400875)) (node (lf 61028197523471) (lf 1130500274633703462) (lf 61028197523471) (lf 61028197523471)) (lf 9298240007368016167084) (lf 3506557))) (node (node (node (lf 7158066364012550996100) (lf 1135007172595253302) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7852171301) (lf 9150548930943806783542) (lf 7852171301) (lf 7852171301)) (node (lf 8120901719) (lf 129751499767816) (lf 8120901719) (lf 8120901719)) (lf 9150688575524852891828)) (node (node (lf 11745222791) (lf 138546787237955) (lf 11745222791) (lf 11745222791)) (node (lf 16980091053) (lf 954875277631717452) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 127553416003606) (lf 1892581) (lf 1892581)) (lf 139104664527037)) (node (node (lf 1400995) (lf 9150485875051465343020) (lf 1400995) (lf 1400995)) (node (lf 57730333745221) (lf 1130537656016338952) (lf 57730333745221) (lf 57730333745221)) (lf 132506789404873) (lf 3375445)) (node (node (lf 97318390292621) (lf 9150404814656219037748) (lf 97318390292621) (lf 97318390292621)) (node (lf 925793) (lf 1130533260654116912) (lf 925793) (lf 925793)) (lf 132507192058031) (lf 963864884029186092))) (node (node (node (lf 11074183301) (lf 116553870237760) (lf 11074183301) (lf 11074183301)) (node (lf 7986405415) (lf 109957605818432) (lf 7986405415) (lf 7986405415)) (node (lf 761939) (lf 129751768203276) (lf 761939) (lf 761939)) (lf 140204444672231)) (node (node (lf 12013723795) (lf 1117010363385823299) (lf 12013723795) (lf 12013723795)) (node (lf 565315) (lf 963886874261880910) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 107763145932836) (lf 7315726437) (lf 7315726437)) (lf 1148555359906676926)) (node (node (lf 1368103) (lf 810743594733699118) (lf 1368103) (lf 1368103)) (node (lf 1044953874296258756) (lf 1130534357884059662) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1925227) (lf 3162467)) (node (node (lf 26941189316623) (lf 8855355988668131672116) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762089264516544363790356) (lf 13153894427) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7584210993) (lf 1080959579020197934))) (node (node (node (lf 11208302727) (lf 109956397858883) (lf 11208302727) (lf 11208302727)) (node (lf 991287) (lf 139646433083456) (lf 991287) (lf 991287)) (node (lf 1810525) (lf 7969786151448175050766) (lf 1810525) (lf 1810525)) (lf 9372058511608756486326)) (node (node (lf 14429642899) (lf 1144046255204073539) (lf 14429642899) (lf 14429642899)) (node (lf 8412670172896167502018) (lf 1144046255204073550) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 107763280150566) (lf 16443547845) (lf 16443547845)) (lf 3309861)) (node (node (lf 8486322024707295297670) (lf 95662746632238) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551661581) (lf 16845537300) (lf 59928551661581) (lf 59928551661581)) (lf 132507057873101) (lf 3277173)) (node (node (lf 131403384971431) (lf 9298239976024551850036) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002017000365523092) (lf 14496235547) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443662547) (lf 98961281540148)))) (node (node (node (node (lf 1204357) (lf 918834390481076278) (lf 1204357) (lf 1204357)) (node (lf 16174686383) (lf 9150503894947532996662) (lf 16174686383) (lf 16174686383)) (node (lf 8191327264458147414166) (lf 6124994647185017716744) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139104933028053)) (node (node (lf 1155085) (lf 116553870327875) (lf 1155085) (lf 1155085)) (node (lf 1126004373065187498) (lf 1144024264971239496) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1827031) (lf 127553281785876) (lf 1827031) (lf 1827031)) (lf 1024123)) (node (node (lf 1237135) (lf 9297969755648862617644) (lf 1237135) (lf 1237135)) (node (lf 48933166964805) (lf 1130484879457419272) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 127557845188696) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 15772000427) (lf 963865984212058158) (lf 15772000427) (lf 15772000427)) (node (lf 6510207049) (lf 1130531060959739942) (lf 6510207049) (lf 6510207049)) (lf 9298240007367613317292) (lf 3441023))) (node (node (node (lf 4630585349) (lf 1144014369366499382) (lf 4630585349) (lf 4630585349)) (node (lf 134702322573461) (lf 1116992771199860790) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901717) (lf 7969633027961332547596) (lf 8120901717) (lf 8120901717)) (lf 69827109511271)) (node (node (lf 122893) (lf 139651063988302) (lf 122893) (lf 122893)) (node (lf 4362592303) (lf 9371900864724097204300) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 7969741127546529169444) (lf 1876131) (lf 1876131)) (lf 1139548160517701820)) (node (node (lf 10773348923200854310916) (lf 954857684640317484) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973286921) (lf 1130512367516958732) (lf 5973286921) (lf 5973286921)) (lf 15638257865) (lf 3424599)) (node (node (lf 130304007577765) (lf 954862082686713908) (lf 130304007577765) (lf 130304007577765)) (node (lf 16309199059) (lf 11811553307) (lf 16309199059) (lf 16309199059)) (lf 1144046262788374758) (lf 1080971124496269356))) (node (node (node (lf 1006706695) (lf 6442999872) (lf 1006706695) (lf 1006706695)) (node (lf 135801968320663) (lf 954875276826345536) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 6051207674188580175886) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905775440055)) (node (node (lf 5704687637) (lf 131954482479200) (lf 5704687637) (lf 5704687637)) (node (lf 1614019) (lf 1144030862041055310) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 108862657576996) (lf 7852630117) (lf 7852630117)) (lf 3219847)) (node (node (lf 10847144907794593103878) (lf 9297969756748374245422) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044953874296258696) (lf 1130485979774369812) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 15906726059) (lf 3342691)) (node (node (lf 61027123585063) (lf 954862082686828596) (lf 61027123585063) (lf 61027123585063)) (node (lf 117112149942421) (lf 1130522267014070342) (lf 117112149942421) (lf 117112149942421)) (lf 7584161841) (lf 1135014320159031342))) (node (node (node (lf 13355835527) (lf 1080973874818842696) (lf 13355835527) (lf 13355835527)) (node (lf 991297) (lf 1144030862041055296) (lf 991297) (lf 991297)) (node (lf 6241820749) (lf 107761669537806) (lf 6241820749) (lf 6241820749)) (lf 8121147509)) (node (node (lf 118209782145159) (lf 1144050653250650179) (lf 118209782145159) (lf 118209782145159)) (node (lf 1630279) (lf 9150548947436481200212) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 130853024677926) (lf 1892455) (lf 1892455)) (lf 3260711)) (node (node (lf 11879637129) (lf 1135002771931004974) (lf 11879637129) (lf 11879637129)) (node (lf 130306960629957) (lf 1130511268676403222) (lf 130306960629957) (lf 130306960629957)) (lf 130307900154029) (lf 3228023)) (node (node (lf 8781505959783715651750) (lf 100060793143350) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 1130538761970434152) (lf 48934106488855) (lf 48934106488855)) (lf 9224480056519836713138) (lf 98966986031156)))) (node (node (node (node (lf 1204359) (lf 963877534855512118) (lf 1204359) (lf 1204359)) (node (lf 12282405043) (lf 1080963973643878454) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 7305658325498614562824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905641074869)) (node (node (lf 11610988677) (lf 13087014990) (lf 11610988677) (lf 11610988677)) (node (lf 8389140541) (lf 9150666034429723279432) (lf 8389140541) (lf 8389140541)) (node (lf 942181) (lf 7305649325995941199894) (lf 942181) (lf 942181)) (lf 2056435)) (node (node (lf 1826959) (lf 819749696624312364) (lf 1826959) (lf 1826959)) (node (lf 7047028807) (lf 1130511267736879112) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266164902) (lf 135254426697816) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260741)) (node (node (lf 1417261) (lf 1144009971320225838) (lf 1417261) (lf 1417261)) (node (lf 925775) (lf 1130538757541249062) (lf 925775) (lf 925775)) (lf 62129856700463) (lf 783720904101576748))) (node (node (node (lf 4630683653) (lf 112155286831139) (lf 4630683653) (lf 4630683653)) (node (lf 846776247694688404) (lf 9298239977124063477814) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 136903762043093) (lf 90169349013516) (lf 136903762043093) (lf 136903762043093)) (lf 69826975260759)) (node (node (lf 3288440841) (lf 1080980471888609364) (lf 3288440841) (lf 3288440841)) (node (lf 8523341871) (lf 1080976068271931468) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 7305703376888051138596) (lf 1892515) (lf 1892515)) (lf 14093884496544902529086)) (node (node (lf 15369347237) (lf 1116987273641574444) (lf 15369347237) (lf 15369347237)) (node (lf 128106595147973) (lf 1130484879860072462) (lf 128106595147973) (lf 128106595147973)) (lf 136904835899593) (lf 3440987)) (node (node (lf 130303739076749) (lf 7527172400960118521908) (lf 130303739076749) (lf 130303739076749)) (node (lf 8929188018558074372242) (lf 972885277557686299) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1144046262788341934) (lf 1144021519279570988))) (node (node (node (lf 1543626759) (lf 136350381572160) (lf 1543626759) (lf 1543626759)) (node (lf 1107986125593821334) (lf 1135019264605519936) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056413) (lf 7231862345302922264590) (lf 2056413) (lf 2056413)) (lf 140204310323415)) (node (node (lf 12147925125) (lf 138546787385411) (lf 12147925125) (lf 12147925125)) (node (lf 1613893) (lf 1135024762163740750) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 8781695104366632828964) (lf 6778560549) (lf 6778560549)) (lf 3514795)) (node (node (lf 15503581351) (lf 7822239238048180518958) (lf 15503581351) (lf 15503581351)) (node (lf 15772262603) (lf 1130511268542185492) (lf 15772262603) (lf 15772262603)) (lf 1941613) (lf 3178861)) (node (node (lf 91277957943850287122137102) (lf 1116991671688085556) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119311307415701) (lf 1130537660177088582) (lf 119311307415701) (lf 119311307415701)) (lf 132507124990184) (lf 878301994975412276))) (node (node (node (lf 7305658333200028598407) (lf 1144024264971190339) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 516123) (lf 136347495694400) (lf 516123) (lf 516123)) (node (lf 16980353237) (lf 129751902421006) (lf 16980353237) (lf 16980353237)) (lf 8121032793)) (node (node (lf 188425) (lf 1144052856904466556) (lf 188425) (lf 188425)) (node (lf 98531217821735768159698950) (lf 9372062998708729348180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 118759067680816) (lf 7047274535) (lf 7047274535)) (lf 3391789)) (node (node (lf 15637815461) (lf 918829986730311726) (lf 15637815461) (lf 15637815461)) (node (lf 990904631520952460) (lf 1130533258909286422) (lf 990904631520952460) (lf 990904631520952460)) (lf 139104396091597) (lf 3449251)) (node (node (lf 8781505959233624260750) (lf 1135007169977516086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103366625961301253300994070) (lf 16846258284) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 68727597867093) (lf 1116991674574110772)))) (node (node (node (node (lf 1335435) (lf 1080971125167358006) (lf 1335435) (lf 1335435)) (node (lf 16308953267) (lf 954863183003811894) (lf 16308953267) (lf 16308953267)) (node (lf 66526963769431) (lf 107761266884616) (lf 66526963769431) (lf 66526963769431)) (lf 134705544077493)) (node (node (lf 1171471) (lf 136350381572174) (lf 1171471) (lf 1171471)) (node (lf 12685058221) (lf 1080976068271784012) (lf 12685058221) (lf 12685058221)) (node (lf 843843) (lf 91269531746326) (lf 843843) (lf 843843)) (lf 14020088513050675347516)) (node (node (lf 319523) (lf 94563235004460) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 1130522262853320712) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757368004680) (lf 135255903092846) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3211591)) (node (node (lf 59926403915789) (lf 819754093462863924) (lf 59926403915789) (lf 59926403915789)) (node (lf 794701) (lf 972874282441244699) (lf 794701) (lf 794701)) (lf 110620845065368920025317422) (lf 94568939257900))) (node (node (node (lf 11074084997) (lf 5235015715) (lf 11074084997) (lf 11074084997)) (node (lf 9002857884217955877012) (lf 9372080996614564446262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136354006221012) (lf 7969876222341210996748) (lf 136354006221012) (lf 136354006221012)) (lf 113038991888536552793096246)) (node (node (lf 1225005487863463944) (lf 1144030862041055299) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1564847) (lf 9298239989218691383372) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 96768029491236) (lf 1990851) (lf 1990851)) (lf 140204310388959)) (node (node (lf 99517413499013) (lf 1080958476085887020) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147913) (lf 1130511268139532302) (lf 128106595147913) (lf 128106595147913)) (lf 16712081641) (lf 3440993)) (node (node (lf 8707709976289488486540) (lf 9150485879449511854132) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972254741) (lf 1130533261996294212) (lf 48933972254741) (lf 48933972254741)) (lf 7584211053) (lf 900827139535339566))) (node (node (node (lf 4764917767) (lf 138551552344128) (lf 4764917767) (lf 4764917767)) (node (lf 450613) (lf 6443089984) (lf 450613) (lf 450613)) (node (lf 1728715) (lf 8781388847497343172622) (lf 1728715) (lf 1728715)) (lf 9372063017957968363702)) (node (node (lf 954862087049461892) (lf 139651063988320) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 97926681115941660810297348) (lf 138546787385422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 129753378816036) (lf 15638241445) (lf 15638241445)) (lf 3424537)) (node (node (lf 100617059360903) (lf 9150404811357684154414) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679437) (lf 1130533258775068692) (lf 1679437) (lf 1679437)) (lf 68726792233005) (lf 3285391)) (node (node (lf 105015240155303) (lf 1080962874132398132) (lf 105015240155303) (lf 105015240155303)) (node (lf 9003002018649834406084) (lf 1130533263338471512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507124957360) (lf 900818886352986164))) (node (node (node (lf 109960357789828) (lf 954875276826345539) (lf 109960357789828) (lf 109960357789828)) (node (lf 1548459) (lf 1135043453861691456) (lf 1548459) (lf 1548459)) (node (lf 2072797) (lf 7305649324896429572116) (lf 2072797) (lf 2072797)) (lf 136905641238745)) (node (node (lf 729109) (lf 783720899605282860) (lf 729109) (lf 729109)) (node (lf 127008023044231) (lf 1117024657037197408) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798631) (lf 8707836088069808390212) (lf 7986798631) (lf 7986798631)) (lf 3457327)) (node (node (lf 127555161342116) (lf 9298077843139431333934) (lf 127555161342116) (lf 127555161342116)) (node (lf 1062970472097415308) (lf 16845553686) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 139104127590573) (lf 3391869)) (node (node (lf 4362477615) (lf 900819987475267638) (lf 4362477615) (lf 4362477615)) (node (lf 122610110881991) (lf 1130538762775740532) (lf 122610110881991) (lf 122610110881991)) (lf 112434528969722038816768052) (lf 1144013269854871604))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 900819991971561526) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7583834161) (lf 918834384776822838) (lf 7583834161) (lf 7583834161)) (node (lf 135804116164759) (lf 76974940848136) (lf 135804116164759) (lf 135804116164759)) (lf 139104664576181)) (node (node (lf 13624270987) (lf 1080976073842098252) (lf 13624270987) (lf 13624270987)) (node (lf 1466539) (lf 963880277192065096) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 107762072190996) (lf 8523604055) (lf 8523604055)) (lf 136905708339416)) (node (node (lf 1548429) (lf 7527082324569524437036) (lf 1548429) (lf 1548429)) (node (lf 1035945575395639430) (lf 137998641618964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 129755660517446) (lf 15638257831) (lf 15638257831)) (lf 3408193)) (node (node (lf 3154485291) (lf 1135002771931119662) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644899552838074382) (lf 1130511269750145062) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8855504637150434525356) (lf 3539325))) (node (node (node (lf 1089541) (lf 1135007169977540662) (lf 1089541) (lf 1089541)) (node (lf 7852171285) (lf 9298122883533751631926) (lf 7852171285) (lf 7852171285)) (node (lf 66526963769429) (lf 130851011411976) (lf 66526963769429) (lf 66526963769429)) (lf 9298262528114529304756)) (node (node (lf 95667109314694) (lf 138551552344142) (lf 95667109314694) (lf 95667109314694)) (node (lf 2072765) (lf 8855392030659290234956) (lf 2072765) (lf 2072765)) (node (lf 1925349) (lf 130851950936086) (lf 1925349) (lf 1925349)) (lf 1139548161054703836)) (node (node (lf 1466531) (lf 9150503889449974857772) (lf 1466531) (lf 1466531)) (node (lf 48933166948361) (lf 1130538755527983112) (lf 48933166948361) (lf 48933166948361)) (lf 16175145191) (lf 3391829)) (node (node (lf 130304007577771) (lf 900818886352961588) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728595) (lf 1130534360165761072) (lf 1728595) (lf 1728595)) (lf 140203907735727) (lf 94568939520044))) (node (node (node (lf 13221666949) (lf 117653516083264) (lf 13221666949) (lf 13221666949)) (node (lf 7986405399) (lf 1117002666804314176) (lf 7986405399) (lf 7986405399)) (node (lf 761883) (lf 130851279847436) (lf 761883) (lf 761883)) (lf 140204444672215)) (node (node (lf 14161207443) (lf 1135024762163740739) (lf 14161207443) (lf 14161207443)) (node (lf 581699) (lf 116554675683406) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 7969885242734605287460) (lf 7852597349) (lf 7852597349)) (lf 9408965512754617893054)) (node (node (lf 56628540203047) (lf 7527082325669036064814) (lf 56628540203047) (lf 56628540203047)) (node (lf 972888033719779464) (lf 1130537656418992142) (lf 972888033719779464) (lf 972888033719779464)) (lf 7449976939) (lf 3195235)) (node (node (lf 61026184060967) (lf 9150503893848021368884) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762974726248130400632852) (lf 13154345028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7584194665) (lf 1080971124630487086))) (node (node (node (lf 13355786375) (lf 954873085252239432) (lf 13355786375) (lf 13355786375)) (node (lf 532533) (lf 116554675683392) (lf 532533) (lf 532533)) (node (lf 6510321749) (lf 8707655914397899292686) (lf 6510321749) (lf 6510321749)) (lf 2039929)) (node (node (lf 12282159239) (lf 1144046259834699888) (lf 12282159239) (lf 12282159239)) (node (lf 8412634141899923931268) (lf 1135043453861691470) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 108862791794726) (lf 16443547813) (lf 16443547813)) (lf 3326245)) (node (node (lf 11879637157) (lf 95663954591790) (lf 11879637157) (lf 11879637157)) (node (lf 130305886871749) (lf 1130494776001740822) (lf 130305886871749) (lf 130305886871749)) (lf 132507057873069) (lf 3342709)) (node (node (lf 131403384971407) (lf 9298276004821570879540) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002018649834291348) (lf 16846094424) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16443662515) (lf 107214463942708)))) (node (node (node (node (lf 1335429) (lf 918834384642531382) (lf 1335429) (lf 1335429)) (node (lf 16174686381) (lf 9298077847537477845046) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571222) (lf 7305586267904576503816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139104933028021)) (node (node (lf 5167751181) (lf 116561319460942) (lf 5167751181) (lf 5167751181)) (node (lf 1548349) (lf 9150548940839411433544) (lf 1548349) (lf 1548349)) (node (lf 2089183) (lf 135249863294996) (lf 2089183) (lf 2089183)) (lf 1040507)) (node (node (lf 1564823) (lf 819749694476828716) (lf 1564823) (lf 1564823)) (node (lf 57729259987013) (lf 1130485978969063432) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 129756868477016) (lf 16577781959) (lf 16577781959)) (lf 3178821)) (node (node (lf 11745452171) (lf 1080959575597514798) (lf 11745452171) (lf 11745452171)) (node (lf 647241) (lf 1130533259983028262) (lf 647241) (lf 647241)) (lf 1957999) (lf 3473791))) (node (node (node (lf 2483134469) (lf 1144021519950659638) (lf 2483134469) (lf 2483134469)) (node (lf 103915996881045) (lf 1135007169977778230) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288969) (lf 6125057699778824273932) (lf 6510288969) (lf 6510288969)) (lf 69827109511255)) (node (node (lf 3288457225) (lf 963886874261880899) (lf 3288457225) (lf 3288457225)) (node (lf 8523358271) (lf 9150548943038434689100) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 8560036937906308562980) (lf 1925351) (lf 1925351)) (lf 9335178535360133824700)) (node (node (lf 10773348927598900822020) (lf 963864884029276204) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047028745) (lf 1130522263121756172) (lf 7047028745) (lf 7047028745)) (lf 136905372803301) (lf 3490135)) (node (node (lf 103915728511117) (lf 98962489475124) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 16845766704) (lf 14295916691) (lf 14295916691)) (lf 9372026984762366017710) (lf 1116999921515298860))) (node (node (node (lf 1543577607) (lf 13087014976) (lf 1543577607) (lf 1543577607)) (node (lf 855784546461073558) (lf 112156629106752) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827037) (lf 7305586271203111387150) (lf 1827037) (lf 1827037)) (lf 136905775308983)) (node (node (lf 12147925139) (lf 136347495694403) (lf 12147925139) (lf 12147925139)) (node (lf 1630403) (lf 117654187327566) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 8560262117887677497380) (lf 7315693637) (lf 7315693637)) (lf 3350935)) (node (node (lf 10847144912192639614982) (lf 819750793988456494) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1044953874296242312) (lf 1130494775867523092) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16040943819) (lf 3178857)) (node (node (lf 61026049777679) (lf 963869282075787316) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007239381) (lf 1130531063107223622) (lf 134705007239381) (lf 134705007239381)) (lf 132507192107241) (lf 1144009973803499566))) (node (node (node (lf 11208417415) (lf 1117002669690388552) (lf 11208417415) (lf 11208417415)) (node (lf 516157) (lf 117654187327552) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 108861181181966) (lf 8389369941) (lf 8389369941)) (lf 8121147497)) (node (node (lf 963870385950048390) (lf 1144050657881211000) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 47834058006599) (lf 1080980466318442580) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449944167) (lf 107763951239216) (lf 7449944167) (lf 7449944167)) (lf 3309863)) (node (node (lf 15637815463) (lf 1144009971319963694) (lf 15637815463) (lf 15637815463)) (node (lf 121509793800333) (lf 1130512368188047382) (lf 121509793800333) (lf 121509793800333)) (lf 139104396091621) (lf 3252619)) (node (node (lf 8781442908838841073806) (lf 100062001102902) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426915254295) (lf 16846225512) (lf 65426915254295) (lf 65426915254295)) (lf 2007157) (lf 98962489499700)))) (node (node (node (node (lf 1335431) (lf 100066497658934) (lf 1335431) (lf 1335431)) (node (lf 12148170899) (lf 1116992771199713334) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 91268592222216) (lf 1777753) (lf 1777753)) (lf 139104664461525)) (node (node (lf 13758472325) (lf 131952334995534) (lf 13758472325) (lf 13758472325)) (node (lf 4094074925) (lf 954875276826361932) (lf 4094074925) (lf 4094074925)) (node (lf 827459) (lf 8560027923010472411158) (lf 827459) (lf 827459)) (lf 2056427)) (node (node (lf 14966513807) (lf 9297978762848117375020) (lf 14966513807) (lf 14966513807)) (node (lf 4899528713) (lf 891787497707888648) (lf 4899528713) (lf 4899528713)) (node (lf 1908841) (lf 129757942218856) (lf 1908841) (lf 1908841)) (lf 3293509)) (node (node (lf 59926403964941) (lf 819754092523339828) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510190665) (lf 16845684774) (lf 6510190665) (lf 6510190665)) (lf 69826438324271) (lf 878297596391964716))) (node (node (node (lf 4630814725) (lf 112161125400640) (lf 4630814725) (lf 4630814725)) (node (lf 1098981675319574692) (lf 9372026953419035902006) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 136903762043081) (lf 7969786150348663422988) (lf 136903762043081) (lf 136903762043081)) (lf 69826975260727)) (node (node (lf 106505) (lf 1117009268907638868) (lf 106505) (lf 106505)) (node (lf 12819292335) (lf 1117004865827766348) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 7969786163542802956324) (lf 1990891) (lf 1990891)) (lf 14093884496544902398014)) (node (node (lf 12148056197) (lf 1135001672419491884) (lf 12148056197) (lf 12148056197)) (node (lf 110514274869385) (lf 1130485979371716622) (lf 110514274869385) (lf 110514274869385)) (lf 16712016101) (lf 3318163)) (node (node (lf 6936768500368374268044) (lf 900818886755680308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1744981) (lf 972885279906660420) (lf 1744981) (lf 1744981)) (lf 1144045712696983726) (lf 878300895061114926))) (node (node (node (lf 2617368583) (lf 136347495456832) (lf 2617368583) (lf 2617368583)) (node (lf 1107989974220062870) (lf 1144026463994478656) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827027) (lf 7305649321597894688782) (lf 1827027) (lf 1827027)) (lf 140204310323383)) (node (node (lf 14295408773) (lf 138551552344160) (lf 14295408773) (lf 14295408773)) (node (lf 97926681115943860034904130) (lf 1144031961552699470) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906709733) (lf 9076843009546522525732) (lf 15906709733) (lf 15906709733)) (lf 3547567)) (node (node (lf 12282290311) (lf 7896026214343152943150) (lf 12282290311) (lf 12282290311)) (node (lf 13758980235) (lf 1130512368053829652) (lf 13758980235) (lf 13758980235)) (lf 68726792478765) (lf 3195245)) (node (node (lf 97318524510375) (lf 1135006070466002996) (lf 97318524510375) (lf 97318524510375)) (node (lf 134704738771093) (lf 1130538759688732742) (lf 134704738771093) (lf 134704738771093)) (lf 1085498367919587504) (lf 98960543318068))) (node (node (node (lf 598025) (lf 1144024269602144328) (lf 598025) (lf 598025)) (node (lf 94905178124558540946620442) (lf 138546787385408) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810645) (lf 130851414065166) (lf 1810645) (lf 1810645)) (lf 136905775554793)) (node (node (lf 5972877321) (lf 6715398563727063498796) (lf 5972877321) (lf 5972877321)) (node (lf 127008023060679) (lf 1080981565830070358) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 129754184122416) (lf 7449927751) (lf 7449927751)) (lf 3457325)) (node (node (lf 15637717129) (lf 7822338317239982850094) (lf 15637717129) (lf 15637717129)) (node (lf 1062962225558880396) (lf 1130534358420930582) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 139104396091565) (lf 3187075)) (node (node (lf 1450033) (lf 1144014369366474806) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 1130537662861443182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68727597867061) (lf 1116991671687995444)))) (node (node (node (node (lf 1597579) (lf 1116992774085738550) (lf 1597579) (lf 1597579)) (node (lf 8929043885775664726162) (lf 9298113876334496874550) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288983) (lf 108860778528776) (lf 6510288983) (lf 6510288983)) (lf 9298276040563618513108)) (node (node (lf 3154239499) (lf 136347495546947) (lf 3154239499) (lf 3154239499)) (node (lf 1548469) (lf 1117004865827618892) (lf 1548469) (lf 1548469)) (node (lf 876611) (lf 107762206408726) (lf 876611) (lf 876611)) (lf 14020088513050675216444)) (node (node (lf 352291) (lf 94564442964012) (lf 352291) (lf 352291)) (node (lf 5973286981) (lf 1130531058946473992) (lf 5973286981) (lf 5973286981)) (lf 13282196226605860044872) (lf 3293511)) (node (node (lf 90671650296583557193433100) (lf 7896026217641687826484) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 925773) (lf 972874284790382640) (lf 925773) (lf 925773)) (lf 140203907735787) (lf 107213926957100))) (node (node (node (lf 13221568645) (lf 10939383872) (lf 13221568645) (lf 13221568645)) (node (lf 1098981675319459988) (lf 918844280247222336) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 136354006221000) (lf 108861046964236) (lf 136354006221000) (lf 136354006221000)) (lf 140204444672243)) (node (node (lf 1204243) (lf 1144030866671910996) (lf 1204243) (lf 1204243)) (node (lf 17114325167) (lf 9298276018015710412876) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 7305793448880598712356) (lf 1990819) (lf 1990819)) (lf 140204310388927)) (node (node (lf 125906229502117) (lf 1116987273641721900) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906181) (lf 1130512367651176462) (lf 128107668906181) (lf 128107668906181)) (lf 16175145161) (lf 3490145)) (node (node (lf 8707709974640019669132) (lf 918833285265195060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132995510293) (lf 1130534361507938372) (lf 51132995510293) (lf 51132995510293)) (lf 62129856946225) (lf 95668451000366))) (node (node (node (lf 4765048839) (lf 139646432993344) (lf 4765048839) (lf 4765048839)) (node (lf 8120623157) (lf 131948912164928) (lf 8120623157) (lf 8120623157)) (node (lf 2056403) (lf 9002749776382260445198) (lf 2056403) (lf 2056403)) (lf 9372063017957968232630)) (node (node (lf 1237015) (lf 1117024659922944112) (lf 1237015) (lf 1237015)) (node (lf 117111747322053) (lf 139646433230926) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 130852890460196) (lf 16443613413) (lf 16443613413)) (lf 3178789)) (node (node (lf 127005875364007) (lf 9297978763947629002798) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315497029) (lf 1130534358286712852) (lf 7315497029) (lf 7315497029)) (lf 110016824881924623630630988) (lf 3482023)) (node (node (lf 131403519221927) (lf 1116991671688233012) (lf 131403519221927) (lf 131403519221927)) (node (lf 8117540287063797563540) (lf 1130534362850115672) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 132506990739632) (lf 918833285130780707))) (node (node (node (lf 9597722763) (lf 954875284275494988) (lf 9597722763) (lf 9597722763)) (node (lf 2056381) (lf 1144050653250650176) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 8560027921910960783380) (lf 6510338135) (lf 6510338135)) (lf 1121531563521933528)) (node (node (lf 729097) (lf 8855220876281263800364) (lf 729097) (lf 729097)) (node (lf 1035945575462789314) (lf 1144046255204073568) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6912794663) (lf 118760409858116) (lf 6912794663) (lf 6912794663)) (lf 3506479)) (node (node (lf 127554490237064) (lf 9371864819434403758126) (lf 127554490237064) (lf 127554490237064)) (node (lf 7449731143) (lf 1130512369127571492) (lf 7449731143) (lf 7449731143)) (lf 130307497500845) (lf 3416479)) (node (node (lf 7583703087) (lf 8855337975369133785142) (lf 7583703087) (lf 7583703087)) (node (lf 135804250415303) (lf 16846323828) (lf 135804250415303) (lf 135804250415303)) (lf 139104933028083) (lf 1144021519816441908))))) (node (node (node (node (node (lf 1106053) (lf 900819985864613942) (lf 1106053) (lf 1106053)) (node (lf 11879702701) (lf 918834385984782390) (lf 11879702701) (lf 11879702701)) (node (lf 135804116066455) (lf 7969633025762309292040) (lf 135804116066455) (lf 135804116066455)) (lf 134706483601589)) (node (node (lf 13624500363) (lf 1135019269370642508) (lf 13624500363) (lf 13624500363)) (node (lf 2056371) (lf 1080973869248528456) (lf 2056371) (lf 2056371)) (node (lf 8523604047) (lf 108861583835156) (lf 8523604047) (lf 8523604047)) (lf 136905574121688)) (node (node (lf 1810573) (lf 810742497369554988) (lf 1810573) (lf 1810573)) (node (lf 1646665) (lf 138005084799003) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 130855172161606) (lf 16577847527) (lf 16577847527)) (lf 3473729)) (node (node (lf 11745468587) (lf 954858784957300782) (lf 11745468587) (lf 11745468587)) (node (lf 6510207053) (lf 1130512369261789222) (lf 6510207053) (lf 6510207053)) (lf 9298240007368015970476) (lf 3359103))) (node (node (node (lf 872488965) (lf 1135014320695902262) (lf 872488965) (lf 872488965)) (node (lf 99517816152213) (lf 9371909859828724056118) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288981) (lf 135249057988616) (lf 6510288981) (lf 6510288981)) (lf 9298276040562678857908)) (node (node (lf 1006739465) (lf 139648916504654) (lf 1006739465) (lf 1006739465)) (node (lf 1564735) (lf 9150539935839179931724) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 135249997512726) (lf 1990885) (lf 1990885)) (lf 1139548161054703804)) (node (node (lf 1351717) (lf 9298077842039919706156) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 16845438984) (lf 57729259970569) (lf 57729259970569)) (lf 136904835915977) (lf 3424597)) (node (node (lf 130303739125925) (lf 918833285130879028) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 1130537658700693552) (lf 5839167571) (lf 5839167571)) (lf 140203773485231) (lf 107213927219244))) (node (node (node (lf 13221798021) (lf 6442975267) (lf 13221798021) (lf 13221798021)) (node (lf 65424633159703) (lf 1135017065582231616) (lf 65424633159703) (lf 65424633159703)) (node (lf 778323) (lf 6051198666989325418510) (lf 778323) (lf 778323)) (lf 140204444672183)) (node (node (lf 945853788350218387) (lf 1144031966183538774) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 614467) (lf 1117009263874179150) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 8560181053094384680996) (lf 7047258181) (lf 7047258181)) (lf 3187075)) (node (node (lf 10846928735012479320070) (lf 810743595673223214) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1044945627757707400) (lf 1130538755930636302) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040960235) (lf 3228003)) (node (node (lf 61026184060943) (lf 9298077846437966217268) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704738771155) (lf 16845930564) (lf 134704738771155) (lf 134704738771155)) (lf 62129722695729) (lf 1116988376039227438))) (node (node (node (lf 10134610055) (lf 963880277192015939) (lf 10134610055) (lf 10134610055)) (node (lf 8120705077) (lf 1117009263874179136) (lf 8120705077) (lf 8120705077)) (node (lf 6510321741) (lf 8781442890692871716878) (lf 6510321741) (lf 6510321741)) (lf 66528440393833)) (node (node (lf 14429642887) (lf 1135043453861691459) (lf 14429642887) (lf 14429642887)) (node (lf 8412670170696942895236) (lf 1144050653250650190) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 118758396592166) (lf 15369543845) (lf 15369543845)) (lf 3162407)) (node (node (lf 11208532105) (lf 1080959575597252654) (lf 11208532105) (lf 11208532105)) (node (lf 112713566560397) (lf 1130500273559961622) (lf 112713566560397) (lf 112713566560397)) (lf 139104127639757) (lf 3162487)) (node (node (lf 131403384938639) (lf 900819985864589366) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1130533264412213352) (lf 1761367) (lf 1761367)) (lf 16577880275) (lf 954862082686738484)))) (node (node (node (node (lf 1597573) (lf 954863182198366262) (lf 1597573) (lf 1597573)) (node (lf 131953275027628) (lf 9371864823832450269238) (lf 131953275027628) (lf 131953275027628)) (node (lf 9076770979996205891734) (lf 82472499068936) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905641205973)) (node (node (lf 11610988683) (lf 117653516173379) (lf 11610988683) (lf 11610988683)) (node (lf 4362575925) (lf 1080973869248675912) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348696) (lf 6125057705276382412822) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2072827)) (node (node (lf 1826967) (lf 7379517379178834346028) (lf 1826967) (lf 1826967)) (node (lf 40136939708425) (lf 1130494775062216712) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 130856380121176) (lf 16577781927) (lf 16577781927)) (lf 3195205)) (node (node (lf 15772016811) (lf 1116988373153349678) (lf 15772016811) (lf 15772016811)) (node (lf 7584096335) (lf 1130534359494672422) (lf 7584096335) (lf 7584096335)) (lf 69826572574799) (lf 3506559))) (node (node (node (lf 4630618117) (lf 109962102112320) (lf 4630618117) (lf 4630618117)) (node (lf 134702859460773) (lf 1144014369366736950) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967257) (lf 6493992581253686394892) (lf 8120967257) (lf 8120967257)) (lf 69827109511223)) (node (node (lf 122889) (lf 116554675683395) (lf 122889) (lf 122889)) (node (lf 4228309039) (lf 9298122895628379537484) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 91270471270436) (lf 1990887) (lf 1990887)) (lf 2089087)) (node (node (lf 12148121765) (lf 94564443078700) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745161) (lf 1130537656284774412) (lf 57730333745161) (lf 57730333745161)) (lf 132506789388489) (lf 3359067)) (node (node (lf 130304007577741) (lf 1116991671687970868) (lf 130304007577741) (lf 130304007577741)) (node (lf 16309215443) (lf 891820483057057819) (lf 16309215443) (lf 16309215443)) (lf 1080995317913796782) (lf 1135001675037114412))) (node (node (node (lf 2617319431) (lf 131952334995520) (lf 2617319431) (lf 2617319431)) (node (lf 1107989974220161190) (lf 1080976068271767616) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810643) (lf 6125057700878335901710) (lf 1810643) (lf 1810643)) (lf 140204310421719)) (node (node (lf 14295408787) (lf 136352529055840) (lf 14295408787) (lf 14295408787)) (node (lf 1663171) (lf 1080981565829988430) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 8707836070477622345764) (lf 7852564549) (lf 7852564549)) (lf 3416479)) (node (node (lf 12282355879) (lf 7379517380278345973806) (lf 12282355879) (lf 12282355879)) (node (lf 1663051) (lf 1130500273425743892) (lf 1663051) (lf 1663051)) (lf 16040943787) (lf 3211625)) (node (node (lf 91276186993368266130636814) (lf 98962489589812) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121510599237781) (lf 1130533262130511942) (lf 121510599237781) (lf 121510599237781)) (lf 132507192107185) (lf 1144021519413788718))) (node (node (node (lf 13355901063) (lf 1117002671837872200) (lf 13355901063) (lf 13355901063)) (node (lf 499739) (lf 1117010363385823296) (lf 499739) (lf 499739)) (node (lf 8389369933) (lf 118756785979406) (lf 8389369933) (lf 8389369933)) (lf 8121147481)) (node (node (lf 1543675913) (lf 1144052854756982908) (lf 1543675913) (lf 1543675913)) (node (lf 98531217785703672605851654) (lf 1144030862041153620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986815079) (lf 7969885249331675054128) (lf 7986815079) (lf 7986815079)) (lf 3326247)) (node (node (lf 15637733513) (lf 900815589428756526) (lf 15637733513) (lf 15637733513)) (node (lf 130305886822541) (lf 1130522263792844822) (lf 130305886822541) (lf 130305886822541)) (lf 132507057823949) (lf 3277175)) (node (node (lf 8781505959783715651726) (lf 1080963973643763766) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 65426780905495) (lf 1130534364192292972) (lf 65426780905495) (lf 65426780905495)) (lf 68727329415253) (lf 107214464090164)))) (node (node (node (node (lf 1597575) (lf 107214598307894) (lf 1597575) (lf 1597575)) (node (lf 16308936883) (lf 1135007169977630774) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348821) (lf 7969786148149640167432) (lf 53332287348821) (lf 53332287348821)) (lf 139104664461493)) (node (node (lf 13758734477) (lf 131948912164931) (lf 13758734477) (lf 13758734477)) (node (lf 8389107765) (lf 963882476215320652) (lf 8389107765) (lf 8389107765)) (node (lf 876647) (lf 90170020102166) (lf 876647) (lf 876647)) (lf 2072701)) (node (node (lf 122058542596238) (lf 900814488306450476) (lf 122058542596238) (lf 122058542596238)) (node (lf 57730333745223) (lf 1130512367248523272) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196226605860044900) (lf 130857453863016) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3342661)) (node (node (lf 26941055082509) (lf 7379517383576880857140) (lf 26941055082509) (lf 26941055082509)) (node (lf 630857) (lf 1130511270421233712) (lf 630857) (lf 630857)) (lf 69826438291503) (lf 878300894926897196))) (node (node (node (lf 9463472261) (lf 112155286855744) (lf 9463472261) (lf 9463472261)) (node (lf 1098981675319574676) (lf 9298276005921082507318) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 136903762026697) (lf 8707655913298387664908) (lf 136903762026697) (lf 136903762026697)) (lf 69826975162455)) (node (node (lf 401421) (lf 1135023662652096579) (lf 401421) (lf 401421)) (node (lf 1564855) (lf 1144026463994642508) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 8560081973902582349860) (lf 1925315) (lf 1925315)) (lf 14093884496544365527102)) (node (node (lf 15369412773) (lf 954857685445673004) (lf 15369412773) (lf 15369412773)) (node (lf 128107668906183) (lf 1130494775464869902) (lf 128107668906183) (lf 128107668906183)) (lf 15638241481) (lf 3375457)) (node (node (lf 8707709976289488486564) (lf 900818887963639860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 46734814781461) (lf 1130522266879852612) (lf 46734814781461) (lf 46734814781461)) (lf 1974385) (lf 819750800632234030))) (node (node (node (lf 4764852231) (lf 136352529055808) (lf 4764852231) (lf 4764852231)) (node (lf 9076653868811560468630) (lf 116553870327872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 7969732108252646506510) (lf 1827019) (lf 1827019)) (lf 140204310192311)) (node (node (lf 14295670933) (lf 139648916504672) (lf 14295670933) (lf 14295670933)) (node (lf 97926090784102505085681668) (lf 131948912312398) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 127554355527716) (lf 16443580645) (lf 16443580645)) (lf 3457297)) (node (node (lf 15503646887) (lf 819750796135940142) (lf 15503646887) (lf 15503646887)) (node (lf 15772246155) (lf 1130522263658627092) (lf 15772246155) (lf 15772246155)) (lf 68727060930637) (lf 3244397)) (node (node (lf 97318524510351) (lf 1144013269854961716) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510330671253) (lf 16845946950) (lf 121510330671253) (lf 121510330671253)) (lf 1085498367919587504) (lf 107214463828020))) (node (node (node (lf 13490004103) (lf 112155421147203) (lf 13490004103) (lf 13490004103)) (node (lf 1564861) (lf 139646433230912) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 135249460641806) (lf 16980353229) (lf 16980353229)) (lf 136905775554777)) (node (node (lf 729111) (lf 783720897457799212) (lf 729111) (lf 729111)) (node (lf 118210990497927) (lf 1144031961552781398) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 130853695766576) (lf 7449927719) (lf 7449927719)) (lf 3359023)) (node (node (lf 15637815433) (lf 918829987938271278) (lf 15637815433) (lf 15637815433)) (node (lf 1062970472097464460) (lf 1130537656955863062) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 132507057627309) (lf 3219847)) (node (node (lf 35737416622125) (lf 900819986267308086) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311441748167) (lf 1130538762373087342) (lf 119311441748167) (lf 119311441748167)) (lf 68727329300565) (lf 1116999922052169780)))) (node (node (node (node (lf 1335443) (lf 1116992771199623222) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 9371900852629469298742) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 118756383326216) (lf 66526426882121) (lf 66526426882121)) (lf 9298276040563618513076)) (node (node (lf 5301985295) (lf 136352529055822) (lf 5301985295) (lf 5301985295)) (node (lf 16980091061) (lf 1135019264605536332) (lf 16980091061) (lf 16980091061)) (node (lf 942147) (lf 108861718052886) (lf 942147) (lf 942147)) (lf 14020088513050138345532)) (node (node (lf 1351843) (lf 1080958476085624876) (lf 1351843) (lf 1351843)) (node (lf 7047028805) (lf 1130533257969762312) (lf 7047028805) (lf 7047028805)) (lf 13282196226605860028488) (lf 3342663)) (node (node (lf 90673421238059478307651620) (lf 819754094670823476) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 794697) (lf 1130522265537675312) (lf 794697) (lf 794697)) (lf 132507192090799) (lf 94568939372588))) (node (node (node (lf 11074117765) (lf 5235040320) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 109956397858880) (lf 1499191) (lf 1499191)) (node (lf 136354006204616) (lf 8707836057283482812428) (lf 136354006204616) (lf 136354006204616)) (lf 136905775538391)) (node (node (lf 10134659219) (lf 117654187327555) (lf 10134659219) (lf 10134659219)) (node (lf 2089151) (lf 9372062994310682837068) (lf 2089151) (lf 2089151)) (node (lf 8929278100447367282850) (lf 7969876235535350530084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1148555360443678942)) (node (node (lf 125906229436549) (lf 1135001672419639340) (lf 125906229436549) (lf 125906229436549)) (node (lf 119310502109321) (lf 1130522263255973902) (lf 119310502109321) (lf 119310502109321)) (lf 16712016073) (lf 3514795)) (node (node (lf 8707709976289488437388) (lf 7822338320538517733428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 64327135043605) (lf 1130537660042870852) (lf 64327135043605) (lf 64327135043605)) (lf 7584211049) (lf 95668451147822))) (node (node (node (lf 9597689991) (lf 139651063988288) (lf 9597689991) (lf 9597689991)) (node (lf 532535) (lf 136347495546944) (lf 532535) (lf 532535)) (node (lf 2056395) (lf 9076536752677232869390) (lf 2056395) (lf 2056395)) (lf 9150697582724241866934)) (node (node (lf 5838921751) (lf 1135039060579942512) (lf 5838921751) (lf 5838921751)) (node (lf 125907840344261) (lf 1117024657037197390) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 8707655927592038826022) (lf 15906676933) (lf 15906676933)) (lf 3195173)) (node (node (lf 127005338427527) (lf 9371765740242601426990) (lf 127005338427527) (lf 127005338427527)) (node (lf 5167947789) (lf 1130537656821645332) (lf 5167947789) (lf 5167947789)) (lf 110016382146554406048989228) (lf 3178869)) (node (node (lf 131403519221903) (lf 1135006070466150452) (lf 131403519221903) (lf 131403519221903)) (node (lf 9003002018649834406036) (lf 1130537661385048152) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986913395) (lf 918833285130903604))) (node (node (node (lf 11476770955) (lf 963882476215304259) (lf 11476770955) (lf 11476770955)) (node (lf 1564851) (lf 1144052852273938496) (lf 1564851) (lf 1564851)) (node (lf 6510338127) (lf 9076536755975767752724) (lf 6510338127) (lf 6510338127)) (lf 136905708437736)) (node (node (lf 1261056275651919880) (lf 9371729710346070769708) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 963880284776317062) (lf 1135043453861691488) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927463) (lf 127556503011396) (lf 16040927463) (lf 16040927463)) (lf 3359035)) (node (node (lf 127555161342088) (lf 963865983540903982) (lf 127555161342088) (lf 127555161342088)) (node (lf 5302181903) (lf 1130531060825522212) (lf 5302181903) (lf 5302181903)) (lf 139104127393965) (lf 3441021)) (node (node (lf 4362477613) (lf 9150485880549023481910) (lf 4362477613) (lf 4362477613)) (node (lf 119311441649815) (lf 16846340214) (lf 119311441649815) (lf 119311441649815)) (lf 136905641320661) (lf 100066497396790))))))
set_option maxRecDepth 524288 in
private def p23238 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x137c7084701856a34d21ddc0bf07751bbe38086ee8dcf046c16286e70e32053470482f0877b0f9c07643bb849603b21dbc00901490bbe08d81c50b8236ea16dc0331b3e35441dd42d980660b1437486ef0eee1c04387871f05b20b6c17882ef077a0edc241835108961cac1fa4e438cda3724720cdb90a3538fe6f785189af319dc6bc49f9848a0fbc4fc4e3d869a0c0271dc7390e4b1df439243bb8586131c1dd43eb858a0faa6edc5e308c203141d943d787ae376a71cc2c305b538de08d814c9c33046c2798e189c6b0a7c1454dff83ba058a6f6c11b1c4a07346ff416380da0484125816287d70fac1784773823637b2395c72b0ee61cca719c06b1ac538c626384ed0b821462717c0711ac138b62e3851887930f242304771859a01bc20383028edb013c27d866b0ee11d563bb87548eb31db43ac4765860e01ea19ec4d906791bfe37785fb0e021d9219ec3d3067909d63c486ff04e938ae0ec828a9c530a741454e278bc21962712c4f50706370a711c4b50b5d38861208e008ee337242ef863b0ee21bba1f2c64d04a50f861f0844f07c9385e02e8e169c3f193420742e785960b9a70ec45b08ae102270dc03700f53866120814c9c230b2c0208e109c2f13e46fd8dc98236372270ac5450abd384e1628247121638046fdcdfb0e3938461b782e49b430704052463d8c7a12fa3bac05109f11dc638087708e8b1ddc3a284a08d4716042c286a31b411d9e31d875f0eea1d9a707c11b009e372627d8dc89c1b0b0c01582da9c17151c2d74e0987ce381e11f80ec867b0b2c19e4deb9bd61602702c18f0515380e0158db0867b011419e4e01823613f40a6433d867a0b9a6ffc71d1bf6052a27cc2c509f20fa417847518ea21bba0d6c007002e138c1e882e6834706b40d1828a9bfb355c38d4dfb8e6a1bb26fcc45706e137de0d7836f013137d6261851a9be7141c33184b50b6937c628d8dc31bdf36a43a64ded838a052a6f5c4b50c3936c616184cf07720b6a208c2cd066a36c2207c40f08aa10426b6c0711ad937a61d4840c9bcf178427184be87770eec16d4db389c60f446d9470b85961c2a6f2c24705f91d4638087510a2d242e27c83ef05e1095628680650605094e129827f04a900c608c803085fb046c17e46278236090c0a68db90a390bf62798059029908f616682fc81b304d406c8239847a09e411c462185260a3c148890a8b17189c25386208b0f162c25285869bc71a2c237808d1b2e156c0d08de18f021bd63ae86f49bbf13c428d4ddd89ce05026edc3cb08c137662f0861e9baf0ad41264dd5894612942d64a9987260e8c1ce8a989a5f07443468d2e9ba702fc06d466181ae08da32ec65d095e19826e8c12102c7143c0b14dcf814a062403e81bc9b9b196c32c824b08150eae1d585ea9b97048c0c480229b93090c0a64dc7802a12fa6e2c4fd1b870b141774dc1858a017417847638eb61d8a6dfc213051536f6090850b097d36ee28c814b1b7316cc3a64a8787222a1a6dbc3c11b6b1dfc393c7730e4d36ce165833f1b6300f41734daf897e1a4c2f384608ef7098c13589e68d9f1dec3678dad8e72123a6d5c2c305b136a63ba871882570464095469b8d161a6a6d3c06100f536960bd818102a201ea2f1c6930bc5368e16184c7063e0b626d0c1a50515178e2f184608063088426480310259367e26383230a35367630c86a89b37123415f86c29b2b36542474d9988e20b741b94d858d22122432b86c08c2b0aac6c246038c2a180c25f46b18d1a18b43584d978532156c34f4d9585821cf439f87088d971a3c239860b0d591aae23b86aa8d931a3c35486ab0bc2137425f4005800a1b2c3644d938a9a0d62182c06f06093646348863d0d8211542f54d8f8f0e1cda36dc7730db50c1616684070a1a0c126c6c5c109da14726bac3d50875000e00180011ae9362e23883769b13084c1274d87808a036a6c2c2930581360e3ba874c9b0302fc07646c58d221b126bfc3a908c10cce1998d769afb2d0c2304d7b8dbe1d3a38ac7350e291b7e3bb86de9af3178432f4d778a060c02372c0bf0d9b010c11880da83b71b3437241d583b607541454d75898e146c6a882da85ff0b3417f4301859a0c026b6c2cd1ad935ce11484e50bca18926b8c4e10b091a6634586989adf1a440b1850b0a1e1b126b6c511060135ae09081629ad3061c10381ee9acf035406780229acb11c41ee4d63859a0c126b0c2cd0a220c126afc1210a22058a390c7890e411d5e3b687569abb178430e4d5b853e356634786aa9aaf1ddc38747298f121ca2379c77d0de5355669387388e5b1cfc39646d18da21caa6a9c7150e6a1b8a6a8c70f0eee1d3a6a7c5f5052e1a726a6c5470b05352e0c381ea9a93128c32d4d47895e12d42d54d45894612942d54d438d1a121c2c786b09a83048c092828a9a471a342c78d229a7f0d5423046d98d1e0a8c2bf86ac8da71b4c36c4d3d825e0a6c0da4d3b859e0b442304d39874e0fd269bc559034134d61098d33830e0a6c1454d319a4e1c123a1c29b025e06f2385c4e305cd16ce3ba86e68b6316c425685b28dab1b5438546c78d8e1d0c2504d2f9a561ada696c1d11a571e3437dc75d0df51bde3c486f69a530ea41ef4d278efa1dea3c3c7890f0d349614d81b69a470ab424386b71a430b0468fc7870f121c0a68ec35306e1) (ReplayFast.packedGroup 6 0xdfc72e409d867203dc666405398c200140128caf00a60c1c70c86ed0e3a380407b8cd10672332a002cc61192e009403b8079060e147c3a88b7f0346331c6568cc1058a0dfc02b8e0102363154725871b0e3e08fc37780ed029602f405f8c7d0066027400241a3995e315402a81a301da08fc61841a380aa006406180bf185e38dc0a58dc9047e07040d781a31c0236a43a6851b098e330a0d1cb7d197a31ec26380330a361d3c0868d57034636ac1ad8098835f332c7008da90e9a06bc614ce55198506be33285b70b8a06bc32e8691057e068c10741af99b206bc1074b7f8ea2147c0128077060e0cfc6148b7f198e32b4666837f00ae385c70084f518aa392c66a871f19a608fc37780ed029603140e08df31cb61aec0838460985332bc19f807700f20c1c62a8c29198a0dfc7008e4b1b5208fc3a680ed003237dc66784c30b8a1462614c077060e30cc11f8c2901d930ce02a8c319c6e30be376871d1c02332a614c67300f20c1c00c80c3018a37dc6148e011b521d346fa8cda98532df4086810f03460264083836719251d4628f802500ee0c1c19c83350ea2333407d810118f91d463a88cab01f6040463c475199a2015407d8cc3098e09546a7823f01da02fc1828c7e8a3f02ac6194255898e19cc0a640258a3e0094031816b18a2386c05b8c28804b147c0b7802504aa147c3a8805300c6376c0b58ccb06fe02c407b8c2e81a303440634c2f996e32d42788e1b1b8630bc38d8da91aae1d340178cb11b6632e4616c4c50ce2146a017c02f1c8d1d460b580b11921147e630851f04aa00943a88c2c899f133c71c4c2d985a0dfc6478e5d195d30b67328cca8ea305dc28fc51f18c1199e1e982e68a3f399c12a8025192e014c28f837f198e32a42798e190b661d340558393199230c228fc255004a2a1406f89f7056e093410989b504ca28fa17ec1c3029509566168255189e018c6ed816f1ca109560128c2d1896147c12a8e6518a60cf40788c4684ab394462c8e4f00ca095472984f31b66317c62d8c5d048e199c2df84c50ea20bf262bc03d09b20b92616cc2d02ee02c465d4c5589e613f46634c2d9cce147c0128c2d1c8a31541e9843898ab03c46f3451f8a3e393462b8e650622315228fc51f1bc605dc0588cb28a3f147c01e806500f5323e02b8c8f1c86324272ec2411c95389e10a80c6996732d41888cb29bfb140433a8e269bdb37f41784cbf898e353a28fcded00ca373472e8cbf063e333228ec51f09221472385c3d90e15399e03282fe8c4f19b43134e6580ca3732731c48d022d32561aa808899272df42304c2d992a0c4c649402580c2369c0128dcd006e05dc6168e6306fe30a405b8c509cc7315472fc0b1196530b6012816f1b4e018400580ed047e397c6e680371cc6392c6168c4e9cc7399462a4e5f80c200946e68da7007a332c1848cc298a731541848c52804b369c01b803d004a002c03080ed047e397c7318e6718b231546148c5309e2391c3868d570b661d3c6e28e55189e172c0b58c509ccf398c0308da7007a00dc00580ed047e397c732837f1c9630b605880ab185e05ac6164e65815630c2731c06105fd39866a88e549cbf0bfc722ce45198e0c7c65e4e5d86520c746604e5b81020d9c6c94e599caa131c019874f1aae38e2664c5191caa130c65e870f1991395e02a81c309e6052a72ac4c70a31394e28483029ca331641898c549c9f316418f8c529c9b315c1948c589c97366c724cdfb1b89391e1af8da29c8b0c4c1848cc09c8713f40e18e099c12366a720c4c50ce2147a716c4df05c9389629a86790cf617ac25f4e2185ca0f8a709ce0109fa070c7044e119a8e19626f1cde3198a0c4c6664e098e3e1bbc0a54ded9bda33141848cbe9bdb0c741888cbc9bcf31f41898c7a9bc70ca41888cc69bb714441814dcd8a060c0a351c4dd0d45367669d8dda9b2f143c6e6462789e6189a177c4f305dd35be2618e2c9a9f13cc72144f589ea37b269bc2991bc5242e0908d6e8f130a6469b43bb80da0eea3b6c2430ed91df61658de68edf0174709475d858a242a3adc05d1c411d2e3458d968e7f1a3c6ce46b1890a1ac2350c68b0d4104a608c8128825b046409642d585860b5216bc2c305ad051e08d814685e30b14178414b8236052a0a4c11b02911ace34686b28d731a3435c46b58d1a1ad239ec68b1a9d1a76345869c85e70b14179469f8d161a7a35bc68d0d6d1cd639f873c8e3b1cd438e46d78eba1b5a398c77d0e611cbe3c4872e8e931d6c3b744a18e9612823a3c74909411cce3a384a088971ccc225472f8e5e112a398c731089512d625a85829c0313f402e837f1b85377602b8e249b8b01747004255859a09523bac3190ee936ee08f8ddc87571a4c1d54d9b80ba37126c9c2cf1b251aae34786aa8bd71a4c2f541918246064235fc6910d7d1b0634886c08d871a443614359859e0d620a0c11f02810ba616582e88aa31a542a846a98d1e1aa2353c68f0d4d1a9634786a486070b34181421d824a08721d9c2d107651ab634786ac85cb0b2c17242e385960b8a3b8c50d0ee1361615c8d849b071a446cd4d5f80e2357a36cc4770db134d61428281049d0b6e2db85aa837f0c8c16d414d89e6046c720814c837306e413d81be8eef0194180472b8a120c0238cc339059a0ff412a46e789e21b9c6c18dde8e1f)) (q (ReplayFast.packedGroup 6 0xf3a215c30d08550fae27e83ea832f0c4c0cb4e9b89e63a6a6fbc4651bed317e2698c5e84ab0c8c12a4c31861a30c2758c6131d7d0b8e27182e29ac30acc6b04d3988fa34e274ec0511d3936d614b8db49a5f121c6974cc78536331a17ec05505f932ce1588cb29cbf0a7c7584c8f806a323a658c05d196135ee2368d7a9c070c9470143bf80660efa6f8c2991be1009620080248ccf0114333475d80b61d722f2c22b0bc930ce2718c3298af11ec72f43418682315a6ddc0471b751c2e084870b06e9035606a81089d7f084c3304ebd829e375a659c485196539c6320864b1d190b8e17184791ce13aee240848e9d733ae425f8693042e34ca661c21519853ae60a985a31a953ade2d28d82965b2cb42304d7984260a6c6bc4eb5891e363e6c786b49a73105c69c4c0d856a3032395c48d0e553ace2218441055a18b439686b49d6318343534eaf850a09e409781b6998707ac0f7807d198532e614d812f1972331a756c293196d3aae02283d719ad190e2bf86aa8c7b190c31e4ea9857e12346c186c10b4218f2753c2331cc703346e5436b857e398a1b2c36506d611826f6c4dd1d2910ae278802b098e3a9c6ef842b084637b471c4ea780561d3c3a68d571b5238e420c8e968bcb03042f24c33808a30ca62cc34118b13a9601a84d31c7137ee0308d8087d70fac6fd8c789d4714242d54deb89ba37aa704c4350d09065e02e81969b8f09040a6412b89a604aa6a9c05d1c1104ae01a812a89eb017427a4017802e371a095cdab1aa604aa704c4fd1c113a862638daa9d3f141c2d74e9d861e370a617c31f185d3a6e26185189b6b032c6da4e99866a133a73fc0431cfd0bbe02e82ee9d2f01441784e958a8e36f2749c60b0d513a4612187d08943076c250436386c60c9c6d54e8f80ee05540bf473f88e60a7c39f4e8d8ac615bc25f4e8b85a20b342054e8989161934074840c8bfb0a9423d8e5f1ab217f473d4e878d2a15342304e85824604840f44e8381c6039c0114e81881e104c1d4843e9cff08c47284e7d831a07ba73dc56d0ac212fa73cc6050c2e12fa73bc4810f1e363c2474d2f830a027c0fc82b30b3234ba3c7c2b10f1d39d62918e7385ea0d0a738c4e30e160b9c737c095021139b622d8457081939961058e649cd70c8418f8c2099ff306c1968cfe9cd311d43058e5e9ccf10541e24e65829e07b2730c15504a536d623685f90d4236d472d4e5f854a1aa272dc3a708320f12648cc9108c1379e23d8de69c9f0a440fb8e4e9ca313940a041f18c8a122436041ed83e20a040f64e4f830a0682726c57306e1392e0a78252932f392c4dd8261132d392e133825913fd391e2cc81d09c8b347c35a4d2d8b3234b435c4e438dee073a71fc127033938d6093819e9bb7376c3bf4e2388de1a7a70cc5e9195d384e32386c09c2316443594e0789ca1384356478f89021e3a6fbc425078937c62ad846f0d41379e1528d588e9711bc3a54de38c1a1aa26edc7270789056e0ad8dd69b4315c42b284be999312146644d93855a1ad26bdc2970bf21a72396c72d07e935e609782329ac3164435b4cdb842608da66ccd310d39335e26f82e699ab05541264cd39a621a7a667c45b06ed33363c386b6999318b435a4cc7825e08d2662c3a90815330e0348022998315d46ac451f8a0e147a65ec5990d6d32e614281b6996f11b42f9869c996b121c64c43c7878e1182659c6390d693266158878f8c5e1ad2396c72d0f1d1dde286877698270f542c54c0d829e07a2605c06f05fd01360268c0d00ba016c6054c0d809a304c02c8c0c809b0134027805119310cee19d8e64996313f40a546238c4618741098e34995f030410e4c4780d2311a395c2bf0d81133e035872a877f0efc26742d9847e0b6471b4cad89e619cc6cf4cab895e388a1fdc4e707f532a61ff8d628bcb179410e46678662199a649c4e7008e0ba2648c0811b2513b60c8828a87f7011c17343f787f60fdc230419789da16fc1be81968e170114385477389ee1dca199c071066531fe1118c7e991f134c6d54c7f89a204b263ec3530aa131ee1098250832f38fc6e1402d805a065c0954c7980b2090471b4c6187fe399a225c7270895317e01a830d025a35ec6ef4c5d8e2e076c0964c5b807601ea62cc0651aed0dee0ef80a486eb0dd4228837a98a716cc6298dc50032381a62ac4fd00ba07141be8e0898a713f402e85b31b42052a623c1e70a1635aa617ce61005d30a615b8250879f13c43a7874d1aae36a46d183891b850f261e783c887d7016c1f540258a1e092c6bc400598c200140b780248e6306a404ec54b16f9014e24787310e7100960298025060e30bc623833f19ae015c1bf84f11b8636a43a68c290b960272628c5cb0a39014e6238c2f00ae0dfc0128307016232dc65a867309e2370c6d4874d00a61472627c101047130be6238c2f1cbd312e0c784be988f05ac002409d996e32c42788dc300a636a404e4c3387b20ba2618c4f1098e37c2617c00500c635825bfc54f16fb01fc0c84751885e1d4257cc5071c211d4620e8af88e3f0f6c06d471b86ba368a377c2b90515147e6a38662835f347c35b41a38a12358a05ec0591c3100160128307000a0cec0bb8caf18c232ec66580551c250016002817a813b1d3472a40538b9632ea002c025060e00140298c59195a02f404e8cc6817b) (q (ReplayFast.packedGroup 6 0x155c1b6857d1db10db612f8a0686970d2c6a6820f1dbe1cac3238f30869714fc24682bf0e5636441a58687086e1cac3228507057e3644246829b0d2216bc0c5854d051608541d98461020604bc11c434b8c8a141c14d86911a820a4c2f686130cee0d2c55984bf040a1f0469d861508c633621a5c29b0d22151c0c5854d05160d2c10a8229076606f4230836d1dd107760ee8d83031d38a6142827b189534fe0a8807702f92a66142827b046924de05080228957028c0a881f283bf17b4309893683bb063c57b8f211dbe0af418385a915320d6c79b872b0d763cac26084a7095212ac16f8f431c52197c79d84e109aa08e464781df03ba05f403c8691022e040c69f4f3b826e14dc76c4e29842638a42708f3a9c533d1415e8f4903b238a27a4ccf50ab23d1e135893c9e8b09ac57d4f4385be12ac25484a709821aec1ad85a91dbe0af4348830709ca135c64781df03ba07640be80791c52197c08b84791a7f3a0c2028d3e9c531a441098e289e57169c2d48f211dbe0af434885831e56085c3288f3f1e8207647144f4199ea1564489826112793cfe57d826114513cf610b85ea926f1a6c34e855908da24da79bc18f1e6e2bda79dc29d04693ce63d287a7097d3cde54c835b0b4e3c8476f83071e6e160c26084dd05be138426a868704723ca421a8647191e077c0ee817d1bf60daa647ccbb19da323c01a8c5c9e6f0af46c88a990b4e16a479585331e6b1844799c1371db13cc667a8f2d0ab23cbe12f89129e5b097c5144f2b8d222acc79584bf0726224a795c29d1a812ace46488cb097d2a667908a991dbe2acc3a5893a9b23085c3008d909e4f06cc11c4f219e42360a1a5cee906960ba2791c21500453c8679182bd0d223c842be8f269e43169c2d48f209e4f061c14d8479012e34cc0de822702113c8615e86911e423c9a791c2071e453ca6308867e9e4f0a6c6998d41042e12fa792c46f08da2a8a791c5a70b52061c14d82bd0d223c8c2c084dd027a08e408081b49e47061c14d81b7023e04f46998217097e3c8644983931195388e23882dd1c460f6a78fc691091a0afc2f3872a9e3b0e2452d4f1b88f204222f3c29d08f2350469d84bf042e179c1458f1108c13c66045810898fb195463e4f17831a008a78ac151014607b2789c3a507e90d2e7748007007a358c1a54f0d853a084c7864f1186a60d540c84f0f831a07ca786c2bd0d2219543288c4b9a82312c1454f0b96fe064404383769e1307ec0ff88fa9e0f284404f89569e030aac7804f0583fe1d2a781c5cf1b053c0615489569dff00740524efd842e0a2a77dc2cb059a0d0a77cc4a70946197a77bc47502113bd61458d41031612fa779c01701493bc669d8dca9ddf01041744eed803203b2775c5e7097d3ba61a6834300ca358a773c05f06d53b8e0698e629dc3020c0c84edf840a07fc49d4edd812e06f40c5872b1d3e360a766c507031616ba762c48d0d7d3b0e06b81089a6f16a425f4d2583f61852621cc43135931f632884be95ef063c4d68af7188709ac4ee455b8ab63b3257bc9ad04be09c44cf4781831631f237ac2a1012e06ea138c6470e55063e53b89e11dc22c0c0c7846308a629dc1498c430aa61a7c3c087850dea1b5457b85391dba3b7c30a82c1132609c41548ee3041628bc4a0814f033e049c0bd4af798862c0c0c78a7715fa08143c48af708f2161a621cb03031e29dc6928c431d862504773874b85261d2c69b878504e21b541604ec394ee3b147654c4394ee34945818afd1dd225042ac810708f23b0c6214ee988a60a4c77182c10e0a349c2ab8ee788f22ada772c2b705153b8e15582a913261c04517418f831e38d2770c26b16013b1e04f81d09c6b2c041358a769c47116c1b84aef8536035c04b81088aaf155c711418f960629dc149818f0a723b1c2a98edd15de1a7c3c087850dea1b5476f86150582264c13882a9041628bc109814f198e05ec71a89409dbf236c46b81fb03fe264c4a085650ae23b3a577c46f08da2adc1f08aee9dbb236c46b86010f1207d40fd81ff132625040978da102a605ea1f0c43701ae0f8276dc13703013b5e0c68c0c9d97083465c4ec794ee3b5c29c8ec50cfe084c46d88d7053a08d409b8ed11d96174a762cd250a720a4c30886011d8a1e1436a86151d8e264a692c1f503f607fc4c98941025e061c6924ed985be13a21f0c2dd07c1063e5818a7715fa08140c7878915ee3b5c14e855316060a4c1098eb1046a2bbc270846d0b061a7c34a854b0f0a0a2c36a82a705813b5e12f8a2e8f130a4c46d88d70c22180476287850daa18541608993054e0aa4517821302ba1a542a58e2882bb12fc768815d049d063e57e88db11ae29dc3c48af71282156467a8bf304be083c517853f056a0a74109867f051608d43258641031e3b5609b84be95ef29dc12f8a2f0426331a3c4cafd14ee0a4c2f686131d8a2bbc3bf87810f0a11b439386f50daa1854160899304e20aa451782131daa03a457b8e5b01920a740848233011604bc3c489409dab084c75e4ed38ab233d2762c5ed0c263b1434e4ed18c82192c25f4ecf8412331c13f8eb89d9b02340d04ecb8d2a084c2a782b71c513b260e886f70e0530a61098c289d8f236c46b8ebf0ba53b162368aee9d830a6c7604ec3811a2ada760c209027a061c0db4ebf8b3e168c25f43cf8612) (ReplayFast.packedGroup 6 0x9ac5168aff0426331c77f8601056e1aee78084bf1da2055c12745cd81ca3352214c70b055a10a414985cd0d761e1436a82c1040a2324465826b1e5a3d3457d46bb840e04bc0c3829b0d76035c792470b843e077421481870b9a0a6c0978207036e34f404b80931b4a13542c08695096e12e425685470a82330c6998cc7057a3cfc3c4464785a60f0a2abc4851ac110a614984290b9a3cac15682c10e0a349c3818787053604bc2ab8213198e08cc2f680d70d3a110423686b715da16444c345578b9a0a4c2148f2b055a0b043828d27025e1c0c3c38f2d04be155c4ab836d1ac2025c2208ece88df034c6e544298b9a0a6c10f81dd025e3d741098cc70466032406b8f2b052611bc3bf87850db61b5469282c1132625bc4c38f3b054e01d421486471e1603fa237c5ed0d3a1a6c231846f08da154c55180970e153d7610f81dd04be27ec1c68a109d9f1a7c34e85530bda2a643a14ec1857634ca3e0c5711d8117363e08209030e0a6c09785cd036e15c42b28f5d1d9204840a9825f102e3b3a7aec7c1041217345154f25836a06dc04b85531e4a1a7a7a5c09303691f0614d87c111a223547ae812f041a14ec764818100c6097c7a58a2c83a716640e94f638c9a3d7e07482509ebb1f0477bc26b15fd1f0614d8293025e08347af853b1d92060409080631dee1e1436a8d250f82097c4ab8f4b8426055c66382330c02034c0668da11b9606da77bc121041a3d7477b8d6b01a6033425880231b963d2a7b0cd3d050a08ca7afca2b05263d743c286d51a4a3cea7aec29b025e084c11980d7198e17b434e869b08de11b42a98aa3012e3d0256ccec3158b2b647568ac49d8711d47614f5b8d3a11b456241d3813e074a7a6c2131dfe1c043498f4c8b9b0ad40c3829b025e053c0db8d4b0b9a05ea7accf5701d9058e24682bf02c53d5e10a80bf04653d5612f8a2c9ea70a4c34e46c58cae1b127a8c60d18ad3d3e2ba8e5e987330e40538c689c2318bc7084f4d84261c0415a869502b93d2e0478d3c87930f240ce4f438a0e198a767cda10c023b3a7a0c12f041a06e279fc20515f93abe308813704713aa62bb81b89cdf360c2ce8ea89c9f393c14886f31d5d33be73782328d9334ec3644c47826a08ca0b1c163188e3b12355c5730d5532f62438cbc996b32d44c0441f85da107c6774f378a7e1a1a661c27f050a330a79ac3fb1e3f113c22d83789e37049479146bb8536081c35d4f0b81ba0942780c69503160a2a77fc29b027a184411a4ef78536083435dc12f0d753ba62ac8185033d3b7604b8f1a9d5f1c1416046bb846608e475785ed0d753b2629d820d025e05ea737c21104e9313e04f8a5a95ef08546994937814624da55ac1dd15ee063c55a8e6f189d3a3e32b82509cdf3adc78e8a4d0572084c3488e6f0b3a168414e847905163c2c2b78f1e9cdf3c7452682710572084c424884d0d223b1432a86511d1a0a7423c828b1e223b22627c1dd031e313c57b4e6381a639ba627cf1d149a27b415f8849109a14f46c1859d0b42098c5398d911d523a3479a4ab5956a084c34882b905360a2c426853d041a04bc7478181046601e47314ab5956a27b462784ed84c629ca1e4c12704650d2e03480a483bb063c57b81dd06960f247748a2b053a0afc3488d830b3a3b7400c821509d93b7615f848d1b06311c6c885390d220a746a08edd0c221a1c09b817b0b9e05f419f84e89dd328ac627c2bf0d220a6c6a0848d1b22360c2ce85a1189e3cdc3088ea900423b72627c2bf1b221a4414d8d41050a085476e8611027a313c7744edd8e5619146c185a10b3a0afc24680171dba03b408b4ee9853615c409e81bc9dbb360c2d0859d1d52005c77f4c91820e025c6484e43855618540c28e430e050f261e48d829d930ddc1b8810105be0b7430e823687933b2424685a10b3a09c415c82130d220a746a0828b16fe064400e8083010e045c07483c90e5631f429781371dd2138c54c43c988760f2477b4ec98b1a09c415c82130d220a6c6a0828b0306062476e826b131e2b641558615013e3b2276ec29b042607d40fd87c10a7a04bc74782331d9b03340698022945709ac12f8a2a956b08242d28ec5091a0af4348829b030e34cc6a58d41042e143c69e8eaf1b42041c69d490b8046034c09f82328d7b0b741ba4661853a198235dc5530d350d2e0ee8eb7031d077657b818f03ba0d2c6c18f2b05261cac7a18f0105821c146938f3f0aae1aec1078c8f1e811aee34886bd05363b3435e86bb0a0e3cfc10b812f0d220a6c6a082931e563c0416087051a4e155c7a585ed04720a6c34880d7156a3b7423c85470afa242a55acab51d5a2a8a7a5c12f05363cac1498f0105821c14693869b0aa63b741498f2b1e020b043828d270aae0db27a2c29b050a089c0da4f438e561af479586911e8a3d0c1078f4b0f0a1b5430a88fb0e9615646478cf49e973cac14985571e92323e18385871a9a13046474f4384260a6c766cecd05153cee135898e9e6f0a6c11a8237027a040c485cd3b097d0d2e0c7834b1b05058e0b1890b00d20daa795c1fb040a26321a5c18f15ee07741a54c47988e242c790c06d022d281e2f686130d3a11b4576434b860e0d2c26085330c223ca43238a071dbe083c7968f2f0e9615641b68cf5191f0b7c2708c8e940f3c04149813d1e5a081416087051a4e)))) (q (q (ReplayFast.packedGroup 6 0x26043598d2f0e061c143798d270d3a111413a821115b20a740458101079126066978a5a8da70514651819512ae0a6430886d3041e1bf45388a071a621aca37ec5590b2233d46a68cf68da7184c2f68185184a0a6436986fd0d6634bc3828d271eb51bf630982b30bda0a745328a4d08da11e462781090192296c2438c351a5a1be431487251cb629b41c68ca714851b4e14c82b30d1a06142f6829d0116040436986b30e061c143798d27033a1a74093844519dd1b4e0c28299053a313c52d8c35030a1be437e86f30da6067405d8127193608cc29e8213130227b2350c2990342378435049818566121c61a8d2d0dfa18a431c86d30d0a29b405d84351935255e48e893f12820aac47dc61515da1c0a0cac9911326262c0ca45cd856e17320cac965028a23ec1488ca30d661c0c3c387051a4e255c379829d032a2604598898d011615646754957931e3ab465a898712ae084c330498192ca051465188fb05221acc3828d270de61c0c3c382ad053a0654598808b1d86261c236869f0aa6260424386b70b1a30e2598c14511f625941488ca3166206740938a98832b051447d89650522328c35987051a4e0a740c18b3101160654675cec30d3e11b44c34b3192ca0a745988101046e084c12f895696632cc412f89571933084c772498b9326051447d89650522328c4c886b30e0a349c3818787055a17b4675869d0c2611044c78c9912ae084c15b898a99473c24651896499d725944c888fb1326261c784829119b31acc2368cd8833f08d414581270306067a66ec0d70cc208e410b8ed499ab035c6524cc3890e34b2653c5391c11328e0fd81f9123925de4bb8389130124e62708d4c8d670ab416045579276250415985910aae1acc6518938994b10cc694498b99921ad44c58ca38c523d7a63bc6630802122c08b4c4d9a620b0249ec271127930e629d85d2986b0acc04f8e46984f084c7af4c25853237c46f0855a9833122c0748116982334bc56d4aff8a1a196a576c787197a24ba0e7c143039d1e1629d85dc8e87117422983dc828b051462b81450536190c0a286170c0a1864306812f0d1e0a6c3a18785042608cc21180cd119e0adc2e68dcb0c45233e13588ce8f0b05143a1860d14551dfe2468d3a8e871d0c526839d14e11d0e0a287278aea379a364c50f0cfd1a660278e368a87043c07280e11de113b6347872b1b06123428386c8896f05ec0bc852b00f510a614d813b1e950dee25884b70b5505160a282bb028a0afc1bd8429028a13b415b878889db0a6c13f812f0466331c53b8965109a0a0477f8601021a040469e81bd041a05ac74a8a710b2230940798ca486f710a40a282b713da13b4097842915da051414082a714ee150c14d827f0466083466385ed14e20adc4f6837b12ca08345388591019205dc08080d70e8629942a9846d0d321de43bf87870e4e384435986b714e618a42238e670d09150e0a2828104fe0a6c0978d3d020208ca210c3af0c7e180479e41458852150c424884d028a10842148a7108521e12577ca710f0b0e4c52d4543840e0512210c187053604bc3c281b685db084c12642af80c23b9a0e9cc39183105160a28429053621344248543025e074c10981550466034c21041d3885225944f682af028a150c097814302c60bb453b81810a0a35ac034806d022e122c52d8a6d013e18e40e981fd14e214ec32e8c768a8710a457789ed04260934424884d0a852bbe2148965028a04bc0bc82ed95de10a4424884d0842017c03b806500c2045c521848b14b629b404f82ed01be3132210c12f0536108469e82851d4d2bbe097829b007200dc7b0484788ea2bba3c6c28b08be022237dc5010cb51ae61d984608c6b089c14541d38b32121c0e98d2b0d71150e07280e10536108c6e580230516023c22f84a182160222211c29b0276034c1194145828a05ac0b68429041a29c44b2884d025e07d414d842314ee1644250821302aa055c1198f010b5a2fe4771828a894329c44b28a770b22212c423829b0326087c4f68d5f0f121bec34284a100ea290c21a8a6d0c72037c653806d1eb112866108c251822307461384c90a1616b427886350252150c25046fb92ca0acc0a186290d661e3452d86fb03a51e2627689ec884705ac424884d02c6084c3c48d79198e29cc3958d831b0a37fc5368d7508463284237c0f3183d05162148849109a04bc14d814504261e241268cc70b9a08cc53980e101d229b46ba842317ca11bc1454145841a10a45388c3514e604bc0a2837b82fa14fc1d08a42828b08341bd86af085229c44b28591186a27b40bb81450b62346c1218cea828b29c44b2859113da04bc14d8193043e2bfc66e8ceb1a2e13240948241028a1b7c652874f1eae318c20084070a36343c18b8d0695ff1abc2d8437b986a0dea210c09315fd0dee2148a7712ca29cc395864514da27b409780df06f605f4210853f193701d4521437b825e0a6c0c9821f02ee0dec64bcf5718c50dee64d814506f5318e03080ec86f7360c1b58ca3192e017c26481290dbe1d3c28d830700f600241bd442182fa14fc33c8a430842307a61ac42904c627b260bc00b01d92bfe14d8101011e3c8c1194aed885229d24b7cc35182e029c63147898426331c14d8eff0c021aea3c2c7c10aca3ae2385c18102f6018c6e8442988522354468829b04be) (q (ReplayFast.packedGroup 6 0xa7415a821313021e9c3d28587031a3d1c4c38a2e8b0f0ad41098bad05150abe09f81af055e021a0adc0e502b50abe424884d03c70ad4109829d175a0a2c0c68ebd0cc217344a041af8426021c0a281e303fe1e9c3d281ae83c7084c4268849035f3af433085cd0216038476b8022827f28ac548813f03c6188c0a280870d423b7c142821f055e1d2c2c38883035e07bc49c8d4d191e13546d241af822606ba311c1450c451a8610a8285024a24744f68a710ab2080c426821f19ea098c2c38a7306b6220c49b81ef1272353464785351b49078e09f8a91053a021c0a2898103c63b7c35082350c46263c15746a1828a3b7c043829d1302121c79841e3853a2474426884913da29c42ac82030d42078c11b823501a603340808939126e30dc0558c6483c72474538820313da21344c084871746098c1458a7303c618443008cdf15b2090c2838d188d432124426829d0d4208dc06980cd15b51a8648e8a7104061564424884d053a26042f684871746098c1458a73030606343308f1503a230940118a65149a033423684791e321a82243c4dd0b0504fe51580871d6e04fa0d7c215050e04941ad888306da24da09fc991152206bc2438789042a085c0928893102e021c2d18215042e049409f4893810e168c426813f9d7e14b409f893715d904fe069813f0471121e0d78991042a0a1c14281251522021c0a281ef0226188c04381ef090e07fc44989370e960db2449c0d3026a08e2243ca2d03dd06be3c480871322085c09281450c222a8c2c68ebf0c46213446d8893053207fc1568487035e1aca551c991010e0a1410a8287024a2a440a281ef02262acc3118aa311260e241b64aa383fe0a4c04381ef0c2617b449b88830e962adc66c8aa2956708540928a2d909a296c49b888307122932364c5210d9128ae516825f14e926464c88eb7010d26464c8878994561e224c8ca91053a021c0a28ab3156a168c3118991097612a4562499195222acc14e8237156a021c06680d303a208d408f89370b462644253852d15db3ca463b86869323168c11a811f130212fc29d8421125e1a1c0c681e3087226440114ab5956a0a7411a811f046e0334069808715b724dc73e81ed02a2008a559c087053a2a444c081450c22180455985a3158a3ce256cc981097e2b36424825f10292b1655a8981097e312c42481ff17592ace043829d152226045598ab5909a205e12f88169567281c3008611097e14842ed4a918576021a517cecd046d281e091812103d5264603b817e931f13842c1498d930208d409b8ab29317054c0f6498784261844300815c93031a547024977875210c423882dd07b5255e072894181c2008a49fcebd0216399249ec167153124be3498efc92430a7c6f148fb88e235fa467cd4109db11ec6f384ed0a8e360a441c479053a398a37ec5e11a92187237cc2bf01d23a3a330c29d01a6311a311cf2f1239185614882c08bcf1864330455b8a7e01ea2abc11f024a08d20efc1df140d12de2f680c91cb5111615b8f628793037c396436d9a7611e444141d18c261982093c61308ea335204ec965123a260453b4087853a0274348808708f6379c15f8d831a82151c2764087813a049c04381d104e23bda0e8c1271eaa021e04e81451946049c043820f1b061cac28382bf0d220a740e88e9f1c16153c1458213055f3b4c79641d184d624f479741958572384a043c127013a1a44357814519460a7410f848d057e360c395859d0b42065404381631eaa07740e884790bce14c409b817d055e398c03d40879b0616842ce829d0d220afc6a0872b091a084c6c2865105162dfc0c88ec30032007404383b3097e1184081823309ca08da0e8c977030a0aac2c6836d079207421b6c2910df21bcc2ad836c8793097c7834195828a087c49f892f03ba0e344904127813a051465181271b061cac283820f123a382c53a8ed314e1049e53a809d0d5e087c55a8a43071a296a04ec12718ae183471a812718ae18143068de709ba1cfc23d868f028a0a740ca83c9041e233c5158213056e17343118d41013a152c0c88e79021200240ab8e7f096d0f2614e8127032a315c6f3873f08f605142b086050c1a137434788cf14560adc3118d41032239ec041808702ae3064176819f821e36720cacc570c0a18346f3814519462134424896514e606541078a710b2233dc6f685471cf2098c28389ed04260adc1274195853a1aac0c7cf1d1499049e0a28ca3053a087c0ca83c9024e29dc4a0818f055606142228a7716060a4c3458941041e2bf45d58bad05821564381870504be09d43798a2f04220adc0cf444584d62c0414e825f145e14ec758867f0d0e193421c4127832a0acc34683c9028a328c14e8445041e2eac37e8557030a34bc14882c10e061c1413a86f3042208d456d8291024e3ba456b4557927e3cbc30a8213056e1c0c3c385568dfb29d448e8a710b221bf46ea8cf6888b06541e481451946111447d895718220a443598d2f0e0a349c4c386611589261e1098a2a92af0514651844505220acc0a28ca30d6634bc381878704be284429d867f0c52193435a8485159923ee0ca81451946260422246d380de03b2222c2b3123a23ec49f43c98792087c0c78a91071a2b721e4c3c9032a05146518c1112ad0f260a28ca3032a255c36985ed030a0a64159868d053a) (ReplayFast.packedGroup 6 0x23fa647c27f04ee08d263bc61307c5319e14e8ec281a30eb40684c05842e3012632c46708ca292a45cc46908ca22e2359c2930d652b5e14e8ecd1e362b5a627ce551aa23a82626c4d709b608d2623c4651ced29be234846514d118be317863914dd310e1568aea986f355434e487d88ce119443e4c2589023ad235cc215050e085c35c4c19853a3c6c11b8235023e3b3260bc47906e11e560fd81ff0f292dfe08f8b7e81a308540684c118c3608d2602c60707550f36217841d085a2a321e3c3cd078d28f61cd8a3c97570a6c77a49759d5a25d25bfc12102f12cc60fb8e429603137c77749fb857219444fd46ef8d22084c3774afd8216031a3d7c29105261eba57dc46908ce294a57ac29d15df3504791828a95db12bc251861c95d70a4c6268f5295b710bc2138a6695b311a4233846515512b5e0848023089e031a559c41d085e109c5754aa388fa0fc2538c41d085e29ba526c0111dd913b62ff84ec8d4b11cc35249db8b26319a30fc4e50c3d2506080837491b704c47a548cf88ea0f72124c2bf0d220a944674145857e09c40f880ec811b021c0468144843b092410e414591b6310a046c08d010e09c44a08393028925065148a7104b2276a40bc009102d235669d8eeb08c1087606185e904391e1623983da8de30a8476e40d588ea0a8404980d48d77122c6f446b5839a33822b1c043036902362b1808c8c13086475e45638ac60e4c0438265139d158e04388d482670a4c34f408d811a04ca1cbc6290cf9086e31f821a852b18fc3248da08437192474641a18802198a099c0870d6902762868dae811b2acc5778849109a021c4d68a770a7602741528c571bce24e42fe86ab0c12154c2ba8a650c96055c5268aa3123a086c3428253011a07d42e7829512ca105406e8513030a0bac1ff81a114da1bc424283a70e520fca04ecaef0a7621244268087013a082c0a782b502fe05ec01d821b030e264409981e90b3e02844a0421b8a76082c0a7817f02f600ec0a084e10bb90276577809d14ea14ec0438563149a0e5c1508a750a76212442689ad0f0a154c2b285711da219fc34286bb043636843128157086e05fc0bd8253158b00ec6d346bb856e212442684450d7629b42ff8db514c90e5e4b2891d194606141cb45638a7621244268087135a1e1473885770ac615bc33f8aa3097e086c42688491ce2154c15b8445049e29b40ab8db51d1a17fc5324397810e26b461285ed0bf21a1c5328437072e290a04ecaef041a027255bc0cb1cb52ad62bb86f48d6b1ad44d64ab3810e236c4d64aa38a52055c0bf817b00760502548c16f0d09190e1518642951f0a8c1454a2f826606e2516c08506b128ae00c80130149286e0358dce921719144854a1188e211841b383e293f7086c1274991840e053c15a8d4a931b02dc05c8c048ab7156c0bc49419da2255c725493f823e04840bd48d591aa276a49cc4731d25244e10c8250921710cc6f446af82f61abc0bf48db84ca09a453948d584ca29c2465c5e10cb51b1615c86c49193055c12948938a0612fa352c60b0d49205e00380a48f4f0adc60c47898a7e05fa3a5cc0d050a3af235ac25b04ca27b2357c03b1ca11a860a78d351c96042c606469b8b1a3b1a311c21b0bfe0eaa2d2c18308b63662274c2e109d1161e26b861e89db183c25f44bd85a20b2c1ed441f8b4e34da0aec1dd182e026209fc68f08f6123469d829f0576084c4c08d410c2e39e478685a91d89021e09f829f0d1e021c15d8d4118ae13b4306841f0426173475e814f01d20384330810b02b9107e09f8c570c1a1e221d0c4c9025905760ae824e83bf08dc021823483bb0044003809883ab0a7c30c84730d590516508825f14b504fe04381dd04260ad40a2829d13022354468813f02b6077c34881d505160bb4127818d01c2242c63e41df810e0774109815b056a051414e898111aa23440a78ebd0cc2093c08580e901c21a6c0ae8101130e08da0a2c29d010e0774109815b028a0ad409f814f1d7a1984127810b01d203840ef815d82ba12f4259865882bb057432c84bb1e2e24ba0aec4b10a0e3c3c0114145853a07740438213027e051475e820b0216043c15a8213029e093c320864b1302057411a8237131a047c09b898f020612fc79c8d3b0ab22fca0aec2b50426093c320864b130208fc24386110cee19d40ae8f390ab22fcc68a8ce91a1a31cc6a0805504aa1df468041df8d2238ac6c1415d856a232c464815c83bb28ac3c4813f083e27b40a28087041628a410f81df03ba0e844fd41df9452244c2ac829303ea0ab435987030e0a1e1c69381df0d3e110423686b5143618a406b867f02e608e220fc13f04be021c1058aee86db06340488c94855f026408441e3819204220d7c4310752060e16e8d64827f021c09f81af0306234446a81e2830704fc0d78087056a084c14e8145043e0abc35085ed0b0e1abc348848d03ba0a2c0c1841f0f4e30941b6441f84261be4350862302b60a7415a8981130e10f42d284871b063d247298ad715ea2bec20f8a8e8b4b084c2d2893e8d43188c109815b056a0a7411b80d3019a040c080869b1d7a042c0878c0d051234ea34dc023126e06343c645878426056c2c38623052617b40f188db055a1acc38187050f0e349c34d869d0ab2110446586b70b1a24fa311c2b502423a1408582ec8b0f))) (q (ReplayFast.packedGroup 6 0x139409b8b91077e2d346fd80bf07fe1c7a02bc2cd0d2a117c22c8453023e143438c809d07ae2e2427084e5170a2e3416a8b908003059c0b884f700060b6c3a78d570b661a5422f845908a6047c00081c700ae0b342868719013a0f5c272893117122e146d88b909263395c0858b3f167636c45a2405782ce05c427b80030b66015c085893080af059c5c380571277042c59b41c782ce05c427b80030b66071c0858931170e015c59b49319cae017459e477d886a10220e3c10b038e059c0b884f7000616cc3be8e5704862d1a0e3c28302ce05c427b80030b661a541448691021607a449881c71cae07143708b42838f1a543488b37038e1b845c7493182921df60588b368dc314242da40038b660a0c1438b8309e602f45b386e10e9e355c3be824f1752090c6e48dc5029201545cc8b3900061f4619c8c6080072ea43368691173e000c5cb83351d32280c5d2859913ed000e000803b037e000c6d88b4f076a2e9c1188dd28efb16cc370874f1aae02f45b38da90d2a117c22c8453023e1df45cf87d117320b34286809d07ae13842728b9717460b545d347d1817a2d9c3488cb11b8a346c0e0823f07ce37cc5d284f502162ce23bec5b30d221c642008b99196237140e0823f1be62e9427a8c5316711b8605e8b6709e61a4408f86e1185a2ea45d3877d173e1c6433b8401173234d432e44f782e2059c0ba868f023e1c343a684f717422e0c2798c2d174e13943708ba90efa2e7c6d98677172e357426383b51c720f540198b4e8efb13cc6168ba70d2a32b43398b970a3a1df4283875b8b7e2e92370c4f3185a2e9c336851d0a36131c5cb83d71b662e7c70b85bf173214245d24557821607a227bc17502ce1d3416d8bec88df141c2da43d78d2a1a4c08f82cb09ce12fa16ac4cb07720d7416a43cb838216d216dc69508be1a4c22c8453023e0b6c16683cb09ce027425f84eb185a3144339866d17c236cc5fd43cb859a1a5422f869308b2114c08f83cb013a12fc275850907ae2ef45e0866d1b190f5e2638e310a3619b45fb43cb89c213941c584f3171a2e442e38e40871735bc6168bf085b71a54348838b0796134423781c109ee2e141eb8e550a0e0b6a27bcbd719621bb438e8d1b07ce2f1c02e8691098e39541998d4f0b6e199457c8bfe88df11bc268c4f109e62e1a237c6950d2211bc28385ad0b6e39545e3446f97fe1a44336851d0b6e16c21ebcb87170a2e4c336833287971a54349811f0596139c25f84eb0a0e0f2c5c9866d18a10f2e1e5867318a10f2e1e5805d185a11bc1eb8be088df36cc5fd83d78b96189a1e5cbcb185a36cc5e9438b87162e1c5e884f71b1a38c4616867317622f4c6d98bca87172fe42788d8d0b8238c428c84c5178e31545c886731b662e221b2c1c51aa50d066d485b31cae2e3c6ee8b8686772f345dc830f16390cce263830d1bbd0cae1138cae864313cc28d42f380b60fbc179431d855a11a4680419b884a119475d4129853634cc78085ae822b34ac6968c1c805b19e433a802d060e0c84184817502ee05bc3b88115025233f46888cd119e6328401a824100b231fc36e85b30ee6051c68781c3099e31ba094c31d19390456671831d19cd00b633c802d025204546734129862204a4698816f19c904a662c832b0666305208ac16f066634c2016c67908de34c41a08535060e00f4173847102ee05d419d8675022a34446818cd119e6088c268802d0dba16cc6e2875b047e328409483df194a0eb46314129833637ea016c129005a0664620870f1a19066e33c817502ee14ec29a85010c7e122c1e5834105960f5c1b2836706a6343462081b9097e345c0cd87a8822b19e42378d31068214d40bb8175067614ec33a8665062234a41888d09022a03ec6434115860e332c11184d10aae34c401e82e7076a04541c54557825200b40cc8c3d0e1e341208ac6dd0dc216cc3b185fb093231e417e8c9f022a31b21c5c3071a6200f417383cb19960f5c1b283671a0a06e42e4819912620e2c49d446f8cf20c1c3b8855718b203dc237455799420cac62c8c0e86770b2c18385350cea140433c827d0d261a545f28bfd097e0cac188811f0242155c5938bd717022e5419d8771044619345bd82410fa134d611f8dc49a6334c419583151a0534c660f8311183933e667c8c1f01f6302267cc0fd01f23222184c30919f20c746814d2d99f20c9468143218642306c18e8c1e86430cac1908cfc9a5734ac60f830f19f934ae185831918350c26188830919f934a662c8cf08337066c0ba8cd09a3713f46e04c9d81ee327268bc5c919e5345615684851c8a1aca541c39f07362a0a683c47107b5080610086149a033aec61287391a4e19ac7a94cb58c1a32d21e4c3c9196533d623e841b091d33be6bd85f91bb533ae1598c2489570aec255442b80a210aa1f0c61307c132f61598cbc99d30a7475846e780ba1b9a629c06718a5337e2948e2499b310b42138a40929b0ac44a64ca78902329c247430387fe0c0a154c2ad05560aa44af4cd59a4e30ae14c869c980f09dc1284c038a1a198a600c0b103a502de05c80b718010c0e037830292df144425f40b387be0f7430d804105c902a64b780a9180e02cc6154b0186de2c02056c4a3060502a605480ad1805333622d845107bd32d614f86ac994f333439b4c9b8902364a47fc1fb03fe) (q (ReplayFast.packedGroup 6 0x103432d86651b8e146c5b58b7716de0c8c3a7432581e62dc2191cd571c05016e349869100b62fac5dc8663064a0ff45ec405b8d261a44197832717822edc02bc3fd0cc501360018173050e0a0c126800100b60f5c026833b00ae0c8c18d832717610c8e00081c9162d013602686930d220c8c19e8b1d161e2c9458982410cb6131c332814c867b03cc191c6930d222dc45bc8b6d16d61344331865b07ce19941788def0665016e000805b161e0c660798b6480b7000402d8507164a0b6e0798b7880b70004026800302e60a1c141824d0a26016c1208b7a839703f407c8b6f07a62d2a02dc4eb02e6000422c845d1c6e1bb438e805b07ce102c0e58b6d01e62c5a0e5c00105e20c1c0e4831b16e20cec07883fb07a62d620e4c30700022c74586830d01e22c4c58583d307f5016e2758e370b661d34251817300021a5434786910cba19945eb8b7b00b6081c105858301e62c745908b1f037f130c2dc851680b71a4432e866509d638dc2d9874d02e607d40008b7b00b616dc0df80f306262c720dfc0010a3a03cc58e405b8d22016c1838e5d037e25644af858f17f106fe34881bf146a164c0e441bf8b32072202dc1bf00b607260798b2080b71a440e681c903960b6c02d8a0285b716446618a12837f253c02dcbed06362c9a001c28705060934000845908ba047c0bf84db0006016c27585290a4a14ac27f850308262ffc0268289050607ac143824d05e606fc0ba82db13f22d9216dc69104861dbc50189fd05b616445ba42f385120a0c0f5869117322e1c5e88243038a0b6a0dfc289050607ac34881bf16ca2e3c12283ef05b6289c2c88a20837f1a446e482430dda1c740df8b7505b607145b342db92b62554316895e837f090c34883ef05e6288c5138a2101e219bc2c78b5d067a2f720bacbd701eb2f1c1878b2680b7047c1438283049a00040bf84db00061a54349845908ba0f5c25f82cd082603d40ba867b0a7e016c0df82db17ae0c641878b6b177e0fbc3b64319961a090c1f7881285b72c945ea830f178106fe5878b87061e2e120bac287050609345ca845908ba0b34209869117fe090c41688130c5a208207ac2cd050e0a0c126805700b614fc22c845d059a104c07a8b65170e2e245c983e9048a204a07ac2cd00ae116422e841301ea2de45b78e1716d903d63488241105a204c410862d164a03d45f0405b88b211741668413050e0a0c1268691101221a443a8639172609045bc405780ae2c6c5e5830f176d015e02b8b1306322ec202bc30b064a2c5a001c6950d26116434885010cc6196c25f86791d150006000830700b6000c02b877702ea0c4c1948bca82eb0c1c38c81bf07f60f4c189832316d9051e1ea861c80af000c02d8001060e059c0ba8057028e06fc22c845d08260fec6d983b507a60b6c5bc80f116c10b6e13e8287046e0a0c12684d105b62d945c38b4d172209141f7822513390b6e336824305b62ddc5a58b6d098a08942ef86ff1b890b6e33680bd0dd61d2416d83ef064703c45aa42db84861a3c0788a25133a18ec2f88b5e828f116422e8413050e0a0c1268307028e0c4c5e583fb170e2db45ea867304820fb40788a2316aa0f6434142d589ce199a0e3c66d17fd06fe189831f1761051e0a3830d062e2eda0a3cbcb06462ec202dc17517d9015e0008065060e316a017c6950d221b82001c001060e2b12000c1750002000c0178bcc800700040ba84f70b66059c5c581711742000c5b88da90d22017427e8cb11b8a346c3b982fd038208fc02b83e71be62fa2017c00102ea13dc2d98167171605c45d0800316e21a4c348802f1682070c02a82fd028e3724275823f09f22faa017c17502ce05c40008ba109ee16cc5c5800302162dc2001c6950d22016463c82410ee613ac0a383cb17d1000627b8da90b6605c40b38283050e000c16d874f1aae0004126802f09e6395c02d8c790d261164348845d166a2dbc02f81bf16f2071c5b6840b00ba198c3b9850716e9071e34a845f08b2114c08f82cd0a1a02741eb84e109ca2dac5b982d516ed06fe5b7845908ba18a41218e17081a05245b681c503462dd202dce5709e602f459a805b16f2090c6e2814916da071419c84cf16e9016e348871916da01746588d1b0ee607041f38df316e900be0b382870506000412684f71b521a4c3488b65005e13445c3805b0eba0bc46e18b9307ce198c283837d171d00be000816716ca00ec0178065067201ea017c0f7171100060b3817109ee000c16d874f1aae000427584f3038e1342000c16702e213dc00185b30d261a44000802f1cae38dc11f8057037e143427cc4070cc506fe6d485b30ee638dc11f8e5708be1a4c22c84530d2211740df86630a0e042c6be41bf87ce0bc40858b3c80af13dc2d98dc902162d1a017c00102ce05c427b80031b520a0c1438057170e0bc41f381bf0682093c01743418d2a0a2414186910a0e155c2da41bf868224ea017c1671bf62d345c3817109ee000c16d874f1aae36a401d8b9309f22e245268ac5067e2e14019802f0e363a845948b8d06b606cc04c405782ce05c427b800305b61d3c6ab803b05060a1c02b824f172619b40e3871f169a06fc5c2833518160ffc07d8b88837f06fc3e88b888e3f01846fd82f500f5071e143828302ce015c12782cd00761a54349845308ba047c1eb84bf170a) (ReplayFast.packedGroup 6 0xa0c127811f09b6013c22c845d02ea0fec18a8b8717aa0bcc1f384090eda0722001c11f09b6013c0b981bf00061a5434983d7097e2f5c1418287178e0c3c05a824f009a052c29f880904862e520a5c2870506093c3488b95048620b4410862d00b5013614482830d222ea45c9814b035614f402681eb17ee07141b287cf0b1e1f120d5c86f04c620220a5cb9317520a24141853b0a7e01340f58bf7038a1eea05acbc7061e114c22e80b50cea19e429f83db10ca2f941dc8bfc816b2f1c18786930d22196432d83e7080208fc18c805b9c92346a02cc4010cb1013e34a8693059a224a013c1bf00b2000428a817f0006016c01380510636013c01584c7066630c43a78d57071236aa027c31b00a213c45c2804f178202d40d5851c816b0c6c02884f10d221d342d98da9029638dc17881c1047e0f9c6f98bbd09ea042c59d404f9c1e36e40e5402780b60164000851502fe000c08f8027170a013c05a8e0f0b661d3419681cb89e6189c0d5cdf50b6e06ac5dd40b597621a4c3488bc105b6101c28687710982198c183823f0299009e02d8003098e0c9c05a81cb004e355c3a7851b064213441828b92804f000c02d80b503960c9c01382eb044a2e441df8b4c844b0c9c26386930d22013c0a6823f01f208945aa84011805009e263802b064e36ac1ad8e0d076a000c02d80b503961a54347811f008602fc16a804f01fa053411f80db026e04bc2c48323179e04040138b2a86471a5422f845908a60b34369809d07fe2f8216ac0bf00861a5422f845908a6047c5c38b93059a027409b80da83970c9c2638283050e18a4277824f0a361d3c3a68d570b66383c5c38b9100de380c1df8b89169a0ffc6c040b5864e131c349868f09ca072c277851b0e9e1d346ab85b31c1a383c1da8625046202d20e5c4e5064e131c34a845f0d261164229868f023e072c16684bf013a13ac28d874f1aae383417583b5046218920e5c327098e1a4c3478b8717aa0c843a78d571c1a03f41da81cb1795016e02c80030d261a3c348811f0cca19b43388bfd09ca187430f83b504621d0c16a805b05b60c9c706870d0b660bac200865d0cb208fc275850d0d322e1a175c0f916c10b6e34a845f08b2114c5e08bb105b30b3404e42d5898e2f1a02dc00300b219943388bfd0d261a3c30f823109ca187405a831b00a21d0c336867309e2199406e86890d22071c5e38b631612100416c865c80b306fc02c82d500b619cc3388bde80b7016c0df805905aa000c11280bf06320b6c17584c501fa2f7a175c31b01fa1b9c0538067167d0b5611283d905a90b6e0df8059044a117c22c845308ba03f40808b2c85ab139c349868f0c4a08c4112c0fd01f22d5a02cc059172902d607c8b4c80b306fc02d83d709ce000c349868f00b2141c20080b507a2072e33b861c816b0f5c27580b503960c6c27a8225185a1d3462980f91665089607c8b5e816b0f5c27584e7008e02fc1e982e9063608943a68c2d17ea16fc05a8e9b165e0dbc5f842258b6636a46e28d9b1c0208fc1be80ed00ce2d0a02cc05b037e0bac1eb80010a2a05fc2898bff063601443488d4f0c4e130c26285b7035616c45f882071cfe01620dfc001164d016e1eb84eb09ce0b2c000851502fe1a5422f84590506114c3488287023e016c5878b1702360274284824f164a2c84336824305b6089458d82d5064606ac51a8b1f037e1d342d981490b32284a191c001041a39fc07d8b0a85ab2c9428a869116461a0c26285df1462207c51c851704161d3c4ad85950e890896000827d050e0b541988b0b07f60f445918237044a36ec10689a080b72f5c000851502fe016c27382cb0d2a117c22c8453023e02745ca833b17fd0c6607e8b8883930f445e9405b87ae0b4c2db81ab03922e1c5e7804f098616e45e8850717aa353c183832f07f6016c1e980f916a907261eb84e705961a5422f845908a6047c04e850903922fdc2dc8d1883930f5c28482d303922fbc5c784c3009e353c197805b05aa072e07c8b5c839316e407e8bdb05aa016607c8b5a809b1a441bd4027804e130c1b14003800605cc0268059064a000c026805903920c640e581ab0cda13bc02c8e0f0b661d340df8322839719b402c85b7067a14741838327178e0fec07981ca867b1d342d98e0f06310726026800300b22e540e4833b809e0cb4313432381e62dca0e4c66d09de16dc0d58323171a2d945c784c30676146c3a68da90eba072219dc31b039307245c343238b6e06ac33684ef009e37242d9874d01e62dd45b98df5063607245b641ab8d2a1a3c0d541c98d2a1a44751405b97962edc5ee850907ad01660b98001163a2c3c586866d00b6016416d8b210a122c5c3b781c9062e2c6a02ccde50b661d34375874900b2090c33684f30002189c28b83070926131c262863b16262c8c1f683fb07a22c6a16dc6950d1e16dc2dc8b1f035706ac4c7405b9bca16cc3a684f300021a543498691023e0f5c58984c70666145c58b85b7059a12fc2708b1f0b7216ac590404d800605cc1438283049a00043498691009a016c58e8b0f161a2c9427980bd0a1a16cc1eb86630cb61d3458983fd0cca367c58d405b8632016c28682da80b7013c16686950d261a4408f83d7097e1304272805b064a0cec33183fd06450cee5bc8bfb0ce2371a191c4f3009e1a4c22c869108ba))))) (q (q (q (ReplayFast.packedGroup 6 0x71639383b903890c9601083250f950d8e1b18eba864b07ac12f8991104d0086156848108d20dfa007c2ad09020f3c1eb800f194e36542c8828f0e4e1fc2007c021001e0f64192887c87b30a8c36582cd0aea0df21ebc3d706c70ee41b143cf879e0f5c1b1884711710f5e1568481194e36542cc829311490f3e7a7860d0db20712187c3cf11d21a3c18788b508ca3aec39b878707ae0a3c14887f70f5a097c41087010f9232f444f43d7879e23a418788b508ca1a3c15684811b2a07ec0ff837b04be1f243d6870110410f3e156848103d611a41498d9503f607fc3e487ad04be2644410430f861e0dea0dfc427082a06fa187c0d7061d0f2e3268e4a859b10dc166437b86f6215c13287f686f709ac13487d685e707ac6c142db8902358212ecc690d6a33da0d5c41504ba06aa167c481059d0b2e367869e855f11b41d380cb19dd07ae0f581ca803b0084007801d054a11ec7a887271272036c15741eb859607aa023c437008d051e0a38232859f11fc45542cb859e0b2c60b837b05b6154c2bb83cf05e611a41e5869e879f0ccc3bc8787079e0e4445543cf8b1a120435b82ad06750f2e14982990f390dee0e5833306f50efe15582c0877739ac67f43b9859e0b2c23c809706e50e2e23a84bc86ff0a4c6ca437d87460e7c435437187462a0a168c0d705a107c615f81f086cb14f403d436388d2119c443433d87221f92199c1eb08f20cca19dc391108107ae1cd81ea86671a443bf432f8ae6379a196c2a30aea1a9a191c2a319810b6e23b82da83970c8c0e543278c5231ea192c0db0de10c8e132884c85a30b2c168847518ed0c8616582d1119d0c661528108862b11dc490430f85960b4430c847307c50c26347847b1a750c1629d867e85e70e4445242f1855a3092175c84d08f20e6c41c42db859e0b2c72642d59c760f0a166c60b05960b443c2425d859a0b2c18442259a4a217a0f5c39110f1072e04387ee8393109c21788b4838b071443c8399113107161c3838f110906fe16582cd068610bc45a853911660e3c44641ab884e21920bac5470a9607ba0b2c4a3095a161209cc243038a052205cc2990ab211a434f4071806a38e202dc67317d9015e217831c80a316ec70a402f838200ba026c0fd17c9011e29c8efa8057042c5a4402580ba353a001c6930d22143402b4001800600ac1838d6d00560094001816900022c5c1968bcc8057047c001802b09ca06ac0128165173202e40df402b837e000c0b281690002047c028804700b614440d583d7098201c402685c50a321d3c6ab802b01e62daa038c0710a2232a428880711c79016e023855300a206fc012800302ca05a45e68b9907161d3c6ab80fd01f22f2c5aa805b176200ae015871a80b7117c22983d3192604041bb4047837e0094001828908be047c02d82cb008e139c1eb81ab02b203cc5b680fd01f22f2c5aa83d3017e04046c384a11831016e0ba8051037e000c0b2805b09c204e409b8bbb17462fc41c5874f1aae02d41df80f3076a2d6c6e98b7280b705d402881bf004a000c0b286950d1e047c0d58b9917a62ec42e58c2d005630bc3a78b2b1aae368c1ad805b179d06ae34a8693059a25ba0bac025000605a434a8693023e2f345f382cd0a2206aa028c1bf004a000c0b2816900021a54349811f09d60f5c0ba8051179a2f9c16681ab89c212fa028c00302d2059401281bf09d60f5c000811f02ea07240d586950d2613bc02884e1097e0b345eb40519a322fc4338851d0e9e355c70180f317b601445b941c9804a000c0b2869508be1164229811f0392172c2778b9917522e8c16684e101390726012800302ca05a43498ba1179a2f9c2e182cd09c23a545f4417582ea17242e28ba082eb117c229855306e213ac34a869303560d740ba8edb097e0b341a3886083572ee45d884ef178203cc5b58407036505d622f84530aa60dc42758491092e00ac1ae8dab0e221c4c6ab87570ec61d3c2ae81c909de147433281ab17a62fec0ba867307fa2f7a0d5c5f30bea06aa0e4cbcd00e203f40798bd919522dc20d5c4990922114c348845d0bf627244df89b30cca18ac1ed843102ea19c45f54051880206ca012c001164e0094001816917d9009600181650d2a1a4c18d80250596139c1eb8dbd0a1e01440e3851d0b961d6a028c003004a1a5434984e7059636f418d84f100a21d346d48dc306fa0dfc0798b4302162dd2012c1ab063613c402880030d120724015842b004a2c1c5ef80f901e62ddc0f586650cda2fec2008174804b000c0e58231085600ac18d84f100a21a2407c80f316ae2c145a5802516c219b40f5c33318621d3c3a68d571b5202d47508e9708d60e9c1e283510906112a0e5c4e50d261a3c30f86250cca0ed41998d51016907260d58bbf01fa03e40798bb716a62dac1ea86e483671a4c348850f0496198a0d5c31b09e201440018165035630b43a68da91d2e370c1f386950d2203e40798b5316d60eec03680bf01da042c3508157167616d41c18bbc83570c6c028802b079e06aa0bac6930d2205d20d5c4f1185905d6287865882971a4c3488afe816b131c1938e0c80b706cc2c4404d81722e82013c6930d22196432d83e7047e016a001c02717da06fc0008283050e05cc00185290a0214ac27f824f009a1dec4ff825f1489013e4cb89e7134a0974522404d850e) (q (ReplayFast.packedGroup 6 0xc0a5809d16f62f9429a868709c609045f68255178d00b60138bff172a1a5434884fd005a1bb46588c7903822dec0338b49039a11bc5fc402d972a13f40138bff00022e040128b2700521a4c348871501fa2f940168bfd18fe1b742d98cb118f22dec03384011692198c0e6850717f100b634786910cee1bf40d6802f076a2f1c05a8bec804f2e5402480011702009459380291b921ba437686df0e3a31fc5fe802d00ce01bc5a48bd7004e3802016c025164e00ae0798b7a804f2c9c3ba80f5035a2f92012c28908b20a0c143845d004a2eb4013805f00c601940308b4903d22e545eb8b7b049a070c12080fb17fe104c1f78954804f0a0c143802b004e00f401680590cf205bc12740598056009c01e802d02de1a4c1418691050e093c126850100b102f6000869304fa1a3c14380bc807b00045c086930d1e087c1118bfd0cf6161a016c0270056000413e86930d1e0a1c016803d017b135c0a38586807b00bc5ff800104fa0a1c5fe823502de2e543358243134500be34986910df500b6013802b000209f4143867b046a003c33c8bff0d2a0a1c22e816f19be3a445ca4027801e00ac0008b81004a2eb4349827d0d220a1c5f6802d0e322f5c038802f017a199433b8c5f046a2f1c2e58313004e00f44dc87d9172a1b242ee8663043638b205ec02b005a01c401780010d2609f43478691050e196c05e84a315da03de6ec83d5046501c60008b810d1e087c111822117fa2d8c33b8c12805f2fb4015802d0e322f5c2788001170213240128bad0d1e00bc05e8db3178e00d4186812d0dc61b7c38a874f00e236ac28c8d6f076a0d6c2db8deb17e502f65f6802b005a1c645eb800104fa0a1c5fe82350ce20c4c4dd402f801e2fb4015802d0e322f5c0008b81004a2eb413e82870cca19dc62f8235178e172c189803d13721f642ee8e711c5900b65f6802b00022e040128283050e2ffc0e3802d0cfe36cc5e3802f017a094407b8c5f17ae144418140f780022e0410f822116c600e41ea8dd2817b36cc5e3800117022eb4144869304fa1a3c07b8b6300720f5405e821f0c4a036c26e80bf17e606dc5bd8199048a099448640bd800202f45c040f780022e0411080bd98be00c66b68bd6805f0004012817a805b0004012817b001e2fb40e38025175a1a4c6b68bd7005a172c1898971152629140fb85dd0bb6248c2b88e94805b003c5f68001175a09f434982870b960c4c5498a450bba176c0a789971bda08d2015c02b172a35b4007812117ca00045c08025175a09f434a82890d261164348845d17ae00b401780310812143c6cb824b097e05bc332868709ba138c5f68bf3036e2f1c0cc8c5f121e096448b403197ca2f5c016802f03662ffc33783e915222a32017cbe501ee2dea016c00f02421a54349831706162fb45e3850509b212fa015cbe5004a00ac5bd802d17ae0c441f5402d801e2dec1208283050e050c12686950d2600bc0a5850d006200b429a8805097d00c60a1800102f500be0a1800108b211742068dcd02f500ae0a18be5000200945d68283050e00bc375874900561dc45ff824f0cde13ec121817b001e1a543498dcd0a060f9c31d85df17fa135c25f881d0ffe14ec1028818805700945d68be5005e1bb438e8bd7017a00c45fc83111bba00aa07dc0010d261a444a7870b005a1bea05ec14317ca1164141828708ba093c2048dfb01f62d8a018c143068100be0178bd709fa0bf4015402f8ee22ffc27d8243027205240178bf8804b00045c08283050e06fc0bb8bed099200c45ff81c709de146c3a685b302d62e541278025048637945eb89ff16f61f443424031806205ac5ca403180022e0426484f3004e2f94339851b0e9e1d3436f85b3006202f45b18b7b017e01843b886e717ad009e0008b8109921a4c348871917ae01740cb8bf90a0e009c332814d1b8e08fc0d08b7a837f05ac0bb8b9500022e0413e8283050e2fb41898329063e2f5c5f28bc70e3236cc5ff867f038e093c5fe82350486088c4d141ab82120f741ef804109c60d9c1724047850a09ec119401d803a0d841ae8c3a803b30fc1af8cfa801f072c0078415003a0e2c023401d801e105400e81ab0392035c19041ab801e184c023c1bf0355007619d82650679003e0078665003a0dec131829d1006084c0238235000207141758d3a808f003c332837b003a098c4018213008e216c18481c58cca12c425d82f3056e122c32c810f04a1011e2f6800f0cca0dec00e82631006084c14e84a909761a5c234861d01ae0bcc11981c5025e1ce466a879c803b09ac007c33b001e011c0f58333003a0e8c4724047801e011c0f5c2f311d9011e19988f308d20a4c02381c50e6e1d0439486d5044a097c16087cf105a099415387fd05a2084c0a788bd1d7a11146c480dd118e18a469c41c5859e123a023c1eb03f607fc3e787b31322097c416400f861e0ab4240800f038a07fc14880211b2a11941d1839f008e007445982cd06f9011e46f88b9008e21c20e2c3250f6200840e28794864b00741d187aa803b0a94355801c838b0ab42348c250c52097c3cc8265029e0ad46c48796801f003c10281fb038a0d8c39c8d27064a1f2c3e2846905263d4c34f85ed0aa6099476587b4864b07ac4c887391a4e097c413881b08d20a4c7a9869f0bda154c1328ecb0fa5003e187800f064a) (ReplayFast.packedGroup 6 0x134c62e400d823e0034105830d0119003600680150036097400f87ff1052208c3db88191a4a1c0c40a878705b5007e00d808d04be006c1d1884e801b00341508286802b003415b801f097212cc00d82a1014a16b40908125172a2fe402a80150216093200ac015039a00aa02ac003060e0c4c0908b95047e0494332853f049a042c5f68015099201540a640a58d220ae46a0401f8542350200dc20d001900565a48d40801b00344248317001b003413683910f790036136829504ba1ebc0fa82ab05821c0c37b826d041e061405281cb066609b40fa800d0246005400d8391114e1a4415f836b02ee007c194433391de360c34d88a083970aac16087030f0e120465e86b70b1a072c45040a5802a006c05241cb85821c0c3c38c9b0e0a349c23483030042072c33485530ba614ec29e839f10d909b612e88d10f7e1e944488d2f11ae0afc0fa800d0246005400d826d0d2212340bb80a5022e007c19482650fd50ca623483910f7a1f8444d82ab0bea2baa00fc015003e0512192c475009a3292190c0a30142008c0a58608807714ec105817f007605ea18fc4730c161a942b685610d5219f413c8521075600ba18dc2a50d4d0c460fb8310837f1a4c0df41c3882e070a0d3c001034d09ee239827a8443122c110421b8016086a07bc28101ed02061b48080863315ac3c0431380022e020aeca4d02b9051e15a814686230aac72740f7851203da187c48903d61b02175c18715690b2e3478a8e857b0af4145425d8d1e09741518d41056e2b34186872704b90a561c8879e84db0bac46b425d852a0c4425c84b3024209b415282490576044435582cb0b6a1e4c107825c852b0c4c18c8311065e005400d80a5052207fc25c84b30242083c2d78d83061e0a543e68d230f790c664248317872220f2189c2bb04d90c46188839b010e1fac1328848862320d413682b704be202a187c1fb04b90c361d1839111290c2e23481ca8613355467a430388d23d4a17fc42f1ced0bf621281c485e711a424742eb8722229a172c42703890b2e35582ca85a311a457542878d220afc6a04105820a0a2a08fc11f127e0484091812505a20b94429882f0a7a098c3ff8287181a042c6eb42e585a2047c49f826b10da14f446e839311350b465bf800d002a1d92167c47b06310b2e165884f04061e6a166c5bb0d6d0b2e0ff82050f510a563d488e1112a34bc3e14287909e1ee40fe84b90966005400d80a50b5e20f404f89da823f04840068015023e156c49f4283830604046cc427d8a7e1a0a13dc60b194909de244890a84db1a3c1528d4084b3158412c86c3089a115c6ac827b0aa1096613b82811ab211442a841b18ca606c212ac5031c65074e0a78d88816f074c60080b6849707bc50380fc848b15fc37a424394260e445144241883a123a112c47d038908861d880e30819086e00c8013001d07ae329864f005d072e1498cd3058106c624486be834f069c0d8828a83931aa422686c11a8203aa0e3c06b05fd0716232848e83870e9c23e83f2837f0a1c347827d000208cc31241b38cbe1bbc32c404180822c0417484e30d5902062a4808106b1003e0078c18835b003c5d541a1801e3c6a0ccc00f15ad065e0078aee82ef003c57a416f801e3b320b6c00f09d9052e00789568293003c14a4147801e261a0a1c00f083d04e60078cdc81fb003c49b40fb801e312a07bc00f1c5103d60078e6e81e7003c63e40eb801e18f205fc00f1ce102f60078dec816b003c6d0409d801e3afa038c00f1da1019e0078e8280c7003c2fe4061801e39ea02dc00f1d1901660078e78809b003c6b34049801e372a01ec00f1b7900c60078602805f003c25f4023801e008a016c4890c8a1afa015c7c704d61ee2014c46909023094247826d186d009e2348481059500962368cee800700945938027005a00bc5f6800300522f5c3b8802a805300045c084c900520c6c6ef80fd0e9e2f9436f8048800700045c0802f17da1324013802d000600945938bff09de00c46b68bd70636377c07980f90e9a2dec5b18da9017e0ef474b4031805e0004012817c805f0094593804d004e00c45ff8679005d00c600780011702009459380290d2a0a1c22e80310cf62ff463f86dd0b66383c5ca812119bd00c6007803d004e00b401280010d2a1a4c13e8287017a08d44dd89a30fe6090c1228b9516f6141418184bf17ae136407a402d8cca00b40178bff0cd619bc5fe80bd17c900b633280010d2609f43478691050e2fb402d8671038e2f945fe865b0dfa128c07b4027804e00c40078027024200940008b810d2a0a24349827d050e00b45f68505097e135c26c84d5189a05b45fe80f517e62eb40db82230332240a016c025164e00b4015404980e204b2016c4f100022e042648025164e0c6c01380290496071c6ef80fd01f21d3c3a68be516c61b7c6d48c7f1d2e2ff41f383d50871009e11f800117020094593802905061a441438b95049e09343b88bd71b8a1ba436f8c7f01fa2ff45f28071080204b46fe84c917d9000e0008b81004a2c9c01482830d220a1c001823f004e00b45ca824d01d601bc5eb8dc50dd21b7c63f80fd17fa2f946fe807107422fb2016c459050601a4790402785060a1c127806d04a1000e0128b27000601b40154003801e012400a869508be11642298b95004e2ffc0168bd700de))) (q (ReplayFast.packedGroup 6 0x71419d84690592120424787390e4a0a1c163868d00a609bc0138273184a329c24f849b0042097c31d87690ed61d543ac85bd08d2123c3a086d50936125424e8d25062e166c1c4855e838b071413d8842838b1a3423481c509020b241638053091e09bc39c8d270d3a17b413d839b106e25dc1cf883084f711a416482c70d1a1204029826f091e1ce4693869d04e6309424f849b092a099418e825f0ece17ea0e2c68d090207141cd887e838b11a416482c700a609bc1cf886704f622b40e280c9108a1bc418b87a284f70b7419440ef815a03bc4628045073621fc1d1832f118103be077885904ca1fe4135825f11ce0c3c41240ef801a011424080ef019209ec0e282d5005a09941c887e284f7011413d839b106d09ee022832f04f503be022831f01de09ee1d1885081df0c7c167847b0d1e0114006827b091603bc1d484610102379a077c6f1055a0b3c23d868f09021a3416182c9058e0cf424780530e721d0439286d5058a0c6c2f683c101de22c2162c2c3058a0dbc1b48bb307ee2eba13dc00d008a120434682c305920b14163827b064201040298bb3175e2d441ff80f116d109ee13d830c863f0034022831f06760cbc18682ad059e11ec34784810d1a0b0c16482c5058e0c840208053194e2ecc5d7826f0b1a10fc1fb8d95066e02040fa85d6867b119416a431f890239a4197832100820ca216ac3911115071616182c908ca0b540e2402d875211d418f861903aa035c633870f07c50036056800d005a0cf4473824911d506c62d081b0869712241d482bf00b23b1408b83418d76104c21884ce867b02b4006802d067a09ac42c433d84d6092442e431f88f60ea430c80d7052b10c41ef402d805a230c4228295115a099c3f481eb04c62042016c02d11d6217414a826711761fec0f5825f105500b6016833b04d60c7c12f881f064f0afc32b8c2684ef21dc445897710c500b6466884b010e099c3f6400d815a00b4193800d03e22312006c33d001a07c4100c391111d003644088bf010e1fb4322848908f21a447628201115e0ea413b843308123a1c23080e70a1204841aa800c867b07c41cd88be866b0ec407180cd1c4d0c9e19a88d8805b00b46f38249111215cc47183a311b100b6016824911b20e64471402d86b639a402a8041064e22fc01688d8864f0e541c3888f005a21cc21a8e74805b1684016432188ca119c43d431788d21a2c16482c703fe014c1398d94840311b418b40ad815a0114100832106750c2623483090e790c8606e80df07360c9c234832110f622dc19e832f11610cf61c9888a8643037c1904335872222a2190c321067a09943fc432788fa0cd4193433d83d61cfc4124335873e0cd40f5880d100e0f84186433584ca0b0c16482c70fbe1f6c16e833d00a60cd45d9433d85862ed419ac43706190ca616182c9058e2f145e18052864f203c15b82650fce11f416482c5091e1cdc3948327154508060568045058a0b2423e83f30da21cec24784690402216416282c908fa0fcc368873b091e11a4194884308fa0b1416483f30da21e2c42e8cb3100207ac3ea8e6904d22152199c3a30722225a194c24910b1080602282c5059211f41f986d10e76123c2348467015a0804190839111450c8615289390619080643d88b7054a1aac1d188b081df08043d040ad815a0116043884b04ca1fb2020c2a508f60104167804518660ba426f831a815b0c8424283b507ce0b0c1628465065202b45d98baf08720ce40778b10815b0c841948465090a0ed41f382c5066610e45e480ad01de2c62199c3210652119424282c5066603be24782c305920b1439b87390e521c941f980ef07850cce1998bc9067e2c52199c331066a2c62056c065015a1042194c465090a1a3416482c700a50c86194832106650cee1c8883e864311b418b82c305920c841e187250e72089404387ec864311b418b82c9058a0c843f6847d06750c86043847d038a0b24162832086670b2416282c711a623c423e81c50e6e1c8439483f307e20374314836b1d8a026c2c6838511450ca616182c9058a0ca423e846506660f0c19dc1c506431cdc394832086671c946d6432984922362143c2c305920a1a192c353003d0c8607883f2863f09943fa431785860b246bd85f91b6d0b8e1718cfc861f084c222430d84d6097c13287f503d6207a16cc5ed0d3e154c71142cd9a3a007a14ac2c3059217cc2368db71d590a1e2f9846d078109b62458cc484bb04042b180da849b02d408b4247885e297a11fce3f047507ae63380d704260a7433082330002326403f81e701fa03420f3c2130cc2173400d41cd88ea00ac1f141cb8a720d32012c4271af600943c184470e6a0b920ccc25b04be26ba0b7c207181900d60f3807d0695005601a801482db339c1238ca0829b1c0c3c382ad09020b34185400d801a0c920a5c00d06410526006831e828f00341874143801a07aa09cc00d0331049600688d4824700340b74121801a05b208fc00d05b103f6006814a81eb00340a440f3801a051a075c00d028502fe0068138816b003407e40a5801a03d204ec00d01e501c600680ea80cf003405f4063801a02d2030c00d0139016e006807080b300340334055801a018a026c00d00c100c6006805a805f003402c402b801a0132011c00d0061007e006802e8037003401140159d4a) (q (ReplayFast.packedGroup 6 0xb7c31483cf019e105421f8ca70b1a0c6406d83b108260bd4198826c81b70694240848f0e6e1e1c37880970542036c12e804303ea06f42a9857703360dec1dc839306d1033e3d38221019d0b7e612822387220e82067c58b0de2025c15080db04ba010c0fa81bd0446154c2bb819a809f00e41ca86f10052190c04b84790542013c21a800305be033c0888115030e0a2c0608301877a036a067c435082a122c08b82a7034a309431480cf08250b7e22d83b11b0e0dca067c013060235dc25784a30c4a19fa027c039072a1bc40148643012e122c15080cf022204540c382df01b6010c02781bc85bf1bc404b848b05420304145804f000206f208ac01314560eda067c6f10026025c23c848b0542045c140804f037a1bd41ff804302e2192406d83b1080e102c13d83010a6a0b7c1a6404f8afa15ac13d840d075e1894340403980520e5432186f1091603a4071810d0216036c6c3804f082a033c3788039012e0dd44c685530aee066c1bd83a306d1033e24583950c8600a4074810d02161bc407180db1b0e013c20a80dd086a1bc406d80391b0e032404b8375131a15dc24081a5091e1cec3a086db0daa0f741f5404f8de2010c01c8097019e162c11183bd075a04541a2804e875b357c0bc81f5041a0dd42a9819a84472b6c1bd8d11044633420cdc2ad07ba0c2c384835f075a1cd40cd40cf812e11e406784050c7e1924203826c819f025c23c80cf1c3a0dca067c6f1002611e420184070d02033c18084af09461892067c6f10bca025c23c82f5019e0de42f1857d003d033e04b82a108be0a2c0678374834b11a423283ac819f069405b4029872a190c378809708f2122c1d480d5019e10040908415086610c41ea83d3000611841aa802b081218a41fe83f3054e0ab41598117016a25a44b589430bea00a21f9c3f308d20e7c1c88a888813122c23c8407012e104c17d806b022e09fc1e7826d803e15f41ba4121891611e41d48407012e035437880cf0802190c15086bb04da143409084091bb2232c2be84e50f4e02d450d44098a1a25dc180806b0f4e0e7c02744079d0e0c62090c3a9024209ec1708d068803039c0858059009232521ffc48b044210346c38f1e80471b6434786f108f2122c1d480d507aa11841aa835300b200ac01182fb04d90fee21883f7873e0e441cd8a8087e70ea4245826d082610543148c24872b0e541b143f198ca09944df43ed812601621f5c0ff00ea2694523802514810fa622e877d00050f7e1cf8a3c87bb0ab435982c1051e27541c789e2877b061c10383bc871712041c8838a87b700e416743d985f6056428943d780260ede1db80da879f0ebc2f5439587220e521e0c26513790ef615088da8773297c3c789ea875b0e4456443ab885e109c579436188ca0d821d0c42f084e2b1a1ccc26513ad0e56132839b13790e2e1cd82e515290e1e4f5870112c50e165298a4b1af6269a1bfcad906be10bc73b8a0d070e285a1bec39107360d7454a842506390dee4d789ab188e26521b7cad906f60dbc213839b15550dee12f8a3a86df0aa41b7825f12bd0dbe14981fb1b2a11fc1cd8aa086d3096c121436387220e6c524436188ce2aaa1afc39115c90d761c8839b15390d061c889d285ab0e444eb40138026001c06d42c782463d140c482ca80c301842ec406d80da07a2061c2c7020a0b5419780c2850f0eb4143433d854a1a3c64c813f0426056e0c6815b001d0cee2bd8569003d030e061808c866f2acc21d8cf2808f04bc10986ef008e17342118189019a006a199c4a7096900360068e14800b05c4002432b8542025c378828b065606f2006c757001a1cca194c00d0e8d0c8600686c685d7062407e42d384d62ab20e5c2dd086e072a082c105058f29b4043826513b10b0e2bb80970d79041616184690642030c1c8839b073e041454b8a85041224b40ff8eb715aa120415686b318860c2c38485ed0aa61cd4194420984120baa082c39f07360e4414984690d160b4c0c981ff12fe2a5c54282ab1a4a0614575830b0e061c1438485ed0aa6349c39a8329089209d410882c708f21a4415f833315860b7435e8d1d16fa0412199cead1af62b444e680a50a723cca194c2f305ca10547118ac285a70e7c1cd839108d224b44bf8a97150a34942bb80970de21c1438486bd06ea0324392873515860b4c21382e5088e0f0a190c39114b1092e104818705420aec3e0892f085201840f7824b019a2bdc10a845d15f90c7e441829d0426336c0ad821b02460c5e05a836c861b17b476542d9812e3aa216ac39107362a5a164c2dd087a33320d9c92f0365030e1c880c2858f120456a42c585b21a72161c39115a5030e1d18ace80db030c03642958d9e1cf2076ccb71aaa0bf2036c06d01d909160c3820704890a1e0678182829b053435942838c2625da0e4c52f0bb901c634789211cbe0a7c306844f089a15b42b081c900e209fc2f586bf0b4201320a4c6a5086605242b6856104f7192431f801e84ef063407e42598426184c66342018b3a0962022cec5075212341a0836a801b003402241c58916016408b40ad8122025400d400d815a003420e8200815b003420a842d084e10bc05640ef85ee09b2056c2d507220ea4199889d10c60e6c43b827705ba0a0c2ff860f1cea0c92006c0ad001a01140e280ee84df11d41d48294838b) (ReplayFast.packedGroup 6 0xcd40088489012e220c20080db009215dc7a0405f999e104a024c2bf0d22360c3958d850c9e194c74f802903160caa015c263033100a62be856b003d00761aa802a802f1bc4066888305420122008c2a1091600a419a801d012e1bc442388830802023c0088117050232540918059002e019417d82f7025e10fc1ad8193037a15dc2be8cd7044615046688cfd077604aa02cc57f0db21b340de4017803a1bc401480970022122c19a88830802045c1408c950246023c42382a1025e122c08b8281037a15f42b5801700e601dc7408d5d191d005e0ac8017191e0ebc2f08412802300a400e8883066a122c1508111002201260358059009224ba008c029066a00744418111011e122c04b840101b6211c37882a1002203bc0248063036a373c0fa85770446039a008c029025e00a419a801d1106122c04b8401054200441d782170826178411a40118916007401488471106025c19a8401011e017c03480890022036c23c81e701c6196c280817c81cf0e8c1c88ae315c2008452e40e38826116c1bb85770afa15ac2d880170a56144a044c6f1012e11e4001843f0112102a067c35306f1023e00e86f10052025c047848b066a220c20081170502325409182a101b6033c210812f037a15dc2b585b104f6005c29483d8811f00a400e8421066a122c0888059011d02ce30686d880b3220c378809708f20a84035812300920d5403181bd0afa15ac00f82f500060162047c029066a007444181110842122c04b840101b61bc415080b3011e01246e7857d0ad609ec00f8c7b07d214a414585e50cfd02ce42386f1012e0a8409e8227034e3c0413d840f082610d479a408f80520cd400e88830842122c04b840101b601a402f80111d9205f42d885350a520c64779408988b601661b98eab06ed007602c801d020e0e8c1c8839b06462a6a02cc0b30242066c059802900b200740838101066a023c049801b01ce2b6424580db021a01ac207840b1c3e18a41d2808901c629ac52a8a6314fe109c23f83510d162f8c029410d816600a402c801d020e040419a808f0126006c073848b01b61e9c1fb82f7081e18a4044810c81cf18347938cb4803b02cc00e80e7059e04820d2c26b157d039e059801d01ce10fc0148335034a06b4090421d8be60f120d6c1110d1e010462b80ef0456181430b81ad00be01ac2958346834b122c02c8029066a034c06d801d01661e9c10e848b00b2045c14080b300520cd41508c570d9a06f42ba813b874603d61c8839b1535039e02c8029066a007405980e7022203d4090c39107360d8c1ae803907420c7454f40f58d1e010462b80ef0456181430b806b00be06b4207850106920fda073c48b00b200a419a80d301b6007405987a7049a122c02c8117050200a419a80b30542010462b86cd0c0a06f42ba833b06e20bd42958342803b066c150801d0212114c2278029016601642458e89081a18a407a81c1049600e41c580e70e6e0ab41588787070e350c4f740f5807202260d280e6803b066c24580590052108400e8111024201ac207840b0c92117404482851dfe06b2044c02900b23d4400e8111024201ac20782a100c606f407a8088824300a419a80d3003a0444245805901b63d44150804900c6373c0da80890ba203d4342408981123cdc1fb4089854218441158f010b01018e0008634803b00a406980590916045c1408335019e022409c80b305d20a9c7a88421003a0434240838b01ce1cdc3148787081e1adc17d82f70b1a005c1b880630aa1043624580db01c6097200ec48b022e0a9c22d801d08160bdc1b8401d8916116c736840b0c5203d417b80e701c6295466c801c81cf12046c7838a81130224736835704f5033e13f8efe80b302cc0148335054203a4073810d0216033c09080ef04da04242288059043a04ec1508187049608840de426d866a039c08680cf01de042c07482a101a6012402c845f05163d14103821d843a0b7a090c19b024108866f5823882430a84067826d021200a419a80e7021a042c077812101d202cc110824d843a0dbc1d58a63049a25b210ec21d06c509b6014833501ce043408580cf01de048407480dd01660a8406480d30092016422f828b1e8a081c13682df86de29f413189f484db0e2c39d86db043a2b6c6208c6f014e03fa10ec37d06fd0696156821c82430a8401480cf066a039c086810b01de048408480e9016608840d2836f04bb29ac531896d084e093604f8c6e84430cd40678451077a01620d2c1a506c50876159894c834b0e2c39b87870902364c31483f70a7e1a1202cc0e700b20124044412188420cd407380cf01d20a8406981230092022422f835705161794090827b0a6a1a1a090ce1d0d0606946bb40ef859e034c62b804904560b2a067c08f07d902ce014804f866a11d406a80d718ce023c02c801b07f60ea407780b2805300a4090804f0c86033c1c883988243013c014812108620e7c1c88a8a834b149c299801e833710d41fb40f181e23222071c48b0036036c1b787a700d6387a06dc2bb0499033e4d88a6b14fe0096065802481830a8407180e7021a042c02c821d0092023c3c6404f805200e61cd8391154100a61ca86f1012e0a8432180290072013c0678111022a061c06d80c10516000410381b481b70c0437840cf8b16025c24587a7022e09fc14082a7034a)))) (q (q (ReplayFast.packedGroup 6 0x3bc492412180a60ab4240839b008206e462b80550e4e14840d3822d083a365409081f502ae1aba0dcc2d3083a0bc431681aa80a71204346839b008206e47a880c3083a088439b87870e5232cc4f48a5103fa18b466486b1149609cc1d3805315460e0452441b98082030c11087390e4a01041cd80c302d239a462b8a4b0bda2adc4d341698736056e4d3826914a1018e1cd8041037205a45588ac104421ce43a08d270daa0c0c12f85ed141e0adc1198abf04960a7410981d319b6077c11a892900c603bc0ad897c84970e6c122c265139108ce1848ead139207ac555416983720e6c020816904660a74061841d04420bc439c87410c721c9469386d5048a28346748aa9007606d449380ef12f509161788629055a12041cd829300420c0c09981f50bda154c1208cb90241090614e82b7042630a40e98cdb03be08d407e8063031a34940ff88f884670ab42db839b045a107411082f1194e1ce43a086330c6e18e469386d504ca271c3ee8999060604cc2658545064200ec3a9894501de157a116c041018505a6156822d083a08841788ca70e7218a431686390b1a349c55e8a0b04ca00841818133056e27140fa85ed0aa60a7410985d502d208d2116caaf00ae2ab20dcc39b14aa06e414e839b0082030c20e82210e6e1ce43c387251a4e32cc4198a5313d2084c15b81eb149606d448c82991856009c2f684cb0bde155466d82350192018c0ef81c302b625820e1c41d074e088439c872507861cec36d87370e521e1c6758cbd0c5218dc63d832901ba1c740e18e9d01fd06e61cd8041018608b44d382210e6e1e1c65989e904421ce4693838514a6107414b82210e72349c34e85ed00762584675862903720f7a116c39b134e0e6c02080c3045729441848a52844f10bc14a40099b06167475b872b057e1a442f085e9065a0a2c0c88ee1001108963068e5f0ada158402d830483a70a6c15b821319b6077c11a8f011dfe018c02d81d281eb03bc07a422381fa036a110c47d0481041e20e847d091e1d0436a822104d63494083422184ca09ac0238d2513c900be151802e81270afc036836a805f084c780802e801329341b540078012001c04980428407098c4f541fd8426179a017c2130572331c017865502ae36220dac213025e08cc25b8cc68313084c15b82cb03120a6c78081b483cf0e3c50b414f8c1a053c65a41d385d630a20b4c1691b11053e64c854b1ae22a620a5c2130cc203f475e403b8416053c01d814b181a09dc3a54141877a052c0a041bd8c721cb20dcc43704f904c60dd81b9050a062409880fd04a106d63068eff03be016c07e8c7a835b18bc31689f083370e8c121404187360d8c020819a824304846ca419b84be06b2090c25f03690106020819b024106d60ff8910835b0e4450241ab84ca27120d3c291051e24120cdc0e90795066610585a31315064e15a8dbe8257168c095415f82be07b20b2c47b1bce059408a416f94c2009452b412b8a46176a06ac45b025501ae03580d480c708b40314159882e08920a4c6970209051e20c82ae828700440614141830e05ba09ec2b503a504ae22881aa82530a242a1404180820fda047c201053e0454017844f0d4e15b402681431e7901061cd8041011e10d41b1839112e62a7c15581fb08d2349409d8aeb0e0614e40f885ed0f0e2a841cb8c9a8083048421a813b02920102090c39b011f0d8c1c8808e808314e402a80411ce5045614f802f0d51044623384651549043612f895c81eb097c48a40ef855607dc30a40e7853e185c35340e384d6249206ac0d512ce080c47b40d583fa07e448f40c1949e080c48c408f84d62a72042c26b15c901ae10281fb03fe23f2021c123059d00fe0a08043007e0b3a01bc03707b501a62338465154d00662268df8801700640058a2b0389017e1c8839f147d01661c883a314b9013e308852d0d0d01262f98aea808b347c692403583f60efa016c3a908663a22015c4c305dd00a660f80a71881005e34881870579004600b81f10021008e1d1839f150d005e0088029002e1a4424483a9005a008c64886c50055008e0118691091211ec1d48461005a0a841678049057e12240858085006a01141ac86c51c323c0200bc029002e1c9c09d86f1048a0454024c7a70055005e0088029002e0e8c39380f4806b15345164017866a0afc23d84890542025c378857f0db2220c20080590c2e0dac0c580170286017a014c2a10022122401482bf00921a441d4847508c2035401a804f010a0d2c1ac8657094a3c046ec8e1904de3882027c36b01821caa01ac011005201243488489075211d423080d506aa0d2c32b802b806a00ac07189f08093211c0274029844600a201ac02b006900a603480e7005100d61358048805300440158489054200a4035820d04d6012436286570f4e03a401a404984ca268a014c0291b0a09ac04740358df2094c1428035037500a639586530c9e361415f86910092061c01440e78022011c03480e7049609ac07782ab03f6041c23482931b2a11fc12f8a14820f097c51b40ef84be256a073c011008e0afc3488d830e56193c3298129050a00a4135835c811f282c1ce8a30808f0a84023402980520caa034c01100d2023c0158d8501c709a44ca408f935e29ec0128a6681130e8c1cd8a4e80d301a41b1406b857e15942b8814680d3) (q (ReplayFast.packedGroup 6 0x12601a800d04d6014c02480ef0e121cd4034846507222b1a034c39107420e8c75d8adf00122b9a029c1d518ce154c045831100930e444994035801a00d40a1847d002207ec155805308d20a4c1d18d9507220e6c3a8841b15660f341618a9c806b07ec1558035020a11f4029846905260c2c1688d9507220e6c2a985ed082a106c55983cd1c462a7201ac035053a07ec1558041091611e4029868b08d20a4c692830b05a21c0c38287090aa617b43798735072201a41d082f3089202140248acb010624aa042c479053a2b9c49980838d220afc0c2827504220a2c78883770116040411f40698752035c63381af00062842029c26b06bd00d61c881fb006a0414017805303f607ac0348469052634940108705082a0f3469382c480d309ac0318a36806b0e440fd8041006a014e1d08021010900d6245839103f60aac1d480d703d6319c0d78003142217b41688ae504c2285a013c6410c4500361d1800d004e00d4017805300fe11dc34782b704260a7c30680b31ab6326411a820f0af2159c39881910106016c6c48167016d014e006802700a600d6017832f00a20c3c08280350722261201ac0890e721d0439286d5006a03bc146839100d224d423281b4811305641c8806983d62b22013c00d004e01a403fc39113a101a60348315005d01a612f8a3280a70e445704027804e00bc029832f1295014e01783150219009e0178027065e01461c889d4804f0c5401380510e821b5412f80ef122a04bc10682d880a30c540ac839f04be28041f08a1c804f0c54061814303e2009c3a086d501e9009e1cf8391062a2ba424082e515920a0c544400d80a2009c138800d0722251a006c02f06b611a434b8213061e0414110841d0e721c9469380690606154c2f684cb03a6003415685cd19d20a7444184790436003c4c48cdb015a0d541d380c90c8e0de2006c47d052611a46ca88ff03fe309465387910c6e18cc2a2800c80a3009c1558271005e0d6c23486970cca07ec69282d106161c0c38287090f0e1bcc39a822100a2041418782d4804f009c12f8242804f014c01380a503e2184429684a5094600bc2b78137017e1a1c76c8438804f0aa412f8053052611a403f895f09020224110841d0e7236540138d2703fe154c181830d11e9022634b8105028623d40ff8021084e049c4a9407f805e0d6c33281fb1a4a0b4418587030e0a1c243c386f30e6a01441c88a1880a3132c14984810d6e326c17285970b2a177c2fd875f0ec20c843ab811d023604640288b3103ee02ac0ce405384be0e444cd403986ea362c1708324801300e414f8d8300a61684004403f854a11ec703803e80a706c4047404d874e0872023c6c30d8232ac2838e9f0cbe0fe47434043847a071c2848d6d03d9002639580090cbd00be0038249000e0104082839b005e010c12f83628087107423e8a0d13d20bcc14987410daa00d44a88eb7033500be003848d05721a441cd8041009a0a740f582131932030c0298f51007210ec04487410daa00bc021813f1d8226040c6831b0b0a138411d80d3019a088a021c26b12f2011c0d3402f818607ac01c80890e721c9439b847b1ea2107423e829d0d223264109848d14963194528802f074e030433085cd067a083c5cd8b9d0e5e0d3c230804300fe0262021c2cf0086032406680831bee0ecc05485ed127a27ea029c363009a07ac56c8041000e030c11087410daa1ce4693829d0d2232641cd82710172014c04ec18d0295014e04e80528173001c1388363009a07ac56c8041018608843a086d50736041c07780e2813b25d44bd408984420e8c088404d800e09240038271009901a62348132809b0e6c02080c300d20132029cabd1a4a25e2026c22b134d00be15c802e807308046c1872b0b42194404e804d01cd001e01c8053000e0e6c02080c300c628241cd8063071e2812031c41d09020ac431c812108863092003c05300c61a3c23d82a5000e02240c4814e8113014c1cd808901720e3c1e040b984ca270a003c0630736014c152847b0d1e379c62b82b70172084c64c854b02ca04543518007035204a416782c702c20bb205cc15b00d309ac0d54063873612040208063088611a4557841d15f6069456c846903d609944e340638736014c0208105083a088439b87390f0e349c65980690486283403189e880d30e6c11087410daa1ce469387370f0e107403482db0172294c4bd82f104ca18a409e89c681730e6c11087370f0e107439c8d270e821b5403482db0172018c48c814112c101a62408a4f15760ab414980571b2a0bc41818265157218a42f682411385018e156814d026616f465340538736018c029846915820d847348abf14aa01a41308a0e80d30e6c031805306c229540f5824480c7018c029846508c60e6c03489211cd20fc2034c05302d201a41358c6482d3018c1cd804100a6030c20e8169035a1cfc0dc82671d66037c4cc41b9938a096c50541ad888611044f481ad079105a61cd816904d607ac0d5416983d605a2031c0410736014c2348aaf083a2b64221844114a6018c55e8265138e33a40d2ca0d024332cc06f81bc80c7099c75989c701be07ac50640538736014c0318a5504ca27247a881a480a7018c152839b00a604847a8822d083a088417887390e8218a431686390e4a1b5450581fd154e04f40da8979034f) (ReplayFast.packedGroup 6 0xc1c20a82bb000a0c5430086110bda0a741ad80011ae608c407d8981015e0ce419f804b08ca29bc045820501c5012e061847d091e1ce4693805904be0c0c0f3824280870aec08b807308ae0cc41b940418486018c12f8a78807b295c2c78a6a803335cc07d40158032045a002c21f001200141058015005d00460cc829d002207a40f7859f007a186c05f4015853a087c004804107ce00540f5843b15662f9404e8192802b01041f3821f0012001475b865d053a0aec0258c05008e000c02180b9021601b40cc80fb0062186c2988014809701041f3821f0012001475b865d01aa042c05b8e330256010a023c12b0062072403040298b46057a00ac13709d10046142804701ed0016017821f00120014051801118ce01c40564011843e0024008800503ae028c050804107ce0aec21d8ab317ca220c0bb4005805e004402083e7043e002415d80051b061cac0ec85a9053a06ca002c01100820f9c10f8009057611e41b6820702961974002873f18ce035c6028015022e034422a80ad0052060c01140298576045c22a843d00e60b7417c83e30032186c6a680f709550056020841d00820f9c008829d043e00241b6814b006602ac02083e700220a7410f800906da052c019810f0cba001460280d7076a0d6c21e830705ba005402583471c5e00a2025c173018208e41a983c680530a740a5803301ae1cfc10382bb068e1b4c0378215018a358c0e6898109d6121c014403382e2325a014c307002f005c6108c091846306c2e2808e802f03e4624804b191a32146408cbf191500161b6888307ce10ec5598c6f000a328405b8017020203c200bcc410272029c0328c1e800b2f941b6814b08f20a741ad821f002e04040148367191233f4019839f010234342668dab0e2e076c67c812d000900a608786b9033e08da00bc29d021237ec0148c6e802300bc10f8009002201041f38017053a02ca00bc21f0012004405180a100820f9c00b814b1106197405a80d108762acc19b80b71a2638bc12a81a302da342c68785c10485005e0858011843e002402083e7053a037c06a847518ce035c0528691091a360c395836b0126005c2d385a91df2057432f81250c0e0042052c0d518ce087c00480df00820f9c15d865d0162034405280b900e602b409d407382a201dc03940b181aa01041f3821f0012037c32e8c0501ae319c14e82bb00da02c40ae81871ad204bc0f481b7017a08ea058c21f00120aec14e804107ce037c036898101aa197460280b107ce0294011828705ba030463183488163087c06a83b500820f9c21e830705ba00541ad800905760a7406f806d1302197460280d7014a02c40714015862600545e340b1843e002415d829d130201041f3843d01820b74183810f01ae319c23a83b5068e318c062846107c6020430d801f09d602c46358c7118e631242e38e5881c7070410f8cf119da320c00a803319760b5c09b870d003e16cc0a98cb119c1037e76b814a81ab01041f3833700820f9c21d8ab3016231ba05cc3e7017102de1f3843b156602da060c52b0a6e007a059c2bb0166360a052ce2f014a07b205cc3cd087a02de6508d0307de344a059c72b03ca16a40d94093850a084c04940af82a614ac0bf406d850a01b2055cc6f015e307a054c0a301420aec0c0817f03c204d40cb40a583d2351c6a2850901ed026e0ba84868083087c00480c30082026615d8335110602d41b681c4811f00cc627407d80fa006a045c46908ca2bc2006c46908ca2b22004c009001a02261c8896280ff0e8c03f40858c9a2322035c391139501a629f802280130034004804c809f0e7c1c889b4809b0e444d4401188b6004201cc08b0071011e09b8c10802311c416483e2801301a4006804f053a00240238011057e360c3958e9f0a0e062c0d940478012083c035829d091a0afc3488d830e563a7c283854f03661bbc020808508f2011c67940098d22123400480890722107423e8a5f14c201340178469123633d414c87370e7203b43948d2714ae30ac0f58c6701ae17b44f58a110c62037c78940898012041419383910406297a026c41d08fa297c530802f08d21bc4423848f0192013452b408580820a7420a8adb01ae06bc06a88fa809f01a4006805904e2058c0274083872227aa027c29d014a184429684a5094609c40f8848d1d5e04dc05f804f043608d4081817b02fa10e463186b91e063b64516836a80d30034034407182160342034c053005e01a418a873f15b601c406182b30722297c52b862d08ca3092038c73f00222b6c1c882b30902297c48d8a57030a07e423282fd19d60bfc39b862913d61bdc15b82130f4e03a404d81cf04ad01a6029806900b201c40938a6f002212041c88a6114ae246c21382e519d61ce46938c2b0bda18a41824071820a0e44530806307221074017847911060a74234822119d61ce4314872500e220ec4f58a57056e30a407e80830122078c72d4083856610742348ca70b2a33ac31985ed0bee336c06481c280e307ac4f5406980d200441c8824714c211a4240848f0e6e1e1c52f891b07720a640f580ed14ad01a60828a710722018c0348ceb0c5a297a034c46908ca27cc0f58a6880a70e44531404d9c760132004c071001100d612f8a1e801b00d4006826b0722260a01ac035001a01261358340806b012401a8643005d))) (q (ReplayFast.packedGroup 6 0x2c31480148013001c00280170026001c00280150036001c0028003001e006400680110c42008c16087070dae00b406180270c52192c0338d15001200e405d401b806e0062004c09f00110066003803b005e003c02e8034802b14ec23a80270cfe1a1430783d107aa006413c821902120254056809101ca005200cc2b70b9a093c128815701c2007c01880ad019d0056730801a801f001c00785770542025c106801d0041003e007800504b20994035400f800e00cc00a400b890a0ab46908d92800b001c006803f001a002c002801900810016021800d0016011c02a803d00760012005c00d00560adc132804300d200ec01480c301d21e9c32683e50016017c40b800f02aa01f4084402984ca00ac021800300a2015402985f908da032c0148e5b0e461bdc00a803b005e00cc01a8011030a0162015c265009900160028045005501562468001009f0654021403f80c6015a010c1bb0316016c0104037801a0994002401b856e006a00ec20d0039008615b8130802701d400940198006010a009c00d0041000e000822500c215d400180550a4239a401f856d0ac2016c027801902ae1a1401b817d002610e2030cc39009f379c00085cf0aea089401f800300aa142c01b4045808a32f2000c001009b013c026400184ca003412f8000802705ac0304003854a24e41978013000500de0bc817b006e0d92035c049071200aa034c4790029017602e802880cb0994020406384be09940004057808e013e12d80568047008c01782b30051008e15682ab004500860108265009d006e07e8913003500ce04b800d008e190c028803300a61bc4104805f028e052202fc2b70f4e002c1eb40338aee00cc35e838d009d0176697803280b330d40194043808609ac134804d801a011a021c04d04ca003402140018002267a02bc00113d9014e0008a6480a3000453a404f8002290a026c00114e5012e0008906809300044e04047800226b2021c00113b9010600089de807b00044f0403580022472019c00114b500be0008964805700044e74029800229da012c0011605008e0008992804300044db401d8ae228ba00ac001031d00460008ca2801b0004043400980022b72003c08d0003000400a800700220024006801d002e013a00ec025000200340244009801a0004004842700d5002600e8025002a001c004801104120034000802300a2015c01081ff04be242401d8900804b0034000804c80470054003832f0021007600a800d00020b52008c00d000201fa006c265002a001c02c800d0066008c008803500390046012839114ad003602c800d00520042006c00900b2003401d826914f5003600a8007065e0162004c00904ca0224006802b005e002401e8265072200540038a610046297c01ac01700bd00361c88009001a109c1328a56801b00bc1c88481001200f40068035091d00f6014802a806b1cdc3c38cbd04ca05ba019c01500a500be004801504ca014a015c00904ca0162014c015065e001a011c4690902089a00ac01500463adc0044023800201fc00ac265004612340ca8014804709a4132801d8722297a00cc0e90109005e29c81cb05ba10dc143834300ca02b46cc801d0b49005612d80828023096c4f9400f84f2301a002c0091291000e0ee82ce8003087c004800f0416087c00480050002184c06c8003000a087c004800f00020aec14e81d100220a14497400f805e001400083e10045000e03880b4800300bc0028015062a087c00482bb0a76082c00080030132220c21c800f00f6028c014815102f604dc00b8686801f220c15d8edb030205fc0a98151001e005e300822f0031000610f8009002a082c002800100ee01e40078601008d003e10d8317001d0006105853b05761e2476d80af030205440008135053a02a41b681a1001e180407d4015800a005410f8009057636446c180eb0a6a18440f8848d026e3abc34380d3019a10e406d8d3f0289005610f8009000a005410982bb053a0c7c4c080f2802b087c0048015030e081c04b8d3c802b001418a821f00120a7404c8883002a005c29f85290a6a10e417386810cc6085c1998941046d005e10f80091106005410d80b506da003c0a88005062a0264061841d08fa11e414e82bb0d0e19fc21c86290a3e07cc14282370192040402180dd002e123c020838f0019005e20e847d0e6e1ca41fa84431a721cec36d80ff0082005c01e82f10069005e63a80a7188900560028069000a184410f80090132030c20e8883057600ac00a80a10146075c09181bf02ed00563008099053a199400a86851a1631bc3318f430a1a054c6878d0319ce0e0c02e84f518620c1c171401586da1804308888301320a7418a86770872005c0a98014802f0a7415d80f7003e1a544c08177045234fa00ac43906b60aec2568487002e00cc19f8014802f13ac18382bb02fa00046b98231051607642898331002d00ae00286010c220c5410f80090132030c20e888308f20a7415d804b0142028c089810b016a048c0d080c7027206fc4c0828b08b603ec054848703ca078470d830700c61a1408f8d0b19e634346818d0f0056339a031c67700c30ce4289404b800a180410f80090132012c34286631e86262a025c21f00120aec0028315013618043088479013210e4025817b0302054c19f82cc8097087c00480990872) (q (ReplayFast.packedGroup 1 0xc002800903d60192004c0090032003c006800b00963c14024400b84ca0062004c0070076006400780070006001401680c3001a00443108009004a) (ReplayFast.packedGroup 0 0x4001848d009d000e0218019000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23238 : (runProg 6 (evenMask 217) (s23238,get4 s23238 0) p23238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h64 h72 h76 h78 h79 h80 h84 h103 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u20 := (R u84 Z989 84)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s23238 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4471 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1216,Z5670,Z1216,Z1216⟩,⟨Z2225,Z6713,Z2225,Z2225⟩,Z2976⟩,⟨⟨(R u65 Z227 65),(R Z4603 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1490 93),(R Z5753 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),(R (R Z7226 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z5431,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R Z1814 u103 103),(R Z5867 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3613⟩,⟨⟨(R (R u84 Z1041 84) u92 92),(R (R Z5561 u103 103) u112 112),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1989,(R (R Z6400 u64 64) u128 128),Z1989,Z1989⟩,Z2781,Z3877⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4504,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z1321 28),Z5694,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u12 Z2251 12),(R (R Z6873 u64 64) u128 128),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z2995⟩,⟨⟨(R u79 Z340 79),(R Z4642 u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5795 u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2505 49),(R (R Z7382 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3183⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5468 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u40 Z1831 40),Z6016,(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2659,Z3680⟩,⟨⟨Z1119,Z5594,Z1119,Z1119⟩,⟨(R u40 (R u8 Z2049 8) 40),Z6472,(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,Z2818,Z4343⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4524 u96 96) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z1368 28),(R Z5710 u96 96),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u45 Z2297 45),(R (R Z7021 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3029⟩,⟨⟨(R u65 Z440 65),Z4679,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5816,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2522,Z7525,Z2522,Z2522⟩,(R Z3260 u128 128)⟩,⟨⟨Z934,(R Z5502 u112 112),Z934,Z934⟩,⟨Z1860,Z6148,Z1860,Z1860⟩,Z2675,Z3764⟩,⟨⟨Z1148,(R Z5620 u112 112),Z1148,Z1148⟩,⟨Z2157,Z6564,Z2157,Z2157⟩,Z2847,(R Z4404 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4556,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 Z1420 28),(R (R Z5730 u96 96) u103 103),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z7094 u64 64) u128 128),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3050⟩,⟨⟨(R u79 Z550 79),Z4718,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1755,(R Z5833 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3493⟩,⟨⟨Z982,(R Z5533 u96 96),Z982,Z982⟩,⟨(R u40 Z1940 40),Z6228,(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2762,Z3845⟩,⟨⟨Z1186,(R Z5646 u112 112),Z1186,Z1186⟩,⟨Z2186,Z6648,Z2186,Z2186⟩,(R u113 Z2921 113),(R Z4438 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4476,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1231,Z5676,Z1231,Z1231⟩,⟨Z2236,(R (R Z6763 u64 64) u128 128),Z2236,Z2236⟩,Z2983⟩,⟨⟨(R Z244 u77 77),Z4619,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1497 93),(R Z5766 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),(R (R Z7277 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3105⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z5440,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u40 Z1819 40),(R (R Z5950 u64 64) u128 128),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2613 113),(R (R Z7795 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3618⟩,⟨⟨(R u93 Z1076 93),Z5571,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 (R u8 Z2034 8) 40),Z6424,(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,Z2785,Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4510,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1342,(R Z5698 u112 112),Z1342,Z1342⟩,⟨(R u12 Z2257 12),Z6887,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z2999⟩,⟨⟨(R u8 Z356 8),(R Z4647 u103 103),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u29 Z1554 29),Z5800,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),Z7492,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z905 u20 20),Z5480,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u40 Z1835 40),Z6052,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u84 Z2663 84),Z3716⟩,⟨⟨Z1131,(R (R Z5600 u96 96) u103 103),Z1131,Z1131⟩,⟨(R u109 Z2110 109),Z6488,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2831,Z4354⟩⟩,⟨⟨⟨Z88,(R (R Z4534 u96 96) u112 112),Z88,Z88⟩,⟨Z1402,(R (R Z5717 u96 96) u103 103),Z1402,Z1402⟩,⟨(R u45 Z2305 45),(R (R Z7052 u64 64) u128 128),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3033⟩,⟨⟨Z459,(R Z4694 u112 112),Z459,Z459⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5821 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),Z7534,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3319⟩,⟨⟨(R Z958 u20 20),(R Z5516 u112 112),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1868,(R (R Z6168 u64 64) u128 128),Z1868,Z1868⟩,(R u113 Z2713 113),Z3773⟩,⟨⟨Z1161,Z5624,Z1161,Z1161⟩,⟨Z2166,Z6573,Z2166,Z2166⟩,(R u40 Z2856 40),Z4412⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4568,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 (R u12 Z1429 12) 28),(R Z5736 u96 96),(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨(R u45 Z2332 45),(R (R Z7117 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3055⟩,⟨⟨(R u79 Z557 79),Z4724,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1763,(R Z5837 u103 103),Z1763,Z1763⟩,⟨Z2574,(R (R Z7626 u64 64) u128 128),Z2574,Z2574⟩,Z3500⟩,⟨⟨(R u84 Z1019 84),(R Z5539 u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1960,Z6253,Z1960,Z1960⟩,Z2769,Z3852⟩,⟨⟨Z1195,(R Z5654 u96 96),Z1195,Z1195⟩,⟨Z2197,Z6660,Z2197,Z2197⟩,(R u113 Z2934 113),Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4491,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1254,(R (R Z5682 u103 103) u112 112),Z1254,Z1254⟩,⟨Z2240,(R (R Z6805 u64 64) u128 128),Z2240,Z2240⟩,Z2987⟩,⟨⟨(R u78 Z282 78),(R (R Z4630 u103 103) u112 112),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1502 29),(R Z5782 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),Z7308,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z5445,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u40 Z1823 40),Z5989,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2617 113),(R (R Z7831 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3635⟩,⟨⟨Z1091,(R Z5579 u112 112),Z1091,Z1091⟩,⟨(R u40 (R u8 Z2039 8) 40),Z6440,(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,Z2796,Z4313⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4515 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1353,Z5702,Z1353,Z1353⟩,⟨Z2270,Z6950,Z2270,Z2270⟩,Z3009⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z4659,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u29 Z1566 29),Z5806,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2513 113),Z7502,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u84 Z921 84),(R Z5484 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1846,(R (R Z6100 u64 64) u128 128),Z1846,Z1846⟩,(R u84 Z2667 84),Z3735⟩,⟨⟨Z1139,(R Z5607 u96 96),Z1139,Z1139⟩,⟨(R u109 Z2122 109),Z6536,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2837 u103 103),Z4364⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4539 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1409 u92 92),(R Z5722 u96 96),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2315 109),Z7083,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3038⟩,⟨⟨Z495,(R Z4702 u112 112),Z495,Z495⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5825 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z7551 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3333⟩,⟨⟨(R u84 Z968 84),Z5523,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u45 Z1873 45),Z6193,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2731,Z3800⟩,⟨⟨Z1172,(R Z5628 u103 103),Z1172,Z1172⟩,⟨Z2176,Z6588,Z2176,Z2176⟩,Z2879,Z4422⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4584,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1474 29),(R (R Z5743 u96 96) u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),(R (R Z7162 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u28 Z3067 28)⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4731,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1789,Z5848,Z1789,Z1789⟩,⟨(R u49 Z2578 49),(R (R Z7659 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3527⟩,⟨⟨(R u84 Z1027 84),Z5548,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1971 u104 104),Z6272,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2773,Z3857⟩,⟨⟨Z1199,(R Z5660 u96 96),Z1199,Z1199⟩,⟨Z2210,Z6680,Z2210,Z2210⟩,Z2953,Z4456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4498,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1292 93),(R Z5686 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u12 Z2246 12),(R (R Z6828 u64 64) u128 128),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z2991⟩,⟨⟨(R Z296 u72 72),(R Z4636 u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1509 29),(R (R Z5791 u103 103) u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2496 49),Z7323,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5455 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1827,Z6001,Z1827,Z1827⟩,⟨(R Z2651 u20 20),(R (R Z7848 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3642⟩,⟨⟨Z1108,Z5589,Z1108,Z1108⟩,⟨(R u40 Z2044 40),Z6460,(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z2807,Z4324⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4520 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1357 u92 92),Z5706,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R Z2290 u76 76) u112 112),(R (R Z6981 u64 64) u128 128),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3018⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z4668,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R u93 Z1592 93),Z5811,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2517 113),Z7509,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3237⟩,⟨⟨(R u84 Z925 84),(R Z5494 u112 112),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1853,Z6124,Z1853,Z1853⟩,Z2671,Z3759⟩,⟨⟨Z1144,Z5613,Z1144,Z1144⟩,⟨Z2150,Z6548,Z2150,Z2150⟩,Z2841,(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4547 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u28 Z1414 28),(R (R Z5726 u96 96) u103 103),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2320 109),Z7089,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3046⟩,⟨⟨Z505,(R Z4707 u112 112),Z505,Z505⟩,⟨Z1735,(R (R Z5829 u103 103) u112 112),Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z7559,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3397⟩,⟨⟨(R u84 Z972 84),Z5528,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1920 u103 103),Z6212,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2749,Z3821⟩,⟨⟨Z1178,(R Z5638 u112 112),Z1178,Z1178⟩,⟨Z2182,Z6632,Z2182,Z2182⟩,(R (R Z2890 u104 104) u128 128),Z4430⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4592 u103 103),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1485 93),(R Z5749 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7202,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3086⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5422,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1801,Z5857,Z1801,Z1801⟩,⟨(R u49 Z2589 49),(R (R Z7740 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3538⟩,⟨⟨(R (R u84 Z1036 84) u92 92),Z5556,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1975,Z6288,Z1975,Z1975⟩,Z2777,Z3873⟩,⟨⟨(R u8 Z1204 8),Z5666,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2218,(R (R Z6700 u64 64) u128 128),Z2218,Z2218⟩,Z2965,Z4463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4472 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u8 Z1217 8),Z5671,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2230,Z6724,Z2230,Z2230⟩,Z2978⟩,⟨⟨(R u65 Z232 65),(R Z4604 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1492 93),Z5757,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2393 45),(R (R Z7237 u64 64) u128 128),(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z5433,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1815,(R Z5868 u112 112),Z1815,Z1815⟩,⟨(R u113 Z2604 113),(R (R Z7781 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3614⟩,⟨⟨Z1042,(R Z5563 u103 103),Z1042,Z1042⟩,⟨Z1996,Z6404,Z1996,Z1996⟩,Z2782,Z3878⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4506,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z1322 28),Z5695,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u12 Z2252 12),(R (R Z6877 u64 64) u128 128),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z2996⟩,⟨⟨(R u79 Z343 79),(R Z4643 u103 103),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1535 93),(R Z5797 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),(R (R Z7387 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3202⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5470,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1832,Z6020,Z1832,Z1832⟩,Z2660,Z3707⟩,⟨⟨Z1124,Z5595,Z1124,Z1124⟩,⟨(R u40 (R u8 Z2050 8) 40),Z6476,(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,Z2820,Z4347⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4527 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z1369 28),(R (R Z5712 u96 96) u112 112),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u45 Z2298 45),(R (R Z7030 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3030⟩,⟨⟨(R u65 Z446 65),Z4683,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5817 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z7530 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3261 u128 128)⟩,⟨⟨Z936,(R Z5510 u96 96),Z936,Z936⟩,⟨(R Z1865 u104 104),Z6156,(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2681,Z3765⟩,⟨⟨Z1154,Z5621,Z1154,Z1154⟩,⟨Z2158,(R (R Z6565 u64 64) u128 128),Z2158,Z2158⟩,(R u40 Z2850 40),Z4406⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4559 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 (R u12 Z1423 12) 28),(R (R Z5731 u96 96) u103 103),(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨Z2329,Z7111,Z2329,Z2329⟩,Z3051⟩,⟨⟨(R u79 Z551 79),Z4719,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1759,(R Z5834 u103 103),Z1759,Z1759⟩,⟨(R u113 Z2556 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3495⟩,⟨⟨Z988,(R (R Z5534 u96 96) u103 103),Z988,Z988⟩,⟨Z1943,(R (R Z6232 u64 64) u128 128),Z1943,Z1943⟩,Z2763,Z3847⟩,⟨⟨Z1187,Z5648,Z1187,Z1187⟩,⟨Z2187,(R (R Z6649 u64 64) u128 128),Z2187,Z2187⟩,(R u113 Z2927 113),(R Z4439 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4478,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1234 84),Z5677,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2237,Z6766,Z2237,Z2237⟩,Z2984⟩,⟨⟨Z247,(R Z4623 u103 103),Z247,Z247⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5767 u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z7282 u64 64) u128 128),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z5441,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1820,Z5964,Z1820,Z1820⟩,⟨(R u113 Z2614 113),(R (R Z7822 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3619⟩,⟨⟨(R u93 Z1077 93),(R Z5572 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z2035 40),Z6428,(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z2786,Z3883⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4511,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1343,(R Z5699 u112 112),Z1343,Z1343⟩,⟨(R u12 Z2258 12),Z6894,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3004⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R Z4648 u103 103),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u29 Z1555 29),Z5801,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),Z7494,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z906 u20 20),(R Z5481 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u40 Z1836 40),Z6068,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u84 Z2664 84),Z3719⟩,⟨⟨Z1134,(R Z5601 u96 96),Z1134,Z1134⟩,⟨(R u109 Z2115 109),(R (R Z6489 u64 64) u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2834 u103 103),Z4356⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4535 u96 96) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1406,(R Z5718 u96 96),Z1406,Z1406⟩,⟨(R u45 Z2312 45),Z7054,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3034⟩,⟨⟨(R u12 Z475 12),(R Z4696 u112 112),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5822 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z7538 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3320⟩,⟨⟨(R Z959 u20 20),Z5519,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1869 u104 104),Z6172,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u113 Z2714 113),Z3774⟩,⟨⟨Z1166,(R Z5625 u103 103),Z1166,Z1166⟩,⟨Z2171,Z6576,Z2171,Z2171⟩,(R u40 Z2859 40),Z4416⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4576,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u28 (R u12 Z1432 12) 28),(R Z5737 u96 96),(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨(R u45 Z2334 45),(R (R Z7136 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u28 Z3056 28)⟩,⟨⟨Z558,Z4727,Z558,Z558⟩,⟨Z1765,Z5840,Z1765,Z1765⟩,⟨Z2575,(R (R Z7629 u64 64) u128 128),Z2575,Z2575⟩,Z3503⟩,⟨⟨(R u84 Z1021 84),(R Z5540 u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1967,Z6256,Z1967,Z1967⟩,Z2770,Z3853⟩,⟨⟨Z1196,(R (R Z5655 u96 96) u103 103),Z1196,Z1196⟩,⟨Z2198,Z6668,Z2198,Z2198⟩,Z2942,(R Z4450 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4492,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1281 93),(R Z5683 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2241,Z6809,Z2241,Z2241⟩,Z2988⟩,⟨⟨(R u78 Z290 78),(R (R Z4632 u103 103) u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u29 Z1504 29),Z5783,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2492 49),Z7311,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z5449 u112 112),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u40 Z1824 40),Z5992,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2626,(R (R Z7832 u64 64) u128 128),Z2626,Z2626⟩,Z3637⟩,⟨⟨Z1095,(R Z5580 u112 112),Z1095,Z1095⟩,⟨(R u40 (R u8 Z2040 8) 40),Z6444,(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,Z2797,Z4314⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4517 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1354 u92 92),Z5703,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2271,(R (R Z6958 u64 64) u128 128),Z2271,Z2271⟩,Z3011⟩,⟨⟨(R u8 Z365 8),Z4660,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u29 Z1568 29),(R Z5807 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),Z7503,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u84 Z922 84),(R Z5485 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1847,Z6104,Z1847,Z1847⟩,Z2668,Z3737⟩,⟨⟨Z1140,Z5608,Z1140,Z1140⟩,⟨Z2133,Z6541,Z2133,Z2133⟩,(R Z2838 u103 103),Z4368⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4542 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1410 u92 92),(R Z5723 u96 96),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2316 109),Z7085,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3042⟩,⟨⟨(R u78 Z502 78),(R Z4703 u112 112),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1712,(R Z5826 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z7553,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3337⟩,⟨⟨(R u84 Z969 84),Z5525,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u109 Z1905 109),Z6196,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2734,Z3810⟩,⟨⟨Z1173,(R Z5629 u103 103),Z1173,Z1173⟩,⟨Z2177,Z6592,Z2177,Z2177⟩,(R (R Z2887 u104 104) u128 128),Z4424⟩⟩,⟨⟨⟨Z139,Z4587,Z139,Z139⟩,⟨(R u29 Z1475 29),(R (R Z5744 u96 96) u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2361 109),(R (R Z7166 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u28 Z3072 28)⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4732,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1791,Z5851,Z1791,Z1791⟩,⟨(R u49 Z2579 49),(R (R Z7672 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3528⟩,⟨⟨(R u84 Z1028 84),(R Z5551 u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1972 u104 104),Z6276,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2774,Z3861⟩,⟨⟨Z1200,(R Z5661 u96 96),Z1200,Z1200⟩,⟨Z2211,(R (R Z6688 u64 64) u128 128),Z2211,Z2211⟩,Z2958,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4500,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1293 93),(R Z5688 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2248,(R (R Z6847 u64 64) u128 128),Z2248,Z2248⟩,Z2992⟩,⟨⟨Z300,(R Z4638 u103 103),Z300,Z300⟩,⟨(R u93 Z1531 93),(R Z5792 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2497 49),(R (R Z7331 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5456 u96 96) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,Z6004,Z1828,Z1828⟩,⟨(R Z2652 u20 20),(R (R Z7851 u64 64) u128 128),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3644⟩,⟨⟨Z1114,(R Z5590 u103 103),Z1114,Z1114⟩,⟨(R u40 (R u8 Z2045 8) 40),Z6465,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,Z2810,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4521 u96 96) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1358,Z5707,Z1358,Z1358⟩,⟨(R (R Z2291 u76 76) u112 112),Z6994,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3023⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4671,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5812,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2518 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3254⟩,⟨⟨Z926,(R Z5499 u112 112),Z926,Z926⟩,⟨Z1854,Z6132,Z1854,Z1854⟩,(R u84 Z2672 84),Z3760⟩,⟨⟨Z1145,Z5614,Z1145,Z1145⟩,⟨Z2151,Z6552,Z2151,Z2151⟩,(R u40 Z2843 40),Z4384⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4548 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R (R (R Z5727 u96 96) u103 103) u112 112),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 Z2322 109),Z7091,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3047⟩,⟨⟨(R Z509 u76 76),(R Z4708 u112 112),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1736,(R (R Z5830 u103 103) u112 112),Z1736,Z1736⟩,⟨(R u113 Z2552 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3434⟩,⟨⟨Z979,Z5529,Z979,Z979⟩,⟨Z1924,Z6216,Z1924,Z1924⟩,Z2754,Z3823⟩,⟨⟨Z1179,(R Z5643 u112 112),Z1179,Z1179⟩,⟨Z2183,Z6636,Z2183,Z2183⟩,(R (R Z2891 u104 104) u128 128),Z4431⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4595,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1486 93),(R Z5750 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7206,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3092⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z5426 u112 112),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1811,(R Z5863 u112 112),Z1811,Z1811⟩,⟨(R u49 Z2590 49),Z7749,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3540⟩,⟨⟨(R (R u84 Z1037 84) u92 92),Z5557,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R Z1976 u104 104),(R (R Z6292 u64 64) u128 128),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2778,Z3874⟩,⟨⟨(R u8 Z1209 8),(R Z5667 u112 112),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2220,Z6704,Z2220,Z2220⟩,Z2970,Z4467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4474,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u8 Z1221 8),(R Z5672 u103 103),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2231,(R (R Z6730 u64 64) u128 128),Z2231,Z2231⟩,Z2979⟩,⟨⟨(R u65 Z233 65),Z4608,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1493 93),(R Z5762 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),(R (R Z7256 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z5434,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R Z1817 u103 103),Z5886,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z7790 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3615⟩,⟨⟨(R u29 Z1044 29),(R Z5564 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2003,Z6412,Z2003,Z2003⟩,Z2783,Z3879⟩⟩,⟨⟨⟨Z35,Z4507,Z35,Z35⟩,⟨(R u28 Z1323 28),Z5696,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2254,(R (R Z6880 u64 64) u128 128),Z2254,Z2254⟩,Z2997⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4644 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5798,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2507 113),(R (R Z7394 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5478,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,Z6024,Z1833,Z1833⟩,(R u84 Z2661 84),Z3708⟩,⟨⟨Z1125,(R Z5598 u96 96),Z1125,Z1125⟩,⟨Z2083,Z6480,Z2083,Z2083⟩,Z2822,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4531 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z1370 28),(R Z5714 u96 96),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u45 Z2301 45),(R (R Z7033 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3031⟩,⟨⟨(R u65 Z447 65),Z4687,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5818 u103 103) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z7532,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3263⟩,⟨⟨Z954,Z5512,Z954,Z954⟩,⟨(R Z1866 u104 104),Z6160,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u49 Z2682 49),Z3767⟩,⟨⟨Z1155,Z5622,Z1155,Z1155⟩,⟨Z2159,(R (R Z6567 u64 64) u128 128),Z2159,Z2159⟩,(R u40 Z2852 40),Z4408⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4564,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R (R Z5733 u96 96) u112 112),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u45 Z2330 45),Z7113,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3052⟩,⟨⟨(R u79 Z555 79),Z4720,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1761,(R Z5835 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2557 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3496⟩,⟨⟨(R u84 Z1016 84),(R (R Z5537 u96 96) u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1956,Z6244,Z1956,Z1956⟩,Z2764,Z3849⟩,⟨⟨Z1190,Z5650,Z1190,Z1190⟩,⟨Z2188,(R (R Z6652 u64 64) u128 128),Z2188,Z2188⟩,(R u113 Z2928 113),(R Z4440 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4479,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1240 84),Z5678,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2238,Z6770,Z2238,Z2238⟩,Z2985⟩,⟨⟨(R u8 Z263 8),(R Z4624 u103 103),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1500,Z5776,Z1500,Z1500⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z7292 u64 64) u128 128),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z5443 u96 96),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1821,Z5968,Z1821,Z1821⟩,⟨(R u113 Z2615 113),(R (R Z7826 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3632⟩,⟨⟨(R u93 Z1082 93),(R Z5577 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 (R u8 Z2037 8) 40),Z6432,(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,Z2787,Z3884⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4512,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1350,(R Z5700 u112 112),Z1350,Z1350⟩,⟨(R u12 Z2260 12),Z6946,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3005⟩,⟨⟨(R u8 Z359 8),Z4651,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u29 Z1557 29),Z5804,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),Z7495,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3209⟩,⟨⟨(R Z907 u20 20),(R Z5482 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u40 Z1837 40),Z6076,(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2665,Z3722⟩,⟨⟨Z1135,(R (R Z5603 u96 96) u112 112),Z1135,Z1135⟩,⟨(R u109 Z2116 109),(R (R Z6492 u64 64) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2835,Z4360⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4536 u96 96) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1407 u92 92),(R (R Z5720 u96 96) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2313 109),Z7059,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3035⟩,⟨⟨(R u78 Z491 78),(R Z4699 u112 112),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5823 u103 103) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z7546,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3328⟩,⟨⟨(R Z960 u20 20),(R Z5521 u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1870 u104 104),Z6184,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u113 Z2719 113),Z3793⟩,⟨⟨Z1167,(R Z5626 u103 103),Z1167,Z1167⟩,⟨Z2174,Z6580,Z2174,Z2174⟩,Z2867,Z4418⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4578,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1468 29),(R (R Z5738 u96 96) u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2335 45),(R (R Z7144 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u28 Z3061 28)⟩,⟨⟨(R Z562 u76 76),Z4728,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1770,(R Z5843 u112 112),Z1770,Z1770⟩,⟨(R u49 Z2576 49),(R (R Z7651 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3505⟩,⟨⟨(R u84 Z1022 84),(R Z5541 u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1968,Z6260,Z1968,Z1968⟩,Z2771,Z3854⟩,⟨⟨Z1197,(R (R Z5658 u96 96) u112 112),Z1197,Z1197⟩,⟨Z2199,(R (R Z6672 u64 64) u128 128),Z2199,Z2199⟩,Z2946,(R Z4451 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4494 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1286 93),(R Z5684 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2242,(R (R Z6817 u64 64) u128 128),Z2242,Z2242⟩,Z2989⟩,⟨⟨(R u78 Z291 78),(R Z4634 u103 103),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1505 29),(R Z5789 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2493 49),Z7314,(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u79 Z768 79),Z5452,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u40 Z1825 40),Z5993,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2628,(R (R Z7836 u64 64) u128 128),Z2628,Z2628⟩,Z3639⟩,⟨⟨Z1105,(R Z5587 u96 96),Z1105,Z1105⟩,⟨(R u40 Z2041 40),(R (R Z6448 u64 64) u128 128),(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z2802,Z4316⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4518 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1355 u92 92),Z5704,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2276,Z6975,Z2276,Z2276⟩,Z3012⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z4664,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R u93 Z1590 93),(R Z5808 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z7505,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u84 Z923 84),(R Z5486 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1848,Z6108,Z1848,Z1848⟩,(R u84 Z2669 84),Z3756⟩,⟨⟨Z1142,(R Z5609 u103 103),Z1142,Z1142⟩,⟨Z2136,Z6543,Z2136,Z2136⟩,(R Z2839 u103 103),Z4372⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4543 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1411 u92 92),(R Z5724 u96 96),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2318 109),Z7086,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3043⟩,⟨⟨(R u78 Z503 78),(R Z4704 u112 112),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1733,(R Z5827 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2549 113),Z7555,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3339⟩,⟨⟨(R u84 Z970 84),Z5526,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u109 Z1906 109),Z6200,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2743,Z3811⟩,⟨⟨Z1175,(R Z5630 u103 103),Z1175,Z1175⟩,⟨Z2178,Z6596,Z2178,Z2178⟩,(R Z2888 u128 128),(R Z4427 u96 96)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4588,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u29 Z1483 29),(R (R Z5745 u96 96) u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7169 u64 64) u128 128),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3080⟩,⟨⟨(R u12 Z574 12),Z5419,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1799,(R Z5853 u112 112),Z1799,Z1799⟩,⟨(R u49 Z2587 49),(R (R Z7681 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3531⟩,⟨⟨(R u84 Z1031 84),Z5552,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1973 u104 104),Z6280,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2775,Z3866⟩,⟨⟨Z1201,(R Z5662 u96 96),Z1201,Z1201⟩,⟨Z2212,Z6692,Z2212,Z2212⟩,Z2959,Z4459⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4502,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1304,Z5691,Z1304,Z1304⟩,⟨(R u12 Z2249 12),(R (R Z6855 u64 64) u128 128),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z2993⟩,⟨⟨(R u8 Z303 8),(R Z4639 u103 103),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5793 u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2500 49),(R (R Z7361 u64 64) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5459 u96 96) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u40 Z1829 40),Z6008,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R Z2653 u20 20),Z3649⟩,⟨⟨Z1116,Z5592,Z1116,Z1116⟩,⟨(R u40 (R u8 Z2046 8) 40),Z6467,(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,Z2815,(R Z4328 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4522 u96 96) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1359 u92 92),(R Z5708 u96 96),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z7008 u64 64) u128 128),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3026⟩,⟨⟨Z406,Z4672,Z406,Z406⟩,⟨(R u93 Z1594 93),Z5814,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2519 113),Z7522,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3255⟩,⟨⟨Z927,(R Z5500 u112 112),Z927,Z927⟩,⟨Z1858,Z6136,Z1858,Z1858⟩,(R u84 Z2673 84),Z3762⟩,⟨⟨Z1146,(R Z5617 u103 103),Z1146,Z1146⟩,⟨Z2154,Z6556,Z2154,Z2154⟩,Z2844,(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4551 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u28 Z1417 28),(R (R Z5728 u96 96) u103 103),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u109 Z2323 109),Z7092,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3048⟩,⟨⟨Z512,Z4710,Z512,Z512⟩,⟨Z1749,(R (R Z5831 u103 103) u112 112),Z1749,Z1749⟩,⟨(R u113 Z2553 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3488⟩,⟨⟨Z980,Z5530,Z980,Z980⟩,⟨(R u40 Z1936 40),Z6220,(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z2755,Z3830⟩,⟨⟨Z1181,(R Z5644 u112 112),Z1181,Z1181⟩,⟨Z2184,Z6640,Z2184,Z2184⟩,(R (R Z2892 u104 104) u128 128),Z4433⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4596,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1488 93),(R Z5751 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),Z7209,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5427,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R Z1812 u103 103),(R Z5865 u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z7753 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3542⟩,⟨⟨(R (R u84 Z1039 84) u92 92),Z5558,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u40 Z1983 40),Z6368,(R u40 Z1983 40),(R u40 Z1983 40)⟩,Z2779,Z3875⟩,⟨⟨(R u8 Z1211 8),Z5668,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2223,(R (R Z6708 u64 64) u128 128),Z2223,Z2223⟩,Z2973,Z4468⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4475,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1228 84),(R Z5675 u112 112),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2235,Z6741,Z2235,Z2235⟩,Z2982⟩,⟨⟨(R u65 Z239 65),Z4616,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1495 93),(R Z5764 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2396 45),(R (R Z7264 u64 64) u128 128),(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z5438 u112 112),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1818,Z5942,Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R (R Z7793 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3617⟩,⟨⟨(R u93 Z1070 93),(R Z5567 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z2032 40),Z6416,(R u40 Z2032 40),(R u40 Z2032 40)⟩,Z2784,Z3880⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4508,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1341,Z5697,Z1341,Z1341⟩,⟨(R u12 Z2255 12),(R (R Z6883 u64 64) u128 128),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z2998⟩,⟨⟨(R u8 Z354 8),(R Z4646 u103 103),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1553,Z5799,Z1553,Z1553⟩,⟨(R u113 Z2508 113),(R (R Z7397 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3206 u128 128)⟩,⟨⟨Z883,Z5479,Z883,Z883⟩,⟨Z1834,(R (R Z6028 u64 64) u128 128),Z1834,Z1834⟩,Z2662,Z3710⟩,⟨⟨Z1128,(R Z5599 u96 96),Z1128,Z1128⟩,⟨(R u45 Z2084 45),Z6484,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2828,(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4533 u96 96) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1380,(R Z5715 u96 96),Z1380,Z1380⟩,⟨(R u45 Z2302 45),Z7039,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3032⟩,⟨⟨(R Z455 u77 77),Z4692,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5820 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z7533,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3318⟩,⟨⟨(R Z957 u20 20),(R Z5513 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1867 u104 104),Z6164,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u113 Z2708 113),Z3769⟩,⟨⟨Z1158,Z5623,Z1158,Z1158⟩,⟨Z2165,(R (R Z6568 u64 64) u128 128),Z2165,Z2165⟩,Z2853,Z4410⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4567,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u28 Z1426 28),(R Z5735 u96 96),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u45 Z2331 45),Z7114,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3054⟩,⟨⟨(R u79 Z556 79),Z4723,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1762,(R Z5836 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2558 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3498⟩,⟨⟨(R u84 Z1018 84),(R Z5538 u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1957,Z6248,Z1957,Z1957⟩,Z2768,Z3850⟩,⟨⟨Z1193,(R Z5653 u96 96),Z1193,Z1193⟩,⟨Z2189,Z6656,Z2189,Z2189⟩,(R u113 Z2933 113),Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4487,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1251 u72 72) u96 96),Z5679,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2239,(R (R Z6778 u64 64) u128 128),Z2239,Z2239⟩,Z2986⟩,⟨⟨(R u78 Z281 78),(R Z4627 u103 103),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u29 Z1501 29),(R Z5779 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7307,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z5444,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨Z1822,Z5980,Z1822,Z1822⟩,⟨(R u113 Z2616 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3633⟩,⟨⟨(R u93 Z1083 93),(R Z5578 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z2038 40),Z6436,(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z2795,Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4514 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1351,(R Z5701 u112 112),Z1351,Z1351⟩,⟨(R u12 Z2261 12),Z6947,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3006⟩,⟨⟨(R u40 (R u8 Z360 8) 40),(R Z4655 u112 112),(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R u29 Z1564 29),Z5805,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3211⟩,⟨⟨(R u84 Z920 84),(R (R Z5483 u103 103) u112 112),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1838,Z6092,Z1838,Z1838⟩,Z2666,Z3733⟩,⟨⟨Z1137,(R Z5605 u96 96),Z1137,Z1137⟩,⟨(R u109 Z2121 109),Z6533,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2836 u103 103),Z4362⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4538 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1408 u92 92),(R Z5721 u96 96),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2314 109),Z7082,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3037⟩,⟨⟨(R u78 Z492 78),(R Z4700 u112 112),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5824 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z7547,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3331⟩,⟨⟨(R u84 Z967 84),Z5522,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1871,Z6188,Z1871,Z1871⟩,(R u113 Z2720 113),Z3794⟩,⟨⟨Z1169,(R (R Z5627 u103 103) u112 112),Z1169,Z1169⟩,⟨Z2175,Z6584,Z2175,Z2175⟩,Z2870,Z4420⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4580,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1471 29),(R Z5740 u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2337 45),(R (R Z7157 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u28 Z3062 28)⟩,⟨⟨(R u12 Z567 12),Z4730,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1788,(R Z5846 u112 112),Z1788,Z1788⟩,⟨(R u49 Z2577 49),Z7653,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3506⟩,⟨⟨(R u84 Z1025 84),(R Z5546 u112 112),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1969,Z6268,Z1969,Z1969⟩,Z2772,Z3855⟩,⟨⟨Z1198,(R Z5659 u96 96),Z1198,Z1198⟩,⟨Z2209,Z6676,Z2209,Z2209⟩,Z2952,(R Z4452 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4496 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1287 93),(R Z5685 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2243,Z6822,Z2243,Z2243⟩,Z2990⟩,⟨⟨(R u78 Z293 78),(R Z4635 u103 103),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1507 29),(R Z5790 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2495 49),(R (R Z7319 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3158⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z5454 u96 96),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1826,Z5996,Z1826,Z1826⟩,⟨(R Z2650 u20 20),(R (R Z7839 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3641⟩,⟨⟨Z1107,Z5588,Z1107,Z1107⟩,⟨(R u40 (R u8 Z2043 8) 40),Z6456,(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,Z2805,Z4320⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4519 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1356 u92 92),Z5705,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2282,Z6977,Z2282,Z2282⟩,Z3016⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z4667,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5810 u112 112),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2516 113),Z7506,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u84 Z924 84),(R Z5489 u112 112),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1852,Z6120,Z1852,Z1852⟩,(R u84 Z2670 84),Z3758⟩,⟨⟨Z1143,(R Z5612 u112 112),Z1143,Z1143⟩,⟨Z2145,Z6544,Z2145,Z2145⟩,Z2840,Z4374⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4544 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1412,(R (R Z5725 u96 96) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2319 109),Z7088,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3044⟩,⟨⟨(R u78 Z504 78),(R Z4706 u112 112),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1734,(R (R Z5828 u103 103) u112 112),Z1734,Z1734⟩,⟨(R u113 Z2550 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3395⟩,⟨⟨(R u84 Z971 84),(R Z5527 u112 112),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u109 Z1917 109),Z6208,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2748,Z3813⟩,⟨⟨Z1177,(R Z5631 u103 103),Z1177,Z1177⟩,⟨Z2180,(R (R Z6600 u64 64) u128 128),Z2180,Z2180⟩,(R Z2889 u104 104),(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4591 u103 103),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1484 93),(R (R Z5746 u96 96) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),(R (R Z7172 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3081⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R Z5420 u96 96),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1800,(R Z5856 u112 112),Z1800,Z1800⟩,⟨(R u49 Z2588 49),(R (R Z7684 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3536⟩,⟨⟨(R u84 Z1034 84),(R Z5554 u112 112),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1974 u104 104),Z6284,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2776,Z3868⟩,⟨⟨Z1203,(R Z5664 u103 103),Z1203,Z1203⟩,⟨Z2217,Z6696,Z2217,Z2217⟩,Z2963,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4503,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1307,Z5692,Z1307,Z1307⟩,⟨Z2250,(R (R Z6868 u64 64) u128 128),Z2250,Z2250⟩,Z2994⟩,⟨⟨(R u8 Z310 8),(R Z4640 u103 103),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u93 Z1533 93),(R Z5794 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2502 49),(R (R Z7369 u64 64) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5460 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u40 Z1830 40),Z6012,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R Z2654 u20 20),Z3651⟩,⟨⟨Z1117,(R Z5593 u112 112),Z1117,Z1117⟩,⟨(R u40 (R u8 Z2048 8) 40),Z6468,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,Z2817,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4523 u96 96) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1360,(R (R Z5709 u96 96) u103 103),Z1360,Z1360⟩,⟨(R (R Z2294 u76 76) u112 112),Z7017,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3028⟩,⟨⟨(R u65 Z434 65),(R Z4675 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5815,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2521 113),Z7524,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3258 u128 128)⟩,⟨⟨Z929,(R Z5501 u112 112),Z929,Z929⟩,⟨Z1859,Z6144,Z1859,Z1859⟩,(R u84 Z2674 84),Z3763⟩,⟨⟨Z1147,Z5618,Z1147,Z1147⟩,⟨Z2156,Z6560,Z2156,Z2156⟩,(R u40 Z2846 40),(R Z4402 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4552 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R (R Z5729 u96 96) u103 103),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 Z2325 109),Z7093,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3049⟩,⟨⟨(R u12 Z522 12),Z4716,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1750,(R Z5832 u103 103),Z1750,Z1750⟩,⟨(R u113 Z2554 113),Z7573,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3489⟩,⟨⟨Z981,Z5531,Z981,Z981⟩,⟨(R u40 Z1937 40),Z6224,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2757,Z3842⟩,⟨⟨Z1184,(R Z5645 u112 112),Z1184,Z1184⟩,⟨Z2185,Z6644,Z2185,Z2185⟩,(R u49 Z2895 49),Z4435⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4599,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1489 93),(R Z5752 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2384 45),Z7213,(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5430,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R Z1813 u103 103),(R Z5866 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2602 113),(R (R Z7758 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3589⟩,⟨⟨(R (R u84 Z1040 84) u92 92),(R Z5560 u103 103),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u40 Z1984 40),Z6380,(R u40 Z1984 40),(R u40 Z1984 40)⟩,Z2780,Z3876⟩,⟨⟨(R u8 Z1215 8),Z5669,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2224,(R (R Z6712 u64 64) u128 128),Z2224,Z2224⟩,Z2975,(R Z4470 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23238 ok23238)
