import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s15411 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 6641611585233067819048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 7583670289) (lf 15638249640) (lf 94568939749420)) (node (node (lf 17043571204107) (lf 963865986091106350) (lf 17043571204107) (lf 17043571204107)) (lf 4362543129) (lf 3293455) (lf 810733698323546128)) (node (node (lf 10330573028832560971784) (lf 129751768203276) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 565315) (lf 3482023) (lf 7084261376612771282968)) (node (node (lf 127005875364007) (lf 8560118002699601379364) (lf 127005875364007) (lf 127005875364007)) (lf 14564384921) (lf 878297595318222876) (lf 7896017197248293535772))) (node (node (node (lf 4630618117) (lf 92366493712424) (lf 4630618117) (lf 4630618117)) (lf 64324987412501) (lf 16040943791) (lf 864790095440904244)) (node (node (lf 3422740499) (lf 98964368785460) (lf 3422740499) (lf 3422740499)) (lf 417835) (lf 3162407) (lf 774711497837576208)) (node (node (lf 1279072875734867988) (lf 127553416003606) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 57729259986953) (lf 3506559) (lf 810731502253277208)) (node (lf 1044936279962468488) (lf 1827031) (lf 89620667662364) (lf 963856088607408156))) (node (node (node (lf 11208302727) (lf 7896026213243641315372) (lf 11208302727) (lf 11208302727)) (lf 65424767508503) (lf 7986896983) (lf 107214598438966)) (node (node (lf 99516339626117) (lf 105561438552128) (lf 99516339626117) (lf 99516339626117)) (lf 4094009373) (lf 3506491) (lf 95663954444304)) (node (node (lf 1335331) (lf 1359910) (lf 1335331) (lf 1335331)) (lf 14161584277) (lf 117653515821072) (lf 6346391615862070296604)) (node (lf 1062952877763674276) (lf 1925283) (lf 963859941058854942) (lf 774706003769131038))) (node (node (node (lf 1006739467) (lf 7896017207143898185774) (lf 1006739467) (lf 1006739467)) (lf 1515577) (lf 1711436585126035516) (lf 13087146056)) (node (node (lf 87421443301511) (lf 1114120) (lf 87421443301511) (lf 87421443301511)) (lf 4228243487) (lf 3539287) (lf 105559559241744)) (node (node (lf 99517145063557) (lf 134153707094086) (lf 99517145063557) (lf 99517145063557)) (lf 135804653084887) (lf 878301993096364056) (lf 6641602571436743295004)) (node (lf 1071961176664227982) (lf 7449927719) (lf 92369916395560) (lf 819742001116659742)))) (node (node (node (node (lf 1138823) (lf 783718700582027304) (lf 1138823) (lf 1138823)) (lf 7583834129) (lf 16040960235) (lf 864786796906020910)) (node (node (lf 9961448974183116652550) (lf 7084369478396991160372) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 101717107974313) (lf 3375389) (lf 963856087935844368)) (node (node (lf 119309428007063) (lf 101164599672846) (lf 119309428007063) (lf 119309428007063)) (lf 1614019) (lf 3187075) (lf 756688308603781144)) (node (node (lf 8486322024707295297670) (lf 134151425392676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1558297154291384394) (lf 878301993364799516) (lf 7084369465202851627036))) (node (node (node (lf 9463472261) (lf 6715398563727063498796) (lf 9463472261) (lf 9463472261)) (lf 64324987297813) (lf 16577896691) (lf 107214464090164)) (node (node (lf 29139004497941) (lf 864791191529979958) (lf 29139004497941) (lf 29139004497941)) (lf 1548459) (lf 3309867) (lf 783720896249823248)) (node (node (lf 12617752724) (lf 9076626829067826954262) (lf 12617752724) (lf 12617752724)) (lf 12101532535098123517960) (lf 89620666875920) (lf 819738702581776408)) (node (lf 11745468587) (lf 193520556818524) (lf 756691603313459230) (lf 85770229252124))) (node (node (node (lf 13355835527) (lf 7896071249239915102252) (lf 13355835527) (lf 13355835527)) (lf 93696104730989123407855654) (lf 135805928128694) (lf 963875884313002048)) (node (node (lf 1237015) (lf 117656066457686) (lf 1237015) (lf 1237015)) (lf 12953559213) (lf 3506497) (lf 864790088797028368)) (node (node (lf 417827) (lf 127555697705016) (lf 417827) (lf 417827)) (lf 16443285653) (lf 10939662352) (lf 711654509474201628)) (node (lf 1433647) (lf 7315693605) (lf 107212987826206) (lf 7895990176750040891422))) (node (node (node (lf 93468018966667) (lf 7084369475098456277038) (lf 93468018966667) (lf 93468018966667)) (lf 35737953558569) (lf 210014640521278) (lf 117656066375747)) (node (node (lf 118207768879239) (lf 107761266884616) (lf 118207768879239) (lf 118207768879239)) (lf 12953575599) (lf 3318163) (lf 117654187327504)) (node (node (lf 8412526040113757855906) (lf 134154915053656) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 9076798002144061472918) (lf 107212585041944) (lf 774704904257503260)) (node (lf 3154485265) (lf 16040911015) (lf 810742501865848876) (lf 864777997390446622)))) (node (node (node (node (lf 1597579) (lf 810740298346299432) (lf 1597579) (lf 1597579)) (lf 92487031301390908245950482) (lf 68726792429613) (lf 95668451147822)) (node (node (lf 10671480967) (lf 7896071253637961613364) (lf 10671480967) (lf 10671480967)) (lf 101717107875993) (lf 3522845) (lf 774706000279355408)) (node (node (lf 119309428007049) (lf 101165002326036) (lf 119309428007049) (lf 119309428007049)) (lf 11953940559313576148996) (lf 3416479) (lf 774702707113295896)) (node (node (lf 7046766631) (lf 108864805060676) (lf 7046766631) (lf 7046766631)) (lf 6510321693) (lf 89620667236380) (lf 819740902410338332))) (node (node (node (lf 11074117765) (lf 783720900679024684) (lf 11074117765) (lf 11074117765)) (lf 6936804533563976614036) (lf 68727329300533) (lf 107214464319540)) (node (node (lf 99516071190675) (lf 963870384137617462) (lf 99516071190675) (lf 99516071190675)) (lf 104466222563498) (lf 3391797) (lf 963864884028997648)) (node (node (lf 1288081174635470870) (lf 127554355527716) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 16040648847) (lf 92369915805712) (lf 864774698855563288)) (node (lf 3020251173) (lf 1892581) (lf 810737553727979550) (lf 7084306415907579953182))) (node (node (node (lf 1122313) (lf 963864884700430380) (lf 1122313) (lf 1122313)) (lf 101717107957927) (lf 7986815033) (lf 105564055928896)) (node (node (lf 47832447000599) (lf 78074452492296) (lf 47832447000599) (lf 47832447000599)) (lf 12684992669) (lf 3260741) (lf 98963563118608)) (node (node (lf 1466531) (lf 1507384) (lf 1466531) (lf 1466531)) (lf 134154513055892) (lf 734172511369134104) (lf 6420223628153316507676)) (node (lf 7449468967) (lf 16443580645) (lf 774711505823563816) (lf 7084360459103108497438))) (node (node (node (lf 10537246859) (lf 819750798014988334) (lf 10537246859) (lf 10537246859)) (lf 3825655833) (lf 3219847) (lf 10939760752)) (node (node (lf 118208171532423) (lf 81373255860236) (lf 118208171532423) (lf 118208171532423)) (lf 12819226783) (lf 3473761) (lf 8322285584)) (node (node (lf 1368103) (lf 135255768875116) (lf 1368103) (lf 1368103)) (lf 6510288983) (lf 83571205759000) (lf 7084333436405832597532)) (node (lf 4362461201) (lf 1908841) (lf 864785697394393132) (lf 963857189192777758)))) (node (node (node (node (lf 1409359877) (lf 864783493874843688) (lf 1409359877) (lf 1409359877)) (lf 12282388627) (lf 1957999) (lf 95668451377198)) (node (node (lf 1140973581) (lf 963869282746941492) (lf 1140973581) (lf 1140973581)) (lf 106115288604825) (lf 3490079) (lf 963857187447488528)) (node (node (lf 7969822186296669536392) (lf 129752305074196) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 48933166964805) (lf 3359103) (lf 7895990173451506008088)) (node (lf 57728185999369) (lf 6510338079) (lf 85768349966364) (lf 864776897878818844))) (node (node (node (lf 2617319431) (lf 810742497369554988) (lf 2617319431) (lf 2617319431)) (lf 9002857884217955877012) (lf 974951) (lf 963877534855512118)) (node (node (lf 86321931657349) (lf 963875879816708160) (lf 86321931657349) (lf 86321931657349)) (lf 8389140541) (lf 3424567) (lf 810743593928343568)) (node (node (lf 122056462221454) (lf 101166210285606) (lf 122056462221454) (lf 122056462221454)) (lf 1761491) (lf 100059182293008) (lf 963853889584152600)) (node (lf 7315234853) (lf 1990887) (lf 864780749256523806) (lf 6715389548831227346974))) (node (node (node (lf 92919001325703) (lf 94566322274348) (lf 92919001325703) (lf 92919001325703)) (lf 9076653869361651925142) (lf 1693418338862694456) (lf 107215269625920)) (node (node (lf 47832447049751) (lf 101164197019656) (lf 47832447049751) (lf 47832447049751)) (lf 532543) (lf 3359063) (lf 100062001020944)) (node (node (lf 88255274378863047984037892) (lf 134153572876356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 65426780905495) (lf 774708756306296856) (lf 756690505747988508)) (node (lf 855780147877691534) (lf 16443547845) (lf 878300894658461736) (lf 810734802667208734))) (node (node (node (lf 11610988677) (lf 864786794288775214) (lf 11610988677) (lf 11610988677)) (lf 31339638497305) (lf 3449251) (lf 83571205406736)) (node (node (lf 7896026202252887867526) (lf 107761535320076) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106115624304824) (lf 3228003) (lf 6641530511643681980440)) (node (node (lf 88859811120685952352403462) (lf 1998964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6510288969) (lf 878288799225069596) (lf 783712104586002460)) (node (lf 3020234769) (lf 7047028777) (lf 94564442988588) (lf 86869741010974))))) (node (node (node (node (node (lf 1106053) (lf 6715398561528040243240) (lf 1106053) (lf 1106053)) (lf 4362412049) (lf 15638233256) (lf 810743601377476654)) (node (node (lf 25840603766799) (lf 95665028595758) (lf 25840603766799) (lf 25840603766799)) (lf 3825541145) (lf 3277077) (lf 819740897712504848)) (node (node (lf 84122774184073) (lf 134149814779916) (lf 84122774184073) (lf 84122774184073)) (lf 581699) (lf 3252619) (lf 7895918115857467949080)) (node (node (lf 6715398561535624495238) (lf 9076626836764408348708) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 14564376728) (lf 810737553593761820) (lf 810733701276532764))) (node (node (node (lf 2483200005) (lf 92367299018792) (lf 2483200005) (lf 2483200005)) (lf 31339638464533) (lf 131407344877742) (lf 878307492533633076)) (node (node (lf 10134659219) (lf 98964368916532) (lf 10134659219) (lf 10134659219)) (lf 1414164371881738282) (lf 3211559) (lf 963862685005709328)) (node (node (lf 1279072875734867980) (lf 1228822) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 57730333745221) (lf 3539327) (lf 810731503327019032)) (node (lf 1400875) (lf 14967038111) (lf 85770229014556) (lf 963856089681149980))) (node (node (node (lf 13355786375) (lf 819749696624312364) (lf 13355786375) (lf 13355786375)) (lf 65424633258023) (lf 7986667575) (lf 100066497888310)) (node (node (lf 10537312389) (lf 105561438683200) (lf 10537312389) (lf 10537312389)) (lf 8389107757) (lf 3522875) (lf 95665028186128)) (node (node (lf 303139) (lf 107764488110136) (lf 303139) (lf 303139)) (lf 16443449541) (lf 6442737680) (lf 6715326497336932417564)) (node (lf 1062944631225090188) (lf 1990851) (lf 89620801650718) (lf 774706005648179230))) (node (node (node (lf 2885804043) (lf 810743596881182766) (lf 2885804043) (lf 2885804043)) (lf 35737953558581) (lf 14020088509751603462204) (lf 8322089027)) (node (node (lf 100615985504407) (lf 9002749773083725561864) (lf 100615985504407) (lf 100615985504407)) (lf 516143) (lf 3359067) (lf 105560632983568)) (node (node (lf 99517413499013) (lf 135253218738246) (lf 99517413499013) (lf 99517413499013)) (lf 135804116066455) (lf 864780748853870616) (lf 7084324429206577840156)) (node (lf 8781505959233624260750) (lf 7986798631) (lf 107213658914856) (lf 864777994706092062)))) (node (node (node (node (lf 1335431) (lf 783718701655769128) (lf 1335431) (lf 1335431)) (lf 11216124835161132302352) (lf 1941613) (lf 95668450951214)) (node (node (lf 96217938911371) (lf 819754094670823476) (lf 96217938911371) (lf 96217938911371)) (lf 101717107974297) (lf 3391773) (lf 85768349646864)) (node (node (lf 101715094446217) (lf 134149948997646) (lf 101715094446217) (lf 101715094446217)) (lf 1630403) (lf 3219847) (lf 6641602569237720039448)) (node (node (lf 1384489) (lf 9076626837863919976486) (lf 1384489) (lf 1384489)) (lf 1827027) (lf 864776894657355804) (lf 819740898920677404))) (node (node (node (lf 10000343173) (lf 7084333445201925619756) (lf 10000343173) (lf 10000343173)) (lf 93089501971846011145191444) (lf 2007157) (lf 98966986162228)) (node (node (lf 29139004465157) (lf 864791192335286326) (lf 29139004465157) (lf 29139004465157)) (lf 1564851) (lf 3178801) (lf 810742494416699408)) (node (node (lf 12617752716) (lf 91270471270436) (lf 12617752716) (lf 12617752716)) (lf 1486246156182241290) (lf 107212852920336) (lf 819738703387082776)) (node (lf 11611234443) (lf 193520556818520) (lf 774708756708950046) (lf 85770229383196))) (node (node (node (lf 11208417415) (lf 864785692898099244) (lf 11208417415) (lf 11208417415)) (lf 93696104730989123407855638) (lf 135805122822326) (lf 105564055797824)) (node (node (lf 17044108140563) (lf 117656066588758) (lf 17044108140563) (lf 17044108140563)) (lf 12953559197) (lf 3522881) (lf 98960878764048)) (node (node (lf 1351843) (lf 129754720993336) (lf 1351843) (lf 1351843)) (lf 134154915823812) (lf 13087146000) (lf 711654510547943452)) (node (lf 3154468903) (lf 7852564549) (lf 89620801880094) (lf 783713203023888414))) (node (node (node (lf 1155085) (lf 7896026214343152943150) (lf 1155085) (lf 1155085)) (lf 35737953558553) (lf 210014103650366) (lf 117660831416406)) (node (node (lf 118209782161559) (lf 108860778528776) (lf 118209782161559) (lf 118209782161559)) (lf 12953575583) (lf 3375457) (lf 117655261069328)) (node (node (lf 8412490009117514285188) (lf 1769560) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9076798001593970114710) (lf 89620399128600) (lf 774704906136551452)) (node (lf 7583686701) (lf 16577781959) (lf 878300894926897196) (lf 864777998195752990)))) (node (node (node (node (lf 1335443) (lf 7896026211044618059816) (lf 1335443) (lf 1335443)) (lf 12282405043) (lf 15906726061) (lf 107214061436974)) (node (node (lf 11745353871) (lf 864790090944610356) (lf 11745353871) (lf 11745353871)) (lf 106115288703145) (lf 3359007) (lf 783713199668314128)) (node (node (lf 828746454143238280) (lf 107762072190996) (lf 828746454143238280) (lf 828746454143238280)) (lf 1459221259480481796) (lf 3441021) (lf 6641611576436974796824)) (node (node (lf 31338833174537) (lf 127556503011396) (lf 31338833174537) (lf 31338833174537)) (lf 8389369885) (lf 107212853280796) (lf 864776895194464284))) (node (node (node (lf 11074183301) (lf 783720901484331052) (lf 11074183301) (lf 11074183301)) (lf 9002857885867424759972) (lf 134706416615604) (lf 864791194952532022)) (node (node (lf 10268876947) (lf 100063075106870) (lf 10268876947) (lf 10268876947)) (lf 4362575925) (lf 3424565) (lf 94564442800144)) (node (node (lf 1288081174635470862) (lf 129753378816036) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 16040845455) (lf 94568939094032) (lf 864774699660869656)) (node (lf 3020251149) (lf 1990885) (lf 810734798842003486) (lf 756691603649003550))) (node (node (node (lf 22541666230281) (lf 963864885774172204) (lf 22541666230281) (lf 22541666230281)) (lf 105015777091751) (lf 7986683961) (lf 105561438289955)) (node (node (lf 30238650327059) (lf 82472499068936) (lf 30238650327059) (lf 30238650327059)) (lf 1564735) (lf 3457353) (lf 98964368424976)) (node (node (lf 1351717) (lf 108864805060676) (lf 1351717) (lf 1351717)) (lf 134154915709076) (lf 878287699444989976) (lf 6641584557038233780252)) (node (lf 7449468943) (lf 15638241477) (lf 783718705078321192) (lf 810734799177547806))) (node (node (node (lf 11610988683) (lf 7896071250339426730030) (lf 11610988683) (lf 11610988683)) (lf 35737953542185) (lf 3227907) (lf 810731499300257808)) (node (node (lf 118209782210711) (lf 90169349013516) (lf 118209782210711) (lf 118209782210711)) (lf 1581121) (lf 3490145) (lf 8322416656)) (node (node (lf 30239724216359) (lf 1933420) (lf 30239724216359) (lf 30239724216359)) (lf 53332287348761) (lf 107212585271320) (lf 783712101901647900)) (node (lf 7583834159) (lf 7584161865) (lf 107213927022636) (lf 963857189998084126)))) (node (node (node (node (lf 4630585349) (lf 963862685677174824) (lf 4630585349) (lf 4630585349)) (lf 16308953267) (lf 7584211051) (lf 107214061666350)) (node (node (lf 1140973577) (lf 963869283820683316) (lf 1140973577) (lf 1140973577)) (lf 864792845495894168) (lf 3522847) (lf 86867861291024)) (node (node (lf 972878684850651272) (lf 134150351650836) (lf 972878684850651272) (lf 972878684850651272)) (lf 57729259987013) (lf 3383707) (lf 783709904489005080)) (node (lf 828755251310133384) (lf 778327) (lf 107212853477404) (lf 864776898684125212))) (node (node (node (lf 1543626759) (lf 810742498443296812) (lf 1543626759) (lf 1543626759)) (lf 9002857885867424645268) (lf 974935) (lf 100066497658934)) (node (node (lf 99516339658901) (lf 963875880890449984) (lf 99516339658901) (lf 99516339658901)) (lf 4094074925) (lf 3277113) (lf 819750793317302288)) (node (node (lf 122058542669974) (lf 127554489745446) (lf 122058542669974) (lf 122058542669974)) (lf 1728659) (lf 100066497314832) (lf 963853890657894424)) (node (lf 7315234829) (lf 1892547) (lf 864777994370547742) (lf 7084324430306089467934))) (node (node (node (lf 756688309476966532) (lf 94566322405420) (lf 756688309476966532) (lf 756688309476966532)) (lf 9076626847213796245654) (lf 1693418338057388088) (lf 117660831105096)) (node (node (lf 84023517546404981246148614) (lf 107761266884616) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 4228309039) (lf 3408215) (lf 100063074762768)) (node (node (lf 88255274414891845003001860) (lf 1605700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 103367511432038939215151174) (lf 783715955561054232) (lf 756690506821730332)) (node (lf 1071961176664260774) (lf 16443547813) (lf 819747502097350696) (lf 7084369466302363254814))) (node (node (node (lf 11611119757) (lf 95665833705518) (lf 11611119757) (lf 11611119757)) (lf 3825639465) (lf 3514795) (lf 711654505045000208)) (node (node (lf 1253401) (lf 108861046964236) (lf 1253401) (lf 1253401)) (lf 12953567420) (lf 3260771) (lf 7084252369413516525592)) (node (node (lf 100617059377319) (lf 2015350) (lf 100617059377319) (lf 100617059377319)) (lf 53332287234073) (lf 756694358065217564) (lf 783712105391308828)) (node (lf 7583670313) (lf 15638249700) (lf 107213927219244) (lf 7895981175048344272936))))) (node (node (node (node (node (lf 1335429) (lf 7084333443002902364200) (lf 1335429) (lf 1335429)) (lf 7583834153) (lf 7449976939) (lf 878300895061114926)) (node (node (lf 25840603750411) (lf 95665833902126) (lf 25840603750411) (lf 25840603750411)) (lf 94298575369917379513745432) (lf 3211543) (lf 864776894657298448)) (node (node (lf 101715094462601) (lf 9002749775282748817420) (lf 101715094462601) (lf 101715094462601)) (lf 614467) (lf 3424633) (lf 711652310450946072)) (node (node (lf 8486285992611741450374) (lf 8560262117887677497380) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 778333) (lf 819744752848519196) (lf 810733702350274588))) (node (node (node (lf 4630683653) (lf 92367299149864) (lf 4630683653) (lf 4630683653)) (lf 64325255864357) (lf 7584211053) (lf 963869287243235380)) (node (node (lf 945853788350218387) (lf 7896071254737473241142) (lf 945853788350218387) (lf 945853788350218387)) (lf 1564861) (lf 3260711) (lf 92365419511824)) (node (node (lf 103914386137229) (lf 9076536757075279380502) (lf 103914386137229) (lf 103914386137229)) (lf 48933166948361) (lf 98966985793588) (lf 810731504132325400)) (node (lf 3154485291) (lf 1826975) (lf 107212853706780) (lf 963856090486456348))) (node (node (node (lf 10134610055) (lf 819749697698054188) (lf 10134610055) (lf 10134610055)) (lf 65424633258007) (lf 135805928259798) (lf 107214598537270)) (node (node (lf 12147990677) (lf 117655261069384) (lf 12147990677) (lf 12147990677)) (lf 8389107741) (lf 3375425) (lf 95665833492496)) (node (node (lf 319523) (lf 108863999754296) (lf 319523) (lf 319523)) (lf 14564237461) (lf 6442999824) (lf 7084261378811794538524)) (node (lf 1062952877763674252) (lf 1990819) (lf 86867861594142) (lf 6641611579735509680158))) (node (node (node (lf 5033287691) (lf 810743597954924590) (lf 5033287691) (lf 5033287691)) (lf 31339772813337) (lf 210014640652382) (lf 13087244360)) (node (node (lf 118208171548823) (lf 90169080578056) (lf 118208171548823) (lf 118208171548823)) (lf 516127) (lf 3391835) (lf 105561438289936)) (node (node (lf 125906229502117) (lf 1622086) (lf 125906229502117) (lf 125906229502117)) (lf 9076798002144061571222) (lf 963877532842246168) (lf 774704902646890524)) (node (lf 3154485289) (lf 6912794663) (lf 92369916493864) (lf 7896071241543333707806)))) (node (node (node (node (lf 1597575) (lf 783718702461075496) (lf 1597575) (lf 1597575)) (lf 1466419) (lf 68727060930661) (lf 963865988708352046)) (node (node (lf 10671480971) (lf 819754095744565300) (lf 10671480971) (lf 10671480971)) (lf 106115288719529) (lf 3440925) (lf 85770228695056)) (node (node (lf 119307280490633) (lf 135249460641806) (lf 119307280490633) (lf 119307280490633)) (lf 1728707) (lf 3375485) (lf 7895981166252251250712)) (node (node (lf 2751782949) (lf 9076897053841562697766) (lf 2751782949) (lf 2751782949)) (lf 1818834) (lf 864780749122306076) (lf 819740900531290140))) (node (node (node (lf 11074084997) (lf 7895990184446622285868) (lf 11074084997) (lf 11074084997)) (lf 93091568025198314593337364) (lf 68727329415221) (lf 107214464221236)) (node (node (lf 10182836929063844724740) (lf 963870382258569270) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1564843) (lf 3195187) (lf 819749693805658128)) (node (node (lf 103364630315148) (lf 101166076067876) (lf 103364630315148) (lf 103364630315148)) (lf 15839297676) (lf 89620801110032) (lf 7896071238244798824472)) (node (lf 11745452171) (lf 193520556802136) (lf 783715955963707422) (lf 6346436652957855711262))) (node (node (node (lf 13355901063) (lf 864785693971841068) (lf 13355901063) (lf 13355901063)) (lf 93696104703966975552176150) (lf 7986913369) (lf 105559559266368)) (node (node (lf 30238650343447) (lf 8322416736) (lf 30238650343447) (lf 30238650343447)) (lf 12685058221) (lf 3547567) (lf 963869282075574288)) (node (node (lf 1368227) (lf 134152767569976) (lf 1368227) (lf 1368227)) (lf 118761350267028) (lf 10939760656) (lf 711654511353249820)) (node (lf 3154468879) (lf 7852564517) (lf 86869740642334) (lf 783713204097630238))) (node (node (node (lf 24740957921293) (lf 819750796135940142) (lf 24740957921293) (lf 24740957921293)) (lf 4362543159) (lf 1720439936224313406) (lf 10939760736)) (node (node (lf 118208171532435) (lf 127552476479496) (lf 118208171532435) (lf 118208171532435)) (lf 12819292335) (lf 3408225) (lf 117656066375696)) (node (node (lf 8412526037914533249156) (lf 1900648) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1777753) (lf 107212585173016) (lf 6641611578635998052380)) (node (lf 3154452497) (lf 16577781927) (lf 819749701120606252) (lf 963857187447832606)))) (node (node (node (node (lf 1597587) (lf 819747497601056808) (lf 1597587) (lf 1597587)) (lf 12148170899) (lf 15906676909) (lf 95668451278894)) (node (node (lf 783713206178758790) (lf 864790092018352180) (lf 783713206178758790) (lf 783713206178758790)) (lf 106115288703129) (lf 3408159) (lf 819741997224149008)) (node (node (lf 972861642219094152) (lf 118757188632596) (lf 972861642219094152) (lf 972861642219094152)) (lf 1613957) (lf 3506557) (lf 6715398552731947221016)) (node (node (lf 2751766537) (lf 127556637229126) (lf 2751766537) (lf 2751766537)) (lf 6510338135) (lf 963859940924637212) (lf 7896071240443822080028))) (node (node (node (lf 13221798021) (lf 7084360466799689891884) (lf 13221798021) (lf 13221798021)) (lf 9002857885867424759956) (lf 2023543) (lf 864791188510081078)) (node (node (lf 99516339626131) (lf 100063880413238) (lf 99516339626131) (lf 99516339626131)) (lf 4362575917) (lf 3359031) (lf 94565516541968)) (node (node (lf 10551960982613777367054) (lf 134151425392676) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 130856783495310) (lf 95668450738192) (lf 963853888912949272)) (node (lf 7315234859) (lf 1876163) (lf 819744752982736926) (lf 756691605259616286))) (node (node (node (lf 40134926016521) (lf 963864886579478572) (lf 40134926016521) (lf 40134926016521)) (lf 7010591510958326464662) (lf 7852597305) (lf 105564056027200)) (node (node (lf 47830836371475) (lf 90169080578056) (lf 47830836371475) (lf 47830836371475)) (lf 4362592311) (lf 3244363) (lf 864791188308672528)) (node (node (lf 29140078370853) (lf 118760409858116) (lf 29140078370853) (lf 29140078370853)) (lf 1761367) (lf 878288798956634136) (lf 7084306414808068325404)) (node (lf 61026049810471) (lf 15638241445) (lf 878297596123529256) (lf 7896017198347805163550))) (node (node (node (lf 95118293049477) (lf 864786792409727022) (lf 95118293049477) (lf 95118293049477)) (lf 35737953542169) (lf 3260675) (lf 963853888912556048)) (node (node (lf 6715326495144419672198) (lf 91268860657676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4362592313) (lf 3514795) (lf 6198808653873847435288)) (node (node (lf 88859811084653856798556166) (lf 135255903092846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5973401673) (lf 734173611149213724) (lf 7895990175650529263644)) (node (lf 7583686673) (lf 7584161833) (lf 963864884028997667) (lf 86868935573534)))) (node (node (node (node (lf 1409392645) (lf 963862686750916648) (lf 1409392645) (lf 1409392645)) (lf 1482805) (lf 7584210991) (lf 819754099167117364)) (node (node (lf 1140957193) (lf 963869284625989684) (lf 1140957193) (lf 1140957193)) (lf 516157) (lf 3178789) (lf 86868935032848)) (node (node (lf 1286173) (lf 1212436) (lf 1286173) (lf 1286173)) (lf 40136939708425) (lf 3408255) (lf 783709906368053272)) (node (lf 1044936279962468516) (lf 6376054815) (lf 89620667564060) (lf 85769423749148))) (node (node (node (lf 4765048839) (lf 810742499248603180) (lf 4765048839) (lf 4765048839)) (lf 1499191) (lf 974903) (lf 107214598307894)) (node (node (lf 10537345173) (lf 963875881695756352) (lf 10537345173) (lf 10537345173)) (lf 4094074909) (lf 3359035) (lf 864786790262095888)) (node (node (lf 122058542669966) (lf 134151559610406) (lf 122058542669966) (lf 122058542669966)) (lf 14430134419) (lf 105557411520528) (lf 963853891463200792)) (node (lf 59926403915789) (lf 1892515) (lf 89620801454110) (lf 774706002158518302))) (node (node (node (lf 83572078723204) (lf 6715425586424339398702) (lf 83572078723204) (lf 83572078723204)) (lf 9076653869361651826838) (lf 1711436585663037500) (lf 6443040835)) (node (node (lf 100615582834835) (lf 108860778528776) (lf 100615582834835) (lf 100615582834835)) (lf 4228309023) (lf 3424599) (lf 100063880069136)) (node (node (lf 99517413531813) (lf 118760544075846) (lf 99517413531813) (lf 99517413531813)) (lf 103366625961301253300994070) (lf 878297595049787416) (lf 756690507627036700)) (node (lf 1071952929991475342) (lf 15369543845) (lf 864783498371137576) (lf 7896026205547059920926))) (node (node (node (lf 774704907278172292) (lf 963865984212058158) (lf 774704907278172292) (lf 774704907278172292)) (lf 3825639449) (lf 3547567) (lf 756690501989793808)) (node (node (lf 48932092846101) (lf 118756651761676) (lf 48932092846101) (lf 48932092846101)) (lf 12953567416) (lf 3285391) (lf 7895909108658213191704)) (node (node (lf 100616656707719) (lf 9002758795676143108132) (lf 100616656707719) (lf 100616656707719)) (lf 6510288921) (lf 774708756574732316) (lf 7084360458003596869660)) (node (lf 4362444817) (lf 128108541542568) (lf 94568939651116) (lf 774711501327269928))))) (node (node (node (node (node (lf 1597573) (lf 7895990182247599030312) (lf 1597573) (lf 1597573)) (lf 7583637521) (lf 7449960491) (lf 819750800632234030)) (node (node (lf 25840603750407) (lf 95665834033198) (lf 25840603750407) (lf 25840603750407)) (lf 106115288719541) (lf 3424537) (lf 85766739034128)) (node (node (lf 119307280507017) (lf 90169483231246) (lf 119307280507017) (lf 119307280507017)) (lf 680003) (lf 3449251) (lf 756688306724732952)) (node (node (lf 8486322021408760414342) (lf 9076843009546522525732) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 761939) (lf 819740898585133084) (lf 810733703155580956))) (node (node (node (lf 4630814725) (lf 6641611587432091074604) (lf 4630814725) (lf 4630814725)) (lf 64325255864341) (lf 1657386792662171752) (lf 98966986031156)) (node (node (lf 1220629) (lf 864791190456238134) (lf 1220629) (lf 1220629)) (lf 1548467) (lf 3244331) (lf 92367298560016)) (node (node (lf 10537304204) (lf 9076545764274534137878) (lf 10537304204) (lf 10537304204)) (lf 57729259970569) (lf 89620398407696) (lf 7896026202248525037592)) (node (lf 90068884478223274941366282) (lf 1585320401457348696) (lf 756694358199435294) (lf 85769423945756))) (node (node (node (lf 11208351879) (lf 819749698503360556) (lf 11208351879) (lf 11208351879)) (lf 65424633159703) (lf 135805928259766) (lf 105564055601216)) (node (node (lf 6641530511650192507012) (lf 117655261151318) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953559221) (lf 3408193) (lf 819754091852234768)) (node (node (lf 352291) (lf 118759604551736) (lf 352291) (lf 352291)) (lf 16443449493) (lf 13087014928) (lf 7895918118056491204636)) (node (lf 1062952877763625100) (lf 8929278100447367282850) (lf 89620801781790) (lf 7084333437505344225310))) (node (node (node (lf 9597722763) (lf 810743598760230958) (lf 9597722763) (lf 9597722763)) (lf 3825655861) (lf 210014640652350) (lf 117660831318102)) (node (node (lf 100615582834823) (lf 9002758780282980319240) (lf 100615582834823) (lf 100615582834823)) (lf 12953575607) (lf 3440987) (lf 6443040784)) (node (node (lf 6641602578041397330052) (lf 127557845188696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9076770979996205891734) (lf 83569326710808) (lf 7895981168451274506268)) (node (lf 4362461229) (lf 15638257831) (lf 783720904101576748) (lf 864777996316704798)))) (node (node (node (node (lf 1335435) (lf 7084360464600666636328) (lf 1335435) (lf 1335435)) (lf 3691421747) (lf 68727060930605) (lf 963877534318641198)) (node (node (lf 96217938911367) (lf 864790089333997620) (lf 96217938911367) (lf 96217938911367)) (lf 106115288719513) (lf 3490077) (lf 756691601501437968)) (node (node (lf 119309428007061) (lf 90169885884436) (lf 119309428007061) (lf 119309428007061)) (lf 1613893) (lf 3391869) (lf 774702705234247704)) (node (node (lf 2751782921) (lf 134151559610406) (lf 2751782921) (lf 2751782921)) (lf 8389402717) (lf 878307490923020316) (lf 819740901605031964))) (node (node (node (lf 10000375941) (lf 783720899605282860) (lf 10000375941) (lf 10000375941)) (lf 134702859460757) (lf 8389566517) (lf 98966986260532)) (node (node (lf 86321931657363) (lf 963870383332311094) (lf 86321931657363) (lf 86321931657363)) (lf 1466539) (lf 3277107) (lf 864785690750451728)) (node (node (lf 1302559) (lf 118758262374436) (lf 1302559) (lf 1302559)) (lf 1958111) (lf 86865915133968) (lf 864774697781821464)) (node (lf 1417261) (lf 106994141370981130044981282) (lf 878297595452440606) (lf 6715371534432717832222))) (node (node (node (lf 13356032135) (lf 864785694777147436) (lf 13356032135) (lf 13356032135)) (lf 93696104730989123407757334) (lf 7986913337) (lf 107215269396544)) (node (node (lf 47830836387863) (lf 76974940848136) (lf 47830836387863) (lf 47830836387863)) (lf 12685058205) (lf 3195205) (lf 98962489376784)) (node (node (lf 1400995) (lf 135252279214136) (lf 1400995) (lf 1400995)) (lf 134154915823764) (lf 13087244304) (lf 6346436651858344083484)) (node (lf 3154436111) (lf 6778560549) (lf 107212987924510) (lf 783713204902936606))) (node (node (node (lf 95118293049483) (lf 819750797209681966) (lf 95118293049483) (lf 95118293049483)) (lf 3825655849) (lf 3195139) (lf 13087244384)) (node (node (lf 100615985488007) (lf 78074720927756) (lf 100615985488007) (lf 100615985488007)) (lf 12819292319) (lf 3440993) (lf 7516979216)) (node (node (lf 8412526040113556504708) (lf 134156257230956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 53332287348809) (lf 89620399226904) (lf 6715398554930970476572)) (node (lf 7583686697) (lf 15503777959) (lf 864785690750451747) (lf 963857188119035934)))) (node (node (node (node (lf 7158066364012550996100) (lf 864783492264230952) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 16308936883) (lf 130307833233580) (lf 107214061568046)) (node (node (lf 9346855575561) (lf 864790092823658548) (lf 9346855575561) (lf 9346855575561)) (lf 101716973658265) (lf 3440927) (lf 864777994168942608)) (node (node (lf 972878684850667668) (lf 127553281785876) (lf 972878684850667668) (lf 972878684850667668)) (lf 1035945575395639430) (lf 3539325) (lf 7084333434206809341976)) (node (node (lf 7046766629) (lf 9076897093423981297774) (lf 7046766629) (lf 7046766629)) (lf 794719) (lf 89620667432988) (lf 864776896805077020))) (node (node (node (lf 1543577607) (lf 7896017206044386557996) (lf 1543577607) (lf 1543577607)) (lf 9002839869819446395028) (lf 974963) (lf 107214598111286)) (node (node (lf 10537312403) (lf 963875879145504832) (lf 10537312403) (lf 10537312403)) (lf 4362575901) (lf 3408183) (lf 94566321848336)) (node (node (lf 104464276177038) (lf 1343524) (lf 104464276177038) (lf 104464276177038)) (lf 12470512451469747699730) (lf 98966985670672) (lf 83570400493592)) (node (lf 3020201997) (lf 1876131) (lf 819741998096760862) (lf 6641602572536254922782))) (node (node (node (lf 79791760605869319544422404) (lf 94565516967980) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 9076653869361651925158) (lf 7852466233) (lf 105561438314560)) (node (node (lf 30238650327047) (lf 91268592222216) (lf 30238650327047) (lf 30238650327047)) (lf 4362592287) (lf 3277139) (lf 963870381587218448)) (node (node (lf 88253503491431971867082756) (lf 127556503011396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 65426781003799) (lf 756694357796782104) (lf 756690504137375772)) (node (lf 61026049777679) (lf 16443613413) (lf 810740302842593320) (lf 810734800788160542))) (node (node (node (lf 10537246853) (lf 864786793483468846) (lf 10537246853) (lf 10537246853)) (lf 4362543157) (lf 3416479) (lf 83569326358544)) (node (node (lf 7895918115861830975622) (lf 101164465455116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1441187619047702584) (lf 3539297) (lf 6420169582758764707864)) (node (node (lf 88859811120682653817520134) (lf 135256305746036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 5973401625) (lf 711654507528044572) (lf 783712103512260636)) (node (lf 4362444841) (lf 62129453998121) (lf 94568939520044) (lf 86869740879902)))) (node (node (node (node (lf 2483134469) (lf 963862687556223016) (lf 2483134469) (lf 2483134469)) (lf 31339638579237) (lf 7449960495) (lf 878301994975412276)) (node (node (lf 1543675923) (lf 98963563479092) (lf 1543675923) (lf 1543675923)) (lf 516147) (lf 3195173) (lf 86869740339216)) (node (node (lf 1279055281468375052) (lf 134150351650836) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 57730333745223) (lf 3441023) (lf 7896017195049270280216)) (node (lf 8560118005452542083208) (lf 778271) (lf 107212853608476) (lf 85770229055516))) (node (node (node (lf 10134560903) (lf 7084369473998944649260) (lf 10134560903) (lf 10134560903)) (lf 31339772796951) (lf 7986667575) (lf 100066497790006)) (node (node (lf 12147957909) (lf 105560633245760) (lf 12147957909) (lf 12147957909)) (lf 8389107765) (lf 3391803) (lf 963865983540641808)) (node (node (lf 999903581552427150) (lf 135251071254566) (lf 999903581552427150) (lf 999903581552427150)) (lf 16443449555) (lf 105564055535632) (lf 83571205996568)) (node (lf 846771849111306380) (lf 1925315) (lf 107212987498526) (lf 7895981169550786134046))) (node (node (node (lf 92368171745412) (lf 7084360467899201519662) (lf 92368171745412) (lf 92368171745412)) (lf 9076653868811560468630) (lf 1711436585662906428) (lf 13087014984)) (node (node (lf 118207768879251) (lf 127552476479496) (lf 118207768879251) (lf 118207768879251)) (lf 516151) (lf 3490135) (lf 963875879145439248)) (node (node (lf 95119098552453) (lf 127556637229126) (lf 95119098552453) (lf 95119098552453)) (lf 103367511432038939215151126) (lf 810737553325326360) (lf 6420241642551826022428)) (node (lf 1071961176664260750) (lf 7986864231) (lf 107213658783784) (lf 819742000042917918))) (node (node (node (lf 1171471) (lf 963865985285799982) (lf 1171471) (lf 1171471)) (lf 4362543145) (lf 3211529) (lf 783712100156669968)) (node (node (lf 48932092846089) (lf 127552744914956) (lf 48932092846089) (lf 48932092846089)) (lf 12953551032) (lf 3408241) (lf 702645113075236888)) (node (node (lf 100617059360903) (lf 91270471270436) (lf 100617059360903) (lf 100617059360903)) (lf 5973286937) (lf 783715955829489692) (lf 810733699665920028)) (node (lf 7583834157) (lf 128108541542568) (lf 94566321848355) (lf 774711503206318120))))))
set_option maxRecDepth 524288 in
private def p15411 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x29ce1c88a6514e327d41d44a6f80ee04b2536c13314d728041d34a5d87022972534c51913520b945288133083201fc19a4a6787420cd2532c2c100da048a531c17b03b90ab60be823a83c302ec11b41dd83c20ab40ee4a6180d6297e05e8126949f0b3c5274a5d817a0d3252dc17b038f071c0ed433d871e279a052c33d0149296617489d894af0b2c4cd4a55808e060a189c3630626095a529c41d14a30b941cf846a949f02ec0964a0f814e283a526c2e913ad130e21e820f098611a20d8c1b1045504d623689a70269292e03f8a0694931074233417f82fe06f2517c39b145d291e21d8a4585b211a2266c2e70999290e26f835e94830a3417c4a3f8a3228f61cb84fa947710742354a39842608d251bc9e108b928d621a80c9047528ce1cf84fa891f123c094802f00de02bc00b4a3182e20922517c43b08d128b60ae823294570b242814a0f885608d2504c1730491276e05f823493ab011c00b49c186e20eaa4dac2e508d2269c09949b1815204824d1c51d0e6b26b44f3451b818a04a2288c9e108bd142e22c8507832e147a281c2e905f51406221846889fb034412544fb85be10f423444f982e2076a26fc4df0a4113d61ed816889e70b9c14389a284b3032421a825889d305ec0ec416b87aa05a2018c03102d5139e111814289cb0b9c4eb44e38426096226ec0ad090612920adc10713610096012822302b5135e10982ed04b1135616689d089a7037c052444986721122267c33b01490f761ee816a805b00b40b344cd851e0be21f6c3a7094e13b21e9c3ed07a5130617582fa897f0bac09b44bd8db60364375446f80c211ba25ac2ed13a904e61d2813888cb0dc41be873487df120c000431387de0c5a0abc39b08c9050e0a1815682b7050c0ad417986020c4a0a2c14502f1126e266849a8923133424844b389ea13ca240c4e9090112be28084d2895b141c25944a78a22129a23ac51108e90e2628d83888957146c25a433789fa0cda239c4fd08e50cae281832a8793140c1e442118a1608421d7c4fb075d12a627c83ae8713138c1c444a789ca0e2219bc4d7066d0cae26a832a854713041514475897e0a8a108c4ad042111ce2578210834f12a40d343c9894e069a000c475000105de2398000807b00f40bb425b8616096a0b7c14b02dd05661e4815889430ba44ed416d829605b20b4c14b02d105ae0a5816a830705340c1431786160c5a0b3c14b02cd0fae16289b486c70fac1b141c7855e0ab412b4185802e0eec0c241c383860aa40e3447f85da2702128c251056110a61cb8a0e87cf0d6c1c484dd0a0e139a1b1c30b009a0d8c18b4175828a05d21f2c51b097a0a8a1e9c429088900ae086802b00b9013e0a6804e841705341f3417582ea082c25584a0830f05340c3438b87a60ffa00dc30100350da62458494862311fc267401b80360c420bbc14507ca05da1b3c36707160da212ec3811411096e1f58043062d08ee12d82ab04b908de11d82a7046d28a61cb82e5144f11a44fbc9a70261013e02789f686cb03941d18364944b02f41a74a239446225c161883494470ae415982b5107928864bc8229926e08a448e4a1f8146031a0b7c3dd02dd0d061a0838c943b019c03e444b885210ca1ecc42907b210ca046c08d002d06f6176825482b3050c00f81bd02b111261d0838c877311241dc844a943702dc0944189829a0fb40c449fd85d227f250cc3a50275130e29182a3099a130a50bc24b142b147c25cc507097127e617889f89427053c0d580169277269414c80c692630ba417c492b80160f1a289c213056114260a683e9078d11fe285847e89571424255450f8352076223bc50f08ee141627683a688f3144c22c819788f214120c8c191127606344984191832e06444954a11828605624d8c03f00b90cfe19f838c89930bbc4d8447185ba033409844658876119217fc4f309ea132217ec2ff054a0bf2237c00108e211ba507c3a9141b11ac505c51909d5121e283848694130ce41b243e787ce061a10dc21b056127c61098256897713f425d449f8a16127a249c9f1092511f624d83a908fa13da500ca010925281e20c81de940b05340c44a0385a2266a500c51b09d527fe06180b7002d27f60d481de93f727cc1d449f9874a024c09e44d1815a1344241c4fd090527de1f7818689b3146c26c49f5891613b24f9c9ad09d927c628d850c89bf13d426f49ef88f213724f6c2cb025527ae16489d093d312cc283848c93cf10bc15f845e92ef06a40ed4403885e10f44bb440188020ec420149e588f614524f1c06b081627424e1c2c11385278628c850c93bf14744eec9ad139d276e16482f8939f0af44e749d985320be24ebc2951345275612f82af03c5274e0a78151056127460d481c4939f0e4c217845e939b26ec17b49cb898e122e288848a9393057416681be8963144425849c7861a0e324e2c0a708560d3a4e1c393081e11824e0c213137f06a416682b0937b0e4c09049bb935a131a4dcc2cf136f02ec09449b58726117a4d9c0bf023526c6071813a935f142425044cb88fa132a4d6c5110a1d26ae26289a98a36124a4d3c521093313d424c45198a3614624d2c29313470b1c17c49a1859a07024cfc5190a3613124cec07b091f0b44095447b88f6123a4cdc0bd025126661c882b702410eb61cc82d702610eae1d683850755) (q (ReplayFast.packedGroup 6 0x14720bbcab102ee2c020c1c2c5137905de02082e705d60bf414a8293039607b40b2c86d0f961ad438d40f9879205da020c04108fe2c2455881ab02ca10643f388a701f222fc11c80cd0e5e0a5c103881882cb2c2455887e7114e0b7c02081a903be01fc5768a8681f3010423f8b091562229c5848ab103561f9c1cf82e50486193c02081a915e60b3438381df08320fa4210823914a226fc066851d07660594397818303821e5c07c81e08e0f1f9c03f8133092a13560c1899d0f2d090e5588b090082090c5778040848706243f3423985ca0e7c4fb8a50835727e4020418985ca2b220c1c2c509a901be109825480832ac4581806f0082060c3f3823915fd060e5588b0300de01040c18289114e10f44bd81ab0311060e57f8041852a0a4c14380410306012c52a88d283971ed438386b5102901be5818ab1161201bc3f381cb04730a5c144872f0d6a229a0e5cab116122bfa037cab1161221d40f68ab11612206403781ab95622c0c14488a7008a0e8c076c43d077225ea037cab1161220645848ab116060a2445388750c96193c57982cd087a072c4bd879707722c3403783a3056204ec0d580ec83970b1416d815d059a250454581cb03a2090c244850d047101be157821500dd118e28b846290132024103888291a72c1c404886d0e361f2c02980cd11a5011609d804502792c3616680c100ea04b2585c51907b92c2616682fa826f023409b4adb83ea07b44104a8b87260b141578a8b15b62722583c1ed102a2b943da8b05887a1aba581cab116052bfe57f887496070b3417c8b0190ea07d445f4aff83da206257ec0bf15f70e0408b4af795ee21b257cc39d05ca0f7406c89f695ef22cc57887de95eb0b8c5174af185c22bc2568c2c515a12bce55888c115e60a4c411820711992bbe0d4809303b12b260d481d912ee01fc20c8aef150d29560c18a55009604da037c9c900de2b22579cab105fa2302578c41d156e2bbe4d38a5095db12642908a3295d701d40df4ae9819a092a56ec0c9027511c61cf84709563146c1048ac1155e2ac446687a70352272420582b915b92b6e035840b15b508e64de83eb014e08e2051c0d10886028a56fc2b908bd29263e08ab7105d0da61b48ab6936f10f452441d583aa119a09fcadf15ce26dc56f813f15cf07f442c413f95be1ea415b81f1110a04fc23f88b4827f0b64136843d05ee131428c8a2f0a02232409f87f682c305841184ae59012020c3da4ae395c61f0256fcadf15652b8e3fa8a9d0e912b86555852295ab2b5442142598a0209640984abd82a22af256fc9b7158206a415c8ade84830b6412049b7859a26da525ca5114962a1a09fc0e5027d2b7e1048aaf15621e9c4e4840b15bb0e4c0358adb88c22b664f2824e89ab26b42458393049e1184035840b09a92b5e155823095a326b424582cd0726283c1278461055e2b4256aca330f812ade1cf8ab68483143428b824115552b4e4178a9d0eed2b0e561888295a301ac20581c4812320bc5328776811b02440464a2587020ce451242a1872611820eac2a103aa0922567c2e10265023e1c982c5159a0482045c08f011529be0608a6e959b27941f54acb817e08c2564c075002d02d605a80c1002d2b1e071813e958b09b44a84ac381061fd2560c1f10412220a045c08b002d17de2fb85fb078d2afe421826b0e1d2af610a8016937f0b344df89d3042e0f1a55dc4950f2e122c5324239885608e255cc2031571011e0ed81df008e061a55cc1fd0ff92ade0418132808301040c14ab580f61e9a559c20903fa215a558c2cd03e20824557888302ba015a557c20304122082556c2d513992aae26582f68a370b3c28d4aa981b20e740984aa7859a05745458238954b0b340628aa380f604b2532c39314c92a764e1839313ca299202bc1a9038100e601c805694770b8c51d4a5d83e21422516c33914b926c615e89b089cf0b3451640238046139a232c37908c90cde183833688e705242394211829208420d3c147034d0f260a383c886570c141954501873e2a721eec2df0a01093e162824e827f0e9409f4035806a0f720b7c03502dd2a861758a7893ff0e4415e837d074e27d40784067825204ac03389fe953f030c09641d383a6294254ec2e508d1283e1628393091626b40908a0f07d52a6e0bd81bc8a030e6c2804241873e26a428c8131048211a209fc2f1012604fa54cc397074d123e168848e952f0e541c883a684871464233824307c92a5615281c087df018400e83ee95270e74067813093fb0e641d4842909d610644d489fd00fe04ca548c3a7141611a2274c2ed09d12a3e1c3838505b210ec5218468951b038c177825495170abc153815d038127560ed81df00ce2752127c3930245093623e813281f30f5c07f40a3849e0a7c126403f807e028c08180f895130a640cd492b801a24aa012c3cf0049017e4fd8460806700cc1a940298052017a543c39f026526d61c982c508c11b8e4d582f68d6b0e7c51989a708e10fbe1f780ac8d5f0e7c4da44098812142435781eb0dc514260f381f30d69102635486c303fe1af207fc4090a11015e0c980ff00ad2a161cc8a6c95070b5c17b40f1872226c2076c0ed01e2005a540c3970722129a53fc397147a29f650583a694f70bbc1d180f3027529e61d180e5027529de1c88a6494eb0e4453289f5074d) (ReplayFast.packedGroup 6 0x27e40e242a3935214645254259838a28ac01741c5869e07143da8ae5027e12544d6804110221d644e7882283ab0acc0d841c5869e00bc02081c50eee218c44287cb139e12ac172839f0a1a26a428c8258838b07540f881c483ab01041f487d6838b071440a8748838b07143fb8af11199071617181c50fce2adc4ee8494838b0b241c982bd05c6010415182af049e26f457b806b038a2adc55d82670a1a083c0ea434f895a01041a7877710c621d444282b708cd0d3e0f880410f2e224c46082bd139e0e4c28685150a3211ec57a89bd136222e4053872f06720e041a7834d07b20d9226ac2c50a3a148c264c11f1555057e0a5814d033901e60af80790385130e16482ae896b0bac4ec422d81a208b2110c50d09120af44de822107d512b601782eb05920bea0eac43d03a912ae38d888489270e4c38241b185b206c21e4c4c50a3228ba0d1c43d0345078e4d48519027e294403f81e28767032421a84190969078e20c81e286d309dc3f341a385be099c107839f0a021abc261851f00fe068c25c8a3103b10abe1738a4084bb080426a888284b304c40648501086a10ec12e887c838f09b4445402f805e216410088cc805f00bc3b482010f4d05fe176817b051a05fc24c85210a02294421a8419038d05fe14682e5073e04fc098807f01920abc274402f805e05fc12c80411072277428e8ad484b300bc0bf87c1008220e4162825905ae0eca12cc02f02fe1f04020883909fa212c173828d06d2096455c4369805e05fc3e0882f05c2010441c8393092505fe0fe802f07920da40bf89b705d2299424482c5153a29ba157c2af15350f265328489005e13f41b483c9136e05fc146848d85da0962017c48d10b200bc0fe88c0891b00bc246876903fa1e5a246c041091a224c0fe8838891b0b14545846785b20ece4ee84c7036309dc17b411f858a2aa2048c219153500be27e804105d602441d987a911420af401788b5041e099c21e82df03620a6439f80a9023e122428c84ab03aa0f942338249110a068c20c84f8836322d416f843d1142099c4a788a1041e0af442c873f0152047c244848d07ca12b40d8402f851a010445087a907660bac1d284c90e7e02a413e802e812313f404882fc805f04f447b8911005e2872116c2df0886285c1ee40918082098414c828d045a27e404881e910c502464fc826105320a3411681e9012108b60208769108620e438782bd13d202a4107842f045913f627e87fc9577273c3eb4ab98a1a273a12cc9a90a3209641578a4a949306a44d3851d092a292a151c4910a2e279a0e2c2c50726125424c89ad08c20fac2058221038a068c15144939492124c4f34091885e024212ec3a104b91c6e1c9871b0e0b1c144e74aa9891626b44de822707d527a61c989e889fb208c0208811085e13f2545c9bf10952a1e2638a4f85aa0bda4d3c2c50726122c4d689a694970b9452549e99362299438749e385ba2aa24dfc42f08c5269e12789e308c120261c989a314650f461e88432845b27a411647058a2a11ec4d843e980822bc444f43db87260b141f4824e86972b6c40442db861a0c241a541cb937e13120d5c39f05ca04c209fc2e5150d010616d89f9008100c61678030808304fc0d588c100822b9a0d5c4f3027e1fdc45a82dd159a0a5439f839f08e210f44d3417f87b6212a09fc04102fe04fc0d58289157106ae0bf813f0082072c0d587c103fa1f9a0d5c2db05da06aa0e5c17f00822ae20d5c17b035500c605d8031149d05fe279813f8a3605fc0208abb02fe04fc0208a8b157e07f435a87e6827f010409f417f82fe0a4c14a804103950f6e54e88be82ff05fc56683db0fbe1f9c382826b12a10f6e0bf8acd0082146c1ed8abb908607f445343db87b62afc0fe8abb08e10f6e16e884b07b61c3c15c8ad385ee26ac2384acd85b624c6163893082ff26e4020813f13ae0b6c02082e9027f04fc42588a70fce1e5c0bf8a6486bf0e1c1af43d587aa0f4411b43ef858a26f41f7824e95932acc4258201117d2afe39781fd0e1d2ae655c8abf1095077620c807f03b9072e0e581f915152afe0fc881895632b842354aaf829e05340ed49a7934e11a2545c70f0f821ad44214a6f91661fd442bc51910ae1064528485785ba26a428c8a87048a01fc1f281a303bd091616f839f0a02091409844fd89fa208a410c8570ffa0804410485783f2081c42b4a55859e29ba27ec4630eb1137e21f84fc82c3137c1ad40c1859e03040b043db957e212a018c3db006208c24a7c94f15420ee212cc39f05ca26a428c825887b708c41ed8234944f289c55b42db8a360b6a383c707105d289e24c82a293ef020c35749cb8a42126454949bf8a32140216dc2db0eee01040f4876885b7010426a89be85070a0c029810083ab0b6c28c84ab03aa0f924dfc041110a20bc54e8882936f2214569888291a726ec1f5486d874a13221b4c70705c60f241b4881595e21e9a383c7c115e2215a26ac1f503d2215a231cacd14c9108617589d687d3124423143c995c61fda048c8850eee2b34048436986d229921d9c85900da1ea2121c9cb05ed04e65578819040e22fa070c0e1027105fe24485191465039e073817e83c30b6c4db4163859a058c57541ab873e0b94109825700de05de21a80c9144d0106020817715620ba457982f10fce0bb44538a3309aa))) (q (q (ReplayFast.packedGroup 6 0x262a22ac43b13be1402228c97d031e238a1edc213050e08d21e5c213050e0b9c12a4361861625944ed831b12d90d364b48947044a24ba19fc0c9086a0d9a191c5c90106185a18cc2e90a1d0436086830b0612259418c895a863f0084337422786120c341a64179836e0f6a086c10d13b6259a086c10d06360c244aa410d86162572015c39905ba1dda010c65f06160c244ed802112a6255c190831f11b6255401583ab09da26b41f5810d022211544a1410d801a001c02e402b93960084184830b12a6197c4ed8957063e255419088db023a08740868913015200ac2b481111285043600a8007021a031a015c21d076a0f0c184822708662562010c65f13b60034191831d06320c6c4b388df067e2524010806b049e00ac2458491122e13b428b83ab07d6089c4e540218cbe0c8c18d89db0632259c18e88df067e2524006800711fe0084015815b00ba245c49080fb013e05e427683ab139608744de4179823e13444d683eb079605e219fc00d000e0d82191c65f13b60c2c006800712be0c9c19188dd12ba0cfc4a283618222017219fc65f0616276c4af832312ba253c19f845112c60d844e8494f8616276c4a7895e93b70eec1da83fa937b0ed41e1843306120c341a8832d014e102c4de818287c30a2c1f049d9828e052423a48cd85c223324eac213050e283a4e8c3bb078611124e6c2d905ed272e2a380410c5126f64f289b48cbf197c184830d05b60d3421580a7011d197e1b6865f06120eac276848b135a093c4da806b08160cb2129cad9136909461298250936f0b0c207838f08c125861658066929f11544b0492b858a27344da491186fa22d231bc43d0c6d234621d886a8c7310ec31c48b585b20e3c45a4429883a10a2466c08304992306161840f00bd09361cc838f049922fe1368a4e902b0e641d48a0b0a0100a640a8028916f0df41d5422d841e08b245ac2b915321eb427684f7135a132c56f844f05ed229e109828b13b511e623c8ade91430b24266489f85ca28ba445c39506e20e9a442c2e30f591ed615b87b481230a4404840f1857a03c2441c2e513f921d655789d486270e7c534405f871e017a026c04d0625218e16f886884870adc1214859872e28341d3484b8586117a421c38f0722169241cc2c102451ed616087b489a70f743ed4185829a0612121c243024502c605884d28e1f020c387482f88c214542598a9890470b5c549482187320b9454846918d221a4a40cc083159d2056004800300f91dde3bb83a890230e6453847fd89da0ea23c1c78311a2027447747f7858204823fac39714891f9e3ff81fd0d4d1f7e15582a5046507060a581c08faf0b6421447cb871e0e4434647c1871e0e443cf47b5858a213a3a4c47d027d05d60e881748e370e5c1d4468f856e048a0e0c14f03810c4638d868f04060c42347c7490d1d164e1bc85928eaf0de43ab43e181d601ba0bac3e102e91ec64f9845e8f5f07f42ee47ad872e2a4205ac2cf157a08d4119814b0169134e19d84d28f1b052c3c647a98f4e14d40f385328f4f07f40f885e68f2f0de445b44d3842a134a348c6bb13c61afa188c69103ee1c6a01cc31100711e360a6819a8e0f1c1c13f826d0f5d1e261cc89fa8f07026c04c88ce8eef28040984769873229ac0984759907e1b5453a87888e9307f43d6473f871e2b7a397c39905ae093238dc7b10f7607e434b470f85c22a12383c7b104de1f6a35bc26d0f711ace1cc82d714d90ad625983aa855f0ad415c86b685430e541ad40b9817200bc37782a114561a940fd86b2854300bc37786c103de1a9209dc2c5091626b412782a100d6071205cc2fd04c20a3414c802f0d9e1bbc36c867705be083c21e822d0dd20e8405c869b0a02285415740b9887a0b7c175813b13f20324360824b142a078204ac259012a0f1a03ac075017204b204ac92b00220252291c1510026002c07b825e833b0fec0ce44c181721302048c0dd0121141e283845a86970e9456e416585a22a8a09cc2d100ea2a7a017c165005e04e20b2c165005e28ac1a544fd85c62ada0b2c821005f062c0b2802f09fa0824168811d0082227c46682b3036210bc26389ad08ba102c55a89d1158113f65598164898301dc093446785721182070c08d01c2005a1d9c1a5057611d2157c20f04ca2ba212ec2e5139628ba0b2c02f08ce05944ce88bf0fce23040208893057e212c207825d114e10bc51b8a3284bb230445f884b081e1f9c578887505ca0e7c0208893057e05ec217845d0a1a26a428c813f02621404528807f076505de176817b05ca0e7c54d817704ad0596017825d14560b2c15784c105fa0a640fa816489830b2c1578af715862c143fa425d805e0b2c281825d0e0d119e4ce8ac906d30b2c260434f82f60a445464259801e002c04a41c58816070a017c04104b220443ac82bd038a00bc411834f06d2119c40c43698f6a1d641b2c2e90592292212cc02f038a09641a7804106d20b9425681c706ca1e0c450889311160b1417b899f14650d9602081c706d20b9427e82b305ee131426389a90a32122c280843d06c913f646087971012229a0e3c4fd038e224a27ec27704ce229a1b4c7490fae1f9c1b487f7057a0b6417b89bb15750d963ef8365013204fa27cc2e515a512b60bd82ed031112ae0bd82ed12ed0fa616c8ab086cb1e3412788b4869f) (ReplayFast.packedGroup 6 0x276083821f013a052c0db88d4843f0014005805c820f0984530810702a2052c565806d058e07f42c6410794c201b4130814d02a22a340a5858309f2164410f810301d6041c2ca8375125e088c48a421f857615d4130814d02a2052c0de82590afe020c0d28907043e160227cc48f14c20efc130878c89c705340a881270256040c152825489570b9c16589d2891f07e41e143c781c6111412f43c3840e17f21dfc5d100da15ea1ddc17b13e10ed621e86d887431b8c098436b84260a2c11a4067933a1b6c03388a903fa2112033ca5700ce1b6a1b0c373019e026e172876880cf1ca445982cb0252029c45b851b111a13bc24384eb1352019c3f0837d04fa040404d813e827b0dcc1d3406785d60b2c31f8045874a04f4022806686a30dcc54b433f87222a6219ac39910310cbe16c801486470984008430d891626b40c189c508bd0c2e16c87ac861308dc01a832c847f06a454a89768423028411f8211090a036a05ac50d0a2a26a423d83ef0265001e00380b481c3001c0704137800e04da046c0070119022e003808a80cf001c03342db800e21d207fc00701fd0a76003848e84d7001c5094227800e0f1a00bc007002d066e0cd83fe83af010c224831683630e3c1cb87ad074e0a743d8410d871e20ba07bc00712c1016e13584f8808f169c2d681e50b55003615b83911022048a003c05b001a001c07b830b06120e5c0d881d706da04342df8047091228b42c98227014e26620ebc2db036203dc21a81d70702043431b41d7836203dc185830d01d60daa0d8c1b103ae0b6c1b8805a85b7016c0038397148a0ad615a852083af016c0038397148a1484259865b06f20eaa0d8c00700b610ec32d8379116a19aa010c3710f59003602d8007001a008415b82db01ee0eac27584f70a32132c33080950fea06c417780e304c210d42718630801b0b6c00681d7000d0b6e16d800d0b250b6e1b6810d0c7905b615b88be800f003400340f781ee016a003c0070ad103de07b816d05b60df42a942db82da0db416d816d06da244c0628226863f1314541416d800e05b407b858f11ba001c0b680f70b1e19641c783ab09da26b44f3862306120c341a8416d81ee05b40ebc8b50b4905b645a816d0ae60a041d5851b05b20cbc27584f70a32132c51e82f703fa07c410182b30bd6181430f84ab0bb105b645a854e81ef0474003816d004217ec07b865882db0df42fd40f7850202561c88a9905fe004200ac2b30029011e4d48519075a0cfc522401584ea0bda008c2b71399001e0038361133a14aa003c007001b26741b0400780b6011c003800d0bf6210c18f837d1041003602d8007008e0cbc18583a5066a024c2fd88430bee0df4442400787760efc0b683c3076a001c04a8435008e0cbc1858015001a00440eb8335074218e407b818585ce177a008c56d0aaa2bc42ae4007808e001c21e8322800f011c02d816d000e10d417581d70b120a1c4f8400785d60d8416483bb002a00340038011140a29040c241d780b6075c45b84eb09da1464245859b07470e5c51d4323886a10ec1d141d780b615b42cf862d072e27fa0b6ca2b06c1011e1b0832f02da011c17c416d8baa075c1b082c900b60cbc1df83bb076a0c2c1e184b5012a15e40b6843b14ce183a0b6c05b02da0c8c214c2e3085105b602d8435061607d42e482e1087a10ec54286410cce0db40b641d783ae011e1b082c9065e0eec2d782e9035229642b080468b5f0d841dd800d114228120ebc1d70b5e0eec1e18aa1088916be197836105f2075c1dd83bf07860ed404a832f0616299c22242f985d225da0ebc05b065e0efc1dd83b507860be417482eb012a15e449f8975121a075c40a85ae85f30d84164832f05f225dc14c85d58bc6185c10385d48bc707d40f685e28ccb265c0e8898c8c8b0df453f4589908617ec1be8a7f0b1200843224661947a19122f9c4b3116d177e14384e286d70e841b5436180b60d842f9458185ca289a295c5df0a5515e61c887cb0b02167c57885788cbf0e5c53a45f38be61994330864f872e23022b2c2810485158614784a087470c2c18685610aca0e8c079836a863723a4475831b11d918f632f86648c7310f431c432f865e271a314c2c10376048a30dc07b037d152e16582f886470c8c2a54613904626ac54145698ad219622fdc5730042154a1b0c30906c2256a2fbc5810042186a2efc0210a9d11e613b842f086a11e21a8c0c506a1173e17f82f6863f0c7c2bc459b8b0203c430245698042163a2a3c73509d9143e15a8514880726240c6898e863f00842e74187887a25c20b6c0eb06cd016e48b805b0c9e17ec0fe854680b70efc1dd83b50786143c20186290bee05b402d831f14ae166a02dc5470bbe0c7c2cd82cb07760034003856900b6014c0c681ed11ae184c128818682db0ed40038777080605b42ef831f0b36003452b85691242151a314c4030bbe07e42a344038eee143c314866f07760ed41e1828d088e10cc201863c9243016c02988d48a1f1ddc314831f0b360b2c17c82e70a1e099c31e4777863e1dda48bc31f133a166a489c3b5078610ca47fc9e114a109460d4825091c726ec54148df85260bf246ec3b50786236e28d843287930b641e447778a36166a1edc2c707b5143e10e83b5078619bc219842f12990f2615983c90361134621e826f02e6)) (q (ReplayFast.packedGroup 6 0x794053842b0bca0314047857a804b00e41db8025077a0fea03ec039001e0b9c1528151029617b403e85db052608cc11880a70856190c062808f0b0901f617382e903ca181a01cc00f05ce0ba405486070bda027403e8039076e0f1421982c3029a052c4c7812503a223fc22e40a980fa00e400782e905ce0f041de83b7078a108c223843307820edc20b80a90bce185420781868153053421e8664813b003c17482eb0b5616b40f4852c80fb003c17585cb00fa003c173809d0bda07a429d409d801e0e7c03e82d305e6027429b8533087a099c10783b30a3a12dc0f0846d0496282412480d702e9027603e81e90c0101f600782e90c3100e600783c1076e0c7c20b83c505ce0ef422382e900720274207807c813b07ac30c4097885e16c203ec971085e10f430e405d887a190a012c29302bd003e1db83c500ba009417e80fd13a60b1c1658097086600140a5800f00fa046c10f80a9081e00e204bc02505fa274c16582c7023603f402e83bd076e05341e2814b02220a64219809d012e0d4c1c58190813b0edc1e28433000a052c007807d80fa027207ec14f02a203f416382b081fb0bf4012814f02a20ac41db83c5059610cc18f811b020e174414c80fc82370014009810b018d041e0a6814b080502a60a5862f0152168204ec1bb03722412012c05d05f60bf416582c7013a041c01240a98152046a012c3b7029a0f140a58433004a1744092c1b91311041e0a6814b063e025c0dc88e5031e25fa04ec3b7000a004c1e2814b013a24ec2198107063e06e449b410782962624083891e823706e448741078372056207ec15912350096012845080bb274c02e80fd0207062c1de83b7029a052c1fe819081fb0b2c16383b7078a052c07e857b0bae17942e88433085e040a07ec2fd05960b1c0028013127603f429b410382f224d207ec3b7078a10cc0a58a2080bb01744e9409d829a052c544405d80ba0b2c163848f000a003c03e83bf025d01761658005001e01f4163805d013a057c1e2814b1202252c499810707a217a4112896e813b0b2c16380050026052c14c893b12022464083815880bb0f041db8416807b053c0a882c9056100e6315842f0ce1009e313842f0cd900960ca818d11cd007e54182090b8d006e09d8a86800f0534002800b02a2052c12e80070856006c0128255003e08dc081805c803f007c2f48027013a097400f85e913f205442d88177004f07a43014025803e001c215825d02960b9c3ef81e280470ef40a683c5088a08ea00fc00b04ba05340a8801b000a01745468007003e056c075802305da06f2011c14b08560d3412c8023004a020c2de85c106de170a012c60b0c1a0dbc308401f84ba001c0a68151003e0952011c909044a241a00fc2e7085e0d0432a401b813a09743c6400784ba027400f800705ce0bbc1768259054a0ef41db814d0296006c0cd819e80370534002800b001e01744cd807d11ea0f344774007800e097404e818b003e053400281510296003c11e825704aa049403e88f311ea23dc00d8347068623c447c8025093a26bc01e836311f5006e00f8005001e001c092807d029e08f404e825d02a2053412b8255056223dc47a814b11e6062c47e801b11e2088c07e802701d6046c12d88fb007a128c252849f0976008c0fe8284804f15442ac84630add006e1178349143e23e40818027079e233c1928039003504961db83c511b5001e12e801f000a053c00581510296003c481894d126a01f4255800708960ac4092891b0446078e0f185e88897053449e82ef05da112a12ec09d076e0f14144843304ba25e2225c25912160f363d481cf0c11097604e8289051a0c7c12e81e287870e3c445425d851a09721a0c2ed03e2186218fc5e9085e180212ec42f03fa195210fc55f085e15ba0f1c1fd0c4105662f48559015215f204ec09d0786174204ec01f029e05440fc809d03fa177417382b1058e04be2eb85e5076e0f14219842f12050276002800f00fa07e425587ae812f175c21785e4803f123c00f8159012e07a42e9409782b2078c0978259003e01b404e806b000a002c10f8909012e020c46c857f09c6017210fc15903c604bc12c806b000a002c148805d0f05078e0ac801f013a052c0f183a5043e0a340db892c843f007c036806b04ba087c2c6425d83fa007a10fc3c1076e049c1a084170659078e0f485ac82b3007c036848f00d60ef40a683c505da27e40ac821f03c615d452f8449088a148a10fc28d05f9078e0fe815102ee0a442b1844904ba19220acc06b077e27b43d741438792160a00fc09d091e174400f8289051a17a42f882b3028605644fc85ab063e05340a781e282b3123c2e8801f051a1e9c2f8414385da1ea200fc09d02b2179c00f82ef0b5609640418908803f053404e8939029624b424783b702a208f412b8255003e12744d7821e803f007c0a18a11043a0f34225894c82b3052c04e892d029a24e424785d107820edc0a8823d05da2a6c12b821f0946127c0ac84171295087e01e8363128906f612b812b877a0f14222409d813a09840a681510256095c17382ed0f5217c2095c09d04c204ac1de83c5088a10d40a68151151a16ac07581bd13ee179a095c09d0ab2098403581510296087c13e85e9058e08c411980a7085604ac2be808f0c01087e2ac82810be1041e0dd81b71265) (ReplayFast.packedGroup 6 0x32406782cb01a20e5402484bf0a5e16dc28d8a1b13da16cc038800700a60e9c1c785cc80a70c1c18184eb09de136424382a100a610d42d4828d0559012604e804906020c0c4a9834512b9040e07b814d02060c0c183839506ba27bc27783a7071e053c2e683690cad053e07b839506060c1c1ae89ef09de2a3c1d3414d86060c1c1ca835d13de13bc1d38143871e168a081c303060e0e541ae84e1093606aa07bc59907360c0c0a185c5019e03dc081414b85de00120a1c54506d219344ce81fd0bf105061838303060a0e6c21d83e682070c1c1818102801708f4005408d815e023209bc2d9026d002e1dc800a826f0c1c181843b145e0e6c0b041038206136c1ae404380e201dc021800682030ae454140f781ee27bc28f889e80a7014c13c8100825f04bc4c9831d132904be1938321132104ae4d485190255040e1828307094d03e60a381b301f103f61768a5a81ef0e1c1c2843b06b503ce162805e81c30ae45568ade816b0e3c4d18a3c808b0b6415c88b5071e0bdc22984570a221fd2002c0050089027600280f6811b0014070408b800a04da02ec005011900e6002808a804f001414e4017800a089a003c017000b040c00383c1076e267420b814b12e624dc0dc8004800f054401c805d000e009c0a58937000a06dc0dc82530cda15bc1c8856480bb053c00380270b1a192c1c88563029a0df41cb87ad14fe27fc1d3843b0c6618842758649051229ec09785b8804f0174013858d0c9616e41cc864b029614fc32383790caa29cc1d585f1027613b2013c05d000e053c1de83b7029a052c0ce8261052e03cc01385970b060acc05a4027852e098407e82b70cda009c04e40fd856e03cc13080b5816a0bda079c297052216d431d861d01fa190a02ec3bd078a0504223897b01e605040a5805d126e00140db81b904a5002e21f897a800f050c00382d900160b7c31940078016001c16c853e829f053c2ee81518286002a0a7c1430ba207f42984143835e00120a0c3bd029a0f140a882ef14f20f1a01cc0390b1904be28c89a9073e04bc098405d877a0f14223805d12f504d621d897a825f28d42804033806a00ca092c43b145e0ddc283405587ee0154194411b851e0ee2084c0f113ea0d4207ac44d0fe903961cb8a46818f0994116409780ce1e3a01ec27109bd008e4e0801f89d6146444f401b871e1a9c1c783910eba20944ce82010ffd004e2e783a6800b046c00280130592053c0a581bf00f6006c30c854d03ea19c200dc14f02960b240df806b0382102c129857f0a5207d42ce4013800a004c00d861501ea14d200dc1f103e61522009c0050ca203d429f400582360014009814d029e052c32a801b047e07040e182a505a201ac0ec858d049e1224049833306620c4c2dc401b881619540a6814f0296194400d81bf054a0b440ed858d083204ec27f8109084d006e035807b04a61632009c03d0235001608d801b003e0474179814f029604bc1c98005081626d428a847b049e01ac0df82cd012e26c4072856a800b053c08e82f3000a004c0a581c3134201ac0638097049e124428b822907d5007e0a7814b00720b4430d401b823604940a8814b1406008c15b812f0276131c09a826100360504104801f0bc20d3c31f41418a620a4429d4135877a0edc0a6814b026a08240ce8530826b0ef41db814d029606742f0412f8a9a08243384125840a080c2a4411b824a046a095c1d3027d049611e83bd078a111c21e897a823717b4003853282130fcc3234107872e29c201ec2e9007903d610481f50c1103ce21e858481d7042414d4097812e1882071c36f152d025e3138039012e18740b680b5947e131204bc0390c4e18bc05a814d02a2025c17780eb043e038c12f8435025603cc26285190fe903ae31389110c5d025e01c86270c5e02d41c880f50c4e00e431780b5012e0b5c07540f5889e115c18540b58722149415b8141011e1cfc28685150a2e26a425984cb111622fc312861d01e616c416b8399004a04cc1d6803b013e02d2079c14d02a20bbc079832304a903ae1c982b702960bdc04e892b0486131c0dd813b063d0396104852680df0a241dd40398b42008c2a889110b2d008e2d080230b0a0ae401c8595117e2c2c26240398b420ae4011858505aa09b401c80c901ca15d42cb8399074100e62d080230b2e0e3c03780bf07020ef401c81d7022901be01185850b420ae42c189e70a2e132c45f40238b42008c2ca80eb01ea15d4037858301fa165a037c14d02a2052c145806f054a2b2a07ec38f057209dc47189e681eb008c53d8594804716840a68151004615d454680e305de0a2c2cb825f0b060e3c1b884788047008c1458142818b0e3c39f80a993e6222a011c355004603241ce82d70b420ae4054858304ee0e82054c151029602fc11882cd0afa07fc2ce409d91a60bda03ec377087e1162023c13f03ba294201cc3bd078a111c1b3402587320df4007c38f074d002e1e2800f05ce0ef4223807d00720ba417582d3029a002c009802505260a5407a8047073e02742e98557087a033449381cf03a204d204ec14d029610f404e855b019a24940c68926813b05340f281730ab2033449340258296003c152803902a208c411983c505ce0ef4223807d05d2053401280a9013a13442e840a9829a052c2e9843d04de262c0c68982813b)))) (q (q (ReplayFast.packedGroup 6 0x281c3eb4083829e011a002c07f0106001445d899d016f193c4244083800a0054023807f13f20e3c04180b703e221fc1cb80c2816f21cc21488ba81071e540f889f90ee901fe002805b808e050c45e4005802a001446483690e72011c3d0839300821c1444c4005800a27e400a400580b60054023807f00b600541758083000a1bf2041c397071e0ea427584ed0a32122c4d684fb0306279c1f58727014e033c38f407f85d600141cb838f010601fc16480b7075213b41be8a7f01da10a4279886a81db1e8c4ea88ae816f0e3c1cb83a909da122c0768429016d03b644d80f10f4502de3ba80f110c1020e1cb814080ff20b4214885280b70e5c39e801505d6016c44e89ff0f4a0016165800480b713cc012c0ed11610056023802501061ce43f788b90082226413a88c905720b5c1cf805b03e20fa400a88ad10fa106426289a9027e01fc53182031035020e09c839701060e3c05b83a881eb131428c80f48107011c0128083027205641cb838f0e5a22ec46083a9109213ac0d489a9054611c417688a482b31f9410487f082731fcc01280470272020a0a1c209119504e645e873d0286215409c805b116212b4101881e828707f445e4139856e0acc3d2851b1139020e02380830272050c0a7c1f1029b082443f4143919a21ca006c00d01321cba09cc7e503e21f22041c8bd03e22202012c047004a020c46487ef02720d944ce87a0827321443f787390d6a22b40bf81f9103503ce02089bf1131020e023887d0fde2bc4463402581e60e6404180250e7a1cec1c788c111061c32012c08301e600941658502804b28ac1cc804702720e3c1cc8047004a05064608a730f4504e63d28a7310a9047e4f387808107011c041899d0271020e1cb814d023e053c1c780830eea20541d4843509d613b44d4848b0356050c4d880c90281020e1c782e515e2020c542837b118905363a387f307260532079c3970e061fcc1c780f280c70a1c03140f381e60df42798a7f0fb9054620c82f8829f1c64578873a829b1f2421487f0828713f4238886a828306144304025872e0ea427589a908e200944204139872e047c1c7812b0272230443f847d09f904e64168af110a504ae3df88c10fe1047e3f9888115e2232a012c855023e0094143848d09d5047e42a8837071e151c01240ff93ce2182079c7f30faa0df406dc38f01ed0336066882d03f2201a066c1e903da1fea04ec7bf03d21f22044c84103d221aa023c047072e1ba2023c6e90dda011c34c86eb01120272061c0f3084a1f5a044c3a30a32022205bc2ff008902764fc86be81130e3c04e400f898a13ac28682f7001e115c39f4063858e084c50780c2808f011c35f808900c61b3402386bf0256131405b81d50dbd02de37680630d9a011c35f812b05ca0afc37581ef14a61074351851d0a4208e424c80c9027e01fc0e68475041a083c11086d70d120b9c146813900f6059412a80b702fa01a6003826b00d1018e02386bf00c6022635881eb0dd5018e16680470d7e1bb437581ef14a607cc20e86a30a3a1b7c11c815d052604ec34484f30dae033433a80bb15ae275a023c6ed008e1ac416180630d9a1bac0ff81fb0dbe036c351403382ce13d401940638dd607fc04486de80af084c1448176808f1bb402380570d9a0afc375811f0dbe03fc03182630dad047e03d89ec81ff06a417282ed095a0a8c35184c504e60bda02bc39f01121b7c02b86d7095a1a8c10286ea80af0ae427d899f117d011e376868902821b7c15b839f05ca011c35881a900ae1b3426a846b083203fc4d3811f054a004415184c481ff0b9424a84c7027e0bdc03f826303be0bb436b40478d12050436f82b705ca07dc07f86a313521464023817b0dae090412289b5036a0f9202bc2b7073e0b941668057134e1a8c28e8495098e11a40d582f7086a0324130826909ae1b5a0a0c68902821bb206dc2e902fe036a0a0c2e90a820b141b286b101121b3407f89a910ae023e0d5808f027d03fe1c984890a1a18a44da40db83461b5a044c931052a0a1c044867480af0b340d4815d1392015c035840b04a61bb2031c1c905ae08140ff86a30d6212b436b80630d9a057406d82cd00ae1a24205892b0dd9036e0ff86b10352081435181c9095a1b5c03186cd00f62722055c2d102ba015c0d48163139202ec14b823704620aac10a821707ae062407f82da80c70e7c16b82b3041e0fa454183a10836131406b89a907ca018c09f40898d6a1b5a031c063011212040d3408f809210bc01d8493139e023c28a809f015611ec06d824f08de1212061c4950a3a14040d5843501920612024c0c3072e01241c88307060a2a043fe413788560daa081c44d08bd012608185990092159c09b864d140617e40fe85448093040c024837f0cb904de0818a570b3101de0388077000d040e081804906f2198a081c397071e0c1c1828389013b13ac1d44049818601241c7809c81ef151c1d340498092112433440cf88560f6a061c02f0a8902a616a8012813b0e5c04e4049828201240a1859880930124054839501860c14183838f07d9030e52b81370cad02a652b81370c990126024856702820e3c2b8409d860e0c141f640498206033c024857701a2161c177834a8093040c06880cf01ee012409b80c90b7618d41778a1880a70e3c05489e680930b2c09480c3014e) (q (ReplayFast.packedGroup 6 0x50204ec4eb075502362248142800b0014081809d011a217c55080ed90da0502046c4210d7a26e43b8839110f20e5c05f8a7310560b3405b843b06e200840d8813701190276002809d10ca0e5c35c8713030e22dc2758519147a081c42e880110ce23042618826813b061c002809c81c31de43af864f0ef50276163809d072e0da437b8391075213ac2768519147a1c541098287141e1c7204ec2c70892057c04e899d016e05e40af83ab09d6146427680b7058e237c07080ed04260a1c5078887040e2032076c15b01da081c40140e1816e03843bd409d813a1124163804706d205e633f87cb06a205e42768213050e283c362409d858e146c1d584ed091602741c88a770306084c1438a0f106502763bd8779013a1d7a0c3c0050206217c35e88770e2e0e5c1be88b709d613b428c8a3d040e21a440282890a361dc453a887915a220aa070c38f01fe13bc2438373058e19fc076843b0ede06c4109828701c1060e322882882f3191435d4005816e00140bac44910da037a06bc7870ec223043c2400581ae00144ce80b705c605d41d184290a420e4425988b70df105d60ba8784800b035c0c1800502f1060e06b8103030e060c0fa8722830f0da4364418381ae040c1b488351446225c44a837d02fb103c08641798ce61c8c3858725153a1be20acc3710f2d035e06b810305c605642248177804a05d61c88021887600820acc42113721a140fa879881af035c00284490a36009417183970dfe28bc0ac838f14f905ce2248173004900160b98449000905ce1b982b515e905b64d6848b058a093c0c1846100d6029c205830882c701fc041833706560fb206bc4490722009406b802507220dcc1b784290e6d05861b880d682830ee40a0897a82bf0df41b8871882b70f74437415986fa0dc437e414f83ce07cc42d4103820605260a4814710cd05260a48103028e1b120a6c629023d0526081814d016e0524552814e82930dc40a48a96829b07f4419838f0299053e0a3877a829b003c419414b8292222a081c10303e2051c369414989d6146407241038a3607c408187cb001d051e1c7800e828711941c1896a8167086405984ce8023072c008413d87ea049209dc377027500561ba8014827710ec2858af4827314641f28501086e0842056c213159500c61098030800300040564135828e05241f2412f8dea09cc37c412b858a0c32094cae11489033e04f80ce823f0e3c23340ed86e60e5c16f844301da0e1c3d640ed87ba0344076410383e607c437940ff872a04f2069c099081102d60d680d2807300e405a40f585a2052a079c05310f103b62218a4281c310ac51c84e7014e0a0c3a840df877204d206bc43b1109003e15c82d9072e22d4022800f098e14644d681030fe9023e4e7850d1352023a069c2ed0a25033615482a2813b143c4db409981320272005c355001501ce1598072816f112401240b5835213a2037c2ed00dd01f6138807c815f0e3c15c801281570e4415b80128003120c000409d813a21dc100882a813b07d40f4884c8133082452e81fd1061005e10d801680e70afc15e879a80d30e3c1c8879a80bb01740348073000d005e20a8413002d023616c82e310c50226097831a80b703a406f80068057037c0578116804f0e5c5394025808e009c01288550402232a012c027000a00ac16484cd004900ae013805a801b0e440064027800a011c046802701120ba4015885103f2206c14c854b01e61e82015c08d008e0014013808905d2026414c854b0055026604c87fb0402207204cc20703f2214a044c08910a207a443e408994ae02ac0448099013902ae3b381e90ee9022606682eb134a022409d87748113033417589a503d220dc05a886d0111009e0468005008e02ac01387a1016e21f44fc80d2816f0b240f6881b096a1fbc27e8041092a277444c402781560234002802713f22934164811e804f02ac0468005008e009c09c80ff016d02661cc838f1022093c04c8748804f0b2401384cd077225ec0a081ed087a204a05bc0b7100e081c43f40b783ea07b440e40ab800a295c046c0ed011a011c05b8209118e0e3c10487a3001a1fc2046c11d01da0014023808d0252035c05b82b90412080c46387f1103a0e3c16b8399015612b444d809704c6038417b80f5002504a60fe8201117503b602389f90119035e0768848811b02340a68872811b07c40fa88ba80eb0af40914027859212d2004c07505a2009c0948009011901d6168807481a71e841b287ee8057001407d804713f200ac1cc87f10f7e2a743a3402b871e04ac1d4814309da0b14539848b135a117c4f385f5030610ac41b80a707b6210416e802b01a6035c067824c823f0e3c08f89a709da0ea41d58399029d047e1c787470f12047a0a1c7a311821d9a05bc8b9000a22ec05b88b9071e26743ca81431122273c28a84b30e35050e1c782cd017e0e5c1d484eb09da14644d684fb07d604dc452413b905a26fc43040ff871e050c1cc88cd075213b44d6813b02ba03fa0a1c14309da0eac0a7c3790fd9050e4d6813b139e05743ea4141887a234209cc775119a1d1a07cc30f0651012602480f8819f01241f7400180920002041c049095101fe02483ae802b0fcc22d4005808e00bc002801503fa011a00ac005008e01fc00a808305e2024c06780ed8412214a067c38f0352) (ReplayFast.packedGroup 6 0x1eec01180248077014c05b4031806200d601180b68063005400d83970fd223043f5401b806a00c4000801b041220ea01ac0310002006c3554031806200d401bc449028100d60fe8449004a00041e486d2806300540fe81470d3d004e16c8012803b0374059401b88920f24012401582ea02da006c267087e0052003ca7b00490006006821d000e001400080d3016e058400e4001816e0dc4000400d93720232000c08d13720004006821d000e040c00e4001811a26e410e8007016e0e541d384ed09160074170876901aa13ac5428087010a003404680fb0036079c000879b0b1601fa000c7b5006e1fdc41c86530001006e170821d011a03ec00d876b116a1d8a00dc7b5006e048409185ff0001003605b8371011a295c05b8355001a0e3c1c884e50075003610e8007016e00741708769019202341638a5706aa03ec00688a7030a0f4c1e5400d85c21da406c870f0dba003429c80a0801b0b843b4870f01b21a0a003c04b006202344fc800d00b2006c00380d3001e1d3200dc0350096006c012803113f201441c781fd0d3d01461b8839500a20e9a01ac04b003600941ca8059001a00c404689f90f861d041c782b9000e0dc435b80a90f71006e01a808d13f200c40258059001a006c14b8ac50e850166046800d052e012c1c88449004a254417a8020809700c404689f9149a26e43dd874505821fac02c87e506e2012a02cc7eb072202341c08339072e04ac06787e2809f1d34460874a809b1d0452b87ba80771e4408f87a4806f26a40998135007500d60468037001900c60068031006a01344e08024806b02340068031000e13ac4d48035009e0eb40ff81fd006e12f2027c4eb006a0234006803114ae0474026804f0049013601b808c806b14644d4808d001a00c40038035006e00944f1806704121ab201bc2970702013201ac08d001a00c40038034806302340068297073200c401b8449004a016410982ed02f601bc12a843501920eb424b8371111627bc1af403780620e6401b405991160e3c1c8811f0f2100de01b8069074e11240ac4031811a003414b80bf09d626a401882f305ae0eb406481170702009407280208063003402b805909d626a4276808d001a0a5c1cc80bf01060b744f180310261020e4d6848b0122020c53b89c30db502463c889b7012d0166006805709d6146401ac03700690146275851903fa0f7434a4007852e0b3c1098091016a039c0608006809f0e6427589a913c6015c45588c1012d013605880bb059e2954096807100ee016c02c811880370bb400d404b82fa1fa2014c03b0355006e0bd83e0801b02b40064019871e0e443b5400d8a36006400689f9003600dc3e58399074e13b44d6821d011a03ec34286e50a7a0fac050842b05ba05b414586d4803702343e5869f0cf61a5c14a801b09da0cfa00dc9ad02da10ac00d40198a36003400c89f9005200de526808c806300940648afa805301440348037073200c41d384ed09e226b4257804b058629d42308755081600a43c9832d07f203e2025c399074e13b44d6821d011a03ec2f7876301420fac16e842b0eb20a2c0b640378f76197c3a24035946620fa018c79b14ea213a00dc3eb10961d02006c51b015a00343e580310732006c1d384ed091626b413f86a70cfa0534350400d8062003410181fd0e9d00c617989f906210066224801880370e641d384f7099600c408087e680330874046801b052a009414581c9077223844bd837101f625ac075810f1246247404f803706b200644b2804f1282091c1f184dd028900c61cc82d70026080c157401b811a26cc1b689f9126200c404688e112a21c1c01a81130192006c0c981991282012c4b6401b8036026a01ac0bf011900c6498808d0062084c176836d13f223844a880bf070200d40898397009a256c0648965063a1f041d384eb1352050c0c98199128225b40c083d507fd00d61a1803482871ecc1d6881681cb13ac28c80e500d1020e36e8a73108d01961d384eb135213b417288590f5a04fc0d589d9080a0f7c220835701060fb4032832a82830e3c1728021004904e651e85f30a4100d601a8345046d012e025820a826f1eac100876a823f278c4d484eb1381040e1c7814f00d101fe161807e81430b141cc8a850ed20e9c4fa803a80ff06941708399074e1da453f87ad10b204342758439086e107c20883e500fe028423940d3871e0e443a640cf86f21412062c01d000a1f1405b814910be03143b6806187220182062ca57011902ae1c78477136d018600f888a803b040c00e403b8076033c090401d800a023400e8061015602b41cc838f074e13ac4d484ed01a60b3405b811f0516229c568842b018a1dc208fc0b713c611243b78691001a21a2055c061015602b61b880b6815702ec1cc838f074e13b44d680ab10ee1b0c08f873f0406034c205842b154e202a055c399071e0e9c27689ad136e26741cc813704121aa2030c38f001e1f1a00ec08d000a007414a87cf09ca21c40a0843d1452032457e404982ba02b200ec01d06f221ea00ec08d000a01243e7887911020b5c010839113721dea000c01d0001012604680fb000a0d543e7839910f20b5c4dc877b07220adc05583a70d661da427584ed0076122c4cc868f013e007403088590272101c024413790f20e3c23b8877136e20aa081c44909e6))) (q (q (ReplayFast.packedGroup 6 0x6413b800b0041005601d8009002900ee001800b04fe006c130886d0056015c0198509059a012200fc28104fa007c005802c8053147429086af09161264014400180020ed201cc001038d00de0008542806b000436c403380021b02017c0010ddd00b600086e08057000434d402580021b3a010c0010e41007e0008892803b0004345401b80021a9200cc0010ced005e00086e6801f003c012801700320414088810b144a266c52f8a2d054e0f64052804306cd00660078025017a0e042608115024e01c402d4017801e009405e8a5f070200ac08b80e900ed005600086cf04ee1b82009c0010171003e28d8001001e00bc367400f94ae0f24001400b80020102004c001005d001600086f08007000401786e0800300144fc8003011a02dc0008005149a0b340058015001e00244d3851d098e01142694009801e000c0468005149a0024005838f016e052c3a2400f806e002e001808d000a293405b800f0722004c00a814b00161f6a00ac003000211fc002401380c202da007c0090e9a000c0008005001202dc57c847f0f21000e0468021011a006c1c780130006003c44a40038032006c00a82c5016e0e54001838f00260014104805f0752102c20684eb09da13c428c848b095e0f74127801700d60074196888f061e0c541b7805500ca203c01c87d0802b006c00c80b7072a004c36480150da1006e009800500360e4400f83970da629cc41e888313f21f62010c0b70006112416484cd01bd007e009801f1146082444b401f80261b4a00dc01300121e1a00cc01300121a043c282090ef9005e44486c704122232009c0ad0026005c1cb801907220e9c276848b135a03c44f3839707220e9c27585190e560f7405b401980260e5c06d801700121bfc09c8790802f00140018a2b016e014c05b8017152e13ac28c83dd09ee132c0ea88aa802f02dc02980b70012002c3c840138026006c00c8391003e0e4400282ed072e0e9c27584ed0a32122c07880750cf201ac0368711016e005c0ab818102a1006600c838f003f0e5c07b40198026006400481370d19006600282ed0032007c0498318803f0b2412884a0803700840094019800a06a4004874d05460272009c005072e00cc0098391074e13b424580f100360b6404a830b003221641308273086a106407e870880370e441cb83a709da122c07889ad001201cc0028733021a0fac05b843100ca27e4027401380660024016801b002608241c787aa803700cc0168009072e01cc3cd80690df604341d384ed135a117c218842d003e009400d8a7b0e8900ce05b83c9016e014c01980b7152e13ac28c8005113e2b1c3f54033816e0f2400480530f35007e004800513f2007a016c0090f961a14009c2d905660024002830b0026216421a826104ea04bc20c80fc804300142b0800280370e5c1d384eb0a3226a4172813f0356294428081350102032c1ef840502c50026025808c800b02dc01083a5072e006c01a803300760bac0048005021200b43bc80e10ef60afc02f840b071a0cec103875100f2022c077805c8077008401a801b00120014028867e806b006c010800506d200d42248025018e0264010836908920094004800501ea21a40268870806b008400d8369072e002400286bd05b209d4224804706e602bc362401b80420024002844900360084004844901d900ce0108449004a00141e48021001203cc002400982e60022018c27d02750026019800905c60084002844902ee00c437e4033804200cc43680b71542037a019c03503e2002401986fb072210a439840338066008401d8004806702dc01080050792000c0198429118500d600482e3006900260108369016e002401080530009002605b8021000a0f24004873280a30424011404f8e0204243e84035809e02da010c03500a21f343fc838f05c6008405b4051816e014401a81f5018a014c3e74051806a0e5c34e86931476148425980b707861a7a027c7cb004101361c78395056609d41b980ff02ca01ec05784ed014e0a7c25889ad045611840a981c480130024001404b933a000a019ca0300d1005e0d482c9002e27aa018c0530dfd00b6063876e803f0dcc1ca83a709ee132c0848361065e1d1200dc71900a61c7200cc2bd09da132427b40158722030a001c0b7002a006c00c83910006222c2758519113e1ef200dc0b70002000c00a801f00361eda013c809011d007e00c801f01c5006e02987c28033000c00d8a5705e60054000804d0ec20e6400c876b067a145425983a706f21d92001c0270732000c539839105ca0084011c449008d000e001838f0036009c1cc8a570002014406b40038036000c0138a57002a0004011804b0f3a1a1c15d8af10ee60ba40bf81a30f15008e00d8003004e295c1bc868d075613ac4d483350ef6006c17480cd14b1000e00d802714ae00b40018757004500b6018879c80070004027816f02ce05ac0b4802d0066000c1d88381062e0222027c0010036295c02c8401009d01663c281fb0ea5013e52b815504f607ec3ce83f91302013c1bc83811309013e3d1843b0236261a013c01b14ae005401380d3009e041c1cb8a7711821a7a013c74b004e1a72028c5470751013e1cb804e80971dfc36587d3073229ca011c397004500c61cc88c10f3d008e3ad80ab0eb9004e1cb801280371124018801b002a) (ReplayFast.packedGroup 3 0xc016843b00210056003802b003a00360318004800f005400e800d005a0adc0018033004210ec0034015803a003401682b7000600e2006c031003a003401a84f3004a00cc0178a3b0a3a26b44e78004801b008c01982df087a11a428f8197097208f40178355077200542108025001a005a00ac35505be10f411e8019002a09c401e80a300fa0344163813d024a08340b8842b00360fc414981a1125200fc11a4039805a000401080338736008a017c009005d00c64fc803280430b64094401f93f200aa00ac019006a031c012400b803200940198005085e00c2001c003002a00e4136800b00690056001801f002a)) (q (ReplayFast.packedGroup 2 0x7a001c001001e002c05b4001806e0074003802b000600d4006821d000a0e4c162800114661ad4014400d8006001c00e8035004a00ac40480048007000c1aa80070056007401b8011004a009c00240038006001c015801d008e00340128455000900360068af90069004600a8003800e00ac00e8449008e) (ReplayFast.packedGroup 1 0x12000c28d80008007004c01680250002003c00c82750566000c22480470c26)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15411 : (runProg 6 (evenMask 217) (s15411,get4 s15411 0) p15411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h80 h88 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u100 := (R u104 (R u103 (R u102 Z2057 102) 103) 104)
  have u112 := (R u104 (R u103 (R u102 Z2058 102) 103) 104)
  have u120 := (R u104 (R u103 (R u102 Z2059 102) 103) 104)
  have u72 := (R u104 (R u103 (R u102 Z2060 102) 103) 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R (R (R (R (R Z3311 u112 112) u120 120) u124 124) u126 126) u127 127)
  have u13 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u125 := (R (R (R (R Z6348 u16 16) u64 64) u80 80) u128 128)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s15411 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5327,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u24 Z1217 24),(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z4362 u126 126)⟩,⟨⟨Z302,(R Z5575 u126 126),Z302,Z302⟩,(R u60 Z1432 60),Z3388,(R Z4755 u72 72)⟩,⟨⟨(R Z591 u16 16),(R (R Z6941 u16 16) u80 80),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u49 (R u1 Z1669 1) 49),Z3830,Z4926⟩,⟨⟨Z980,Z7516,Z980,Z980⟩,(R u106 Z2272 106),Z4136,Z5121⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5408 u112 112) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1317,(R u103 Z2829 103),Z4426⟩,⟨⟨(R u1 Z420 1),(R (R Z5645 u112 112) u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u29 Z1477 29),Z3498,(R Z4784 u72 72)⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z7301 u16 16) u80 80),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,Z1828,Z3885,(R Z4986 u112 112)⟩,⟨(R Z1040 u88 88),(R u109 (R u103 Z2419 103) 109),(R Z4182 u126 126),(R Z5178 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5448,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1370,(R u63 Z3011 63),(R Z4500 u120 120)⟩,⟨⟨Z502,(R (R Z5745 u112 112) u126 126),Z502,Z502⟩,(R u29 Z1508 29),Z3595,(R (R Z4821 u72 72) u112 112)⟩,⟨⟨Z830,(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),Z830,Z830⟩,(R u106 Z2171 106),(R Z4025 u72 72),Z5058⟩,⟨(R Z1143 u88 88),(R u113 Z2517 113),Z4230,(R Z5217 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5515,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1413,(R (R Z3182 u61 61) u64 64),(R (R Z4576 u100 100) u120 120)⟩,⟨⟨Z543,(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),Z543,Z543⟩,(R u29 Z1567 29),Z3724,(R (R Z4854 u72 72) u112 112)⟩,⟨⟨Z923,(R (R Z7458 u16 16) u80 80),Z923,Z923⟩,Z2221,Z4076,Z5089⟩,⟨(R Z1199 u88 88),(R u49 Z2588 49),(R Z4298 u120 120),(R Z5254 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5335 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u24 Z1221 24),(R u113 Z2708 113),Z4378⟩,⟨⟨(R Z323 u39 39),Z5587,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1441,Z3451,(R Z4762 u72 72)⟩,⟨⟨Z601,(R (R Z7071 u16 16) u80 80),Z601,Z601⟩,(R u113 (R u65 Z1695 65) 113),Z3866,(R Z4950 u126 126)⟩,⟨⟨Z988,(R (R Z7565 u64 64) u128 128),Z988,Z988⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z4144,Z5127⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5419,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1327,(R u113 Z2921 113),(R Z4452 u112 112)⟩,⟨⟨Z471,(R Z5659 u120 120),Z471,Z471⟩,(R u93 Z1486 93),Z3524,(R Z4799 u72 72)⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u110 110),Z7351,(R (R (R Z720 u77 77) u80 80) u110 110),(R (R (R Z720 u77 77) u80 80) u110 110)⟩,(R Z1844 u40 40),(R Z3978 u72 72),(R Z4998 u120 120)⟩,⟨(R u93 Z1070 93),(R (R (R Z2459 u16 16) u40 40) u64 64),Z4191,(R (R Z5185 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5458,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1382,(R (R Z3048 u124 124) u127 127),Z4530⟩,⟨⟨Z512,(R (R Z5855 u112 112) u126 126),Z512,Z512⟩,(R u93 Z1528 93),Z3618,(R Z4827 u72 72)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7438 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u106 Z2182 106),(R (R Z4034 u72 72) u120 120),(R Z5068 u112 112)⟩,⟨Z1148,(R u49 Z2529 49),(R Z4240 u120 120),Z5229⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u101 101),Z5521,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,Z1418,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4687 u126 126)⟩,⟨⟨Z547,(R (R Z6847 u64 64) u128 128),Z547,Z547⟩,(R u93 Z1581 93),Z3756,(R (R Z4889 u72 72) u112 112)⟩,⟨⟨Z931,(R (R Z7471 u16 16) u80 80),Z931,Z931⟩,Z2240,(R Z4104 u112 112),(R Z5097 u112 112)⟩,⟨(R u24 Z1204 24),(R u113 Z2614 113),Z4318,(R Z5264 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5347 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1278,Z2752,(R Z4402 u112 112)⟩,⟨⟨(R u103 Z344 103),Z5602,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1447,Z3458,(R Z4769 u72 72)⟩,⟨⟨Z611,(R (R Z7191 u16 16) u80 80),Z611,Z611⟩,(R Z1736 u42 42),Z3875,(R Z4964 u126 126)⟩,⟨⟨(R u24 Z996 24),(R (R Z7740 u64 64) u128 128),(R u24 Z996 24),(R u24 Z996 24)⟩,(R u45 Z2333 45),(R Z4150 u100 100),(R Z5136 u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5427 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1354,Z2964,(R Z4464 u126 126)⟩,⟨⟨Z488,(R Z5696 u126 126),Z488,Z488⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),Z3564,(R Z4807 u72 72)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z7405 u16 16) u80 80),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R u103 Z2022 103),(R Z3986 u72 72),(R Z5008 u120 120)⟩,⟨(R u24 Z1096 24),(R u113 Z2506 113),Z4202,Z5197⟩⟩,⟨⟨⟨Z141,(R Z5494 u112 112),Z141,Z141⟩,Z1388,(R u60 Z3061 60),(R Z4538 u120 120)⟩,⟨⟨Z522,(R (R Z6733 u16 16) u80 80),Z522,Z522⟩,(R u93 Z1534 93),Z3637,(R (R Z4834 u72 72) u120 120)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R u106 Z2187 106) u110 110),Z4050,Z5074⟩,⟨(R u24 Z1155 24),(R u113 Z2550 113),Z4254,Z5236⟩⟩,⟨⟨⟨(R u102 Z282 102),(R Z5530 u126 126),(R u102 Z282 102),(R u102 Z282 102)⟩,(R u60 Z1423 60),Z3320,(R (R Z4714 u120 120) u126 126)⟩,⟨⟨Z556,(R (R Z6902 u16 16) u80 80),Z556,Z556⟩,(R u93 Z1593 93),Z3761,(R (R (R Z4896 u72 72) u112 112) u126 126)⟩,⟨⟨Z936,(R (R Z7481 u16 16) u80 80),Z936,Z936⟩,(R u60 Z2248 60),(R Z4115 u126 126),Z5104⟩,⟨(R u24 Z1209 24),Z2628,Z4326,(R Z5299 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5368 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u93 Z1292 93),Z2787,(R Z4414 u126 126)⟩,⟨⟨(R u24 Z356 24),(R Z5638 u112 112),(R u24 Z356 24),(R u24 Z356 24)⟩,Z1456,Z3465,(R Z4778 u72 72)⟩,⟨⟨Z615,(R (R Z7197 u16 16) u80 80),Z615,Z615⟩,Z1820,Z3880,Z4973⟩,⟨Z1009,(R u45 Z2386 45),(R Z4171 u112 112),(R Z5144 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5438 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1358,(R u63 (R u60 Z3004 60) 63),Z4492⟩,⟨⟨Z496,(R Z5738 u112 112),Z496,Z496⟩,(R u29 Z1504 29),Z3575,(R Z4813 u72 72)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z7412 u16 16) u80 80),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R u109 (R u106 Z2110 106) 109),(R Z4001 u72 72),(R Z5042 u112 112)⟩,⟨(R u24 Z1108 24),(R u113 Z2512 113),Z4210,Z5210⟩⟩,⟨⟨⟨Z175,(R (R Z5501 u112 112) u126 126),Z175,Z175⟩,Z1409,(R (R u60 Z3075 60) u64 64),(R Z4548 u126 126)⟩,⟨⟨Z531,(R (R Z6782 u16 16) u80 80),Z531,Z531⟩,(R u63 (R u29 Z1557 29) 63),Z3716,(R (R Z4844 u72 72) u112 112)⟩,⟨⟨Z906,(R (R Z7450 u16 16) u80 80),Z906,Z906⟩,Z2209,Z4062,(R Z5083 u112 112)⟩,⟨(R Z1195 u88 88),(R u113 Z2556 113),Z4264,(R Z5245 u126 126)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z5540 u126 126),(R u102 Z292 102),(R u102 Z292 102)⟩,Z1427,Z3333,(R (R Z4749 u72 72) u126 126)⟩,⟨⟨Z562,(R (R Z6936 u16 16) u80 80),Z562,Z562⟩,(R (R Z1653 u80 80) u88 88),Z3769,Z4908⟩,⟨⟨Z962,(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),Z962,Z962⟩,(R u60 Z2259 60),Z4124,(R Z5111 u120 120)⟩,⟨(R u24 Z1213 24),(R u60 Z2648 60),(R Z4351 u112 112),(R (R Z5308 u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5328,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u24 Z1218 24),(R (R (R Z2680 u100 100) u120 120) u124 124),Z4370⟩,⟨⟨Z308,(R (R Z5577 u112 112) u120 120),Z308,Z308⟩,(R u60 Z1433 60),Z3417,(R Z4756 u72 72)⟩,⟨⟨Z593,(R (R Z6943 u16 16) u80 80),Z593,Z593⟩,(R u49 (R u1 Z1675 1) 49),Z3854,Z4931⟩,⟨⟨Z983,Z7520,Z983,Z983⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),Z4138,(R Z5122 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5410 u112 112) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1321,(R (R Z2835 u120 120) u127 127),Z4428⟩,⟨⟨(R u65 Z434 65),(R (R Z5648 u120 120) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),Z3500,(R Z4793 u72 72)⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,Z1832,Z3886,(R Z4987 u120 120)⟩,⟨Z1042,(R u109 Z2421 109),(R Z4183 u126 126),(R Z5179 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5449 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1375,(R u63 Z3018 63),(R Z4506 u126 126)⟩,⟨⟨(R u106 Z503 106),(R (R Z5748 u120 120) u126 126),(R u106 Z503 106),(R u106 Z503 106)⟩,(R u29 Z1509 29),Z3596,(R (R Z4822 u72 72) u120 120)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7434 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u106 Z2176 106),(R (R Z4029 u72 72) u112 112),Z5061⟩,⟨(R Z1144 u88 88),(R u113 Z2518 113),(R Z4234 u112 112),(R Z5220 u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5516 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1414,(R Z3183 u61 61),(R (R Z4583 u100 100) u126 126)⟩,⟨⟨Z544,Z6803,Z544,Z544⟩,(R u63 (R u29 Z1568 29) 63),Z3733,(R (R Z4855 u72 72) u120 120)⟩,⟨⟨Z926,(R (R Z7459 u16 16) u80 80),Z926,Z926⟩,Z2235,Z4078,Z5091⟩,⟨Z1200,(R u49 Z2590 49),(R Z4300 u120 120),(R Z5258 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5336 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u24 Z1226 24),Z2734,(R Z4382 u100 100)⟩,⟨⟨Z340,(R Z5593 u112 112),Z340,Z340⟩,Z1442,Z3452,(R (R Z4763 u72 72) u112 112)⟩,⟨⟨Z605,(R (R Z7079 u16 16) u80 80),Z605,Z605⟩,(R u113 (R u65 Z1701 65) 113),Z3868,Z4953⟩,⟨⟨Z989,Z7586,Z989,Z989⟩,(R u109 Z2318 109),Z4145,(R Z5128 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5420,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1328,Z2946,(R Z4454 u120 120)⟩,⟨⟨Z476,(R Z5661 u126 126),Z476,Z476⟩,(R u93 Z1489 93),Z3545,(R Z4800 u72 72)⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u110 110),(R (R Z7398 u16 16) u80 80),(R (R (R Z721 u77 77) u80 80) u110 110),(R (R (R Z721 u77 77) u80 80) u110 110)⟩,(R (R Z1894 u38 38) u39 39),(R Z3980 u72 72),(R Z5000 u126 126)⟩,⟨(R u93 Z1076 93),(R (R (R Z2460 u16 16) u40 40) u64 64),Z4194,(R (R Z5188 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5459 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1383,(R (R Z3050 u124 124) u127 127),(R Z4534 u112 112)⟩,⟨⟨Z513,(R (R Z5858 u120 120) u126 126),Z513,Z513⟩,(R u93 Z1529 93),Z3619,(R (R Z4828 u72 72) u100 100)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7439 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R u106 Z2183 106) u110 110),(R (R Z4036 u72 72) u120 120),(R Z5069 u120 120)⟩,⟨(R u24 Z1149 24),(R u49 Z2530 49),(R Z4246 u126 126),(R Z5230 u112 112)⟩⟩,⟨⟨⟨Z247,Z5526,Z247,Z247⟩,Z1419,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4688 u126 126)⟩,⟨⟨Z548,(R (R Z6855 u64 64) u128 128),Z548,Z548⟩,(R u93 Z1582 93),Z3758,(R (R Z4890 u72 72) u120 120)⟩,⟨⟨Z932,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),Z932,Z932⟩,Z2241,(R Z4106 u120 120),(R Z5100 u126 126)⟩,⟨(R u24 Z1205 24),(R u113 Z2615 113),Z4320,(R Z5266 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5357,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u93 Z1281 93),(R u102 Z2770 102),(R Z4404 u112 112)⟩,⟨⟨(R u103 Z346 103),(R Z5603 u112 112),(R u103 Z346 103),(R u103 Z346 103)⟩,Z1450,Z3460,(R Z4770 u72 72)⟩,⟨⟨(R Z612 u80 80),(R (R Z7192 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R Z1737 u38 38) u42 42),Z3876,Z4966⟩,⟨⟨Z997,(R (R Z7758 u64 64) u128 128),Z997,Z997⟩,(R u45 Z2339 45),(R Z4152 u100 100),(R Z5138 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5429 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1355,(R (R Z2994 u124 124) u126 126),Z4470⟩,⟨⟨(R u106 Z489 106),(R (R Z5698 u112 112) u120 120),(R u106 Z489 106),(R u106 Z489 106)⟩,(R u29 Z1501 29),Z3566,(R (R Z4808 u72 72) u112 112)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z7406 u16 16) u80 80),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R u103 Z2023 103),(R Z3990 u72 72),(R Z5010 u126 126)⟩,⟨(R u24 Z1098 24),(R u113 Z2508 113),Z4203,(R Z5198 u100 100)⟩⟩,⟨⟨⟨Z158,(R Z5495 u120 120),Z158,Z158⟩,Z1391,(R u60 Z3062 60),(R Z4545 u126 126)⟩,⟨⟨Z524,(R (R Z6764 u16 16) u80 80),Z524,Z524⟩,Z1553,Z3656,(R (R Z4836 u72 72) u126 126)⟩,⟨⟨Z883,(R (R Z7444 u16 16) u80 80),Z883,Z883⟩,(R (R u106 Z2188 106) u110 110),Z4052,Z5075⟩,⟨(R u24 Z1158 24),(R u113 Z2551 113),Z4258,(R Z5237 u100 100)⟩⟩,⟨⟨⟨(R u102 Z283 102),Z5536,(R u102 Z283 102),(R u102 Z283 102)⟩,Z1424,Z3321,(R Z4738 u72 72)⟩,⟨⟨Z557,(R (R Z6932 u16 16) u80 80),Z557,Z557⟩,Z1606,Z3762,(R (R (R Z4899 u72 72) u120 120) u126 126)⟩,⟨⟨Z941,(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),Z941,Z941⟩,Z2249,(R Z4116 u126 126),(R Z5105 u100 100)⟩,⟨(R u24 Z1210 24),(R u60 Z2645 60),(R Z4332 u100 100),(R Z5301 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5403 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u93 Z1293 93),(R u63 Z2789 63),(R Z4416 u126 126)⟩,⟨⟨(R u24 Z359 24),(R Z5639 u120 120),(R u24 Z359 24),(R u24 Z359 24)⟩,(R Z1464 u124 124),Z3467,(R (R Z4779 u72 72) u112 112)⟩,⟨⟨(R Z617 u80 80),(R (R Z7199 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1821,Z3881,(R Z4974 u112 112)⟩,⟨(R Z1036 u88 88),(R u63 (R u45 Z2394 45) 63),(R Z4172 u112 112),(R Z5146 u126 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5439 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1359,(R u63 (R u60 Z3005 60) 63),(R Z4494 u112 112)⟩,⟨⟨Z497,(R Z5739 u120 120),Z497,Z497⟩,(R u29 Z1505 29),Z3585,(R Z4814 u72 72)⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z7417 u16 16) u80 80),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R u109 (R u106 Z2116 106) 109),(R Z4002 u72 72),(R Z5043 u120 120)⟩,⟨(R u24 Z1111 24),(R u113 Z2513 113),Z4211,Z5211⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z5504 u120 120) u126 126),(R Z188 u72 72),(R Z188 u72 72)⟩,Z1410,(R (R u60 Z3077 60) u64 64),(R Z4568 u100 100)⟩,⟨⟨Z536,(R (R Z6783 u16 16) u80 80),Z536,Z536⟩,(R u29 Z1564 29),Z3718,(R (R Z4845 u72 72) u120 120)⟩,⟨⟨Z907,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),Z907,Z907⟩,Z2210,Z4066,(R Z5084 u120 120)⟩,⟨(R Z1196 u88 88),(R u113 Z2557 113),Z4266,Z5247⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z5549 u100 100) u126 126),(R u102 Z293 102),(R u102 Z293 102)⟩,(R u60 Z1428 60),Z3337,(R Z4751 u72 72)⟩,⟨⟨Z565,(R (R Z6937 u16 16) u80 80),Z565,Z565⟩,(R (R (R Z1656 u80 80) u88 88) u128 128),Z3771,Z4910⟩,⟨⟨Z967,(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),Z967,Z967⟩,Z2260,Z4126,(R Z5113 u126 126)⟩,⟨(R u24 Z1214 24),(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z4352 u112 112),Z5321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5329,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u24 Z1219 24),(R u49 Z2682 49),Z4372⟩,⟨⟨Z314,(R (R Z5579 u112 112) u126 126),Z314,Z314⟩,Z1434,Z3424,(R Z4757 u72 72)⟩,⟨⟨Z599,Z6956,Z599,Z599⟩,(R u49 (R u1 Z1678 1) 49),Z3860,(R Z4932 u112 112)⟩,⟨⟨Z985,Z7546,Z985,Z985⟩,(R u45 Z2297 45),Z4142,(R Z5123 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5413 u120 120) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1322,(R u24 Z2844 24),Z4446⟩,⟨⟨(R Z455 u77 77),Z5657,(R Z455 u77 77),(R Z455 u77 77)⟩,(R u93 Z1484 93),Z3503,(R (R Z4794 u72 72) u112 112)⟩,⟨⟨Z714,Z7318,Z714,Z714⟩,Z1833,Z3923,(R Z4989 u126 126)⟩,⟨(R u29 Z1044 29),(R u109 (R u103 Z2423 103) 109),(R Z4184 u126 126),(R Z5181 u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5450 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1376,(R (R Z3046 u124 124) u127 127),(R Z4508 u126 126)⟩,⟨⟨(R u106 Z504 106),(R (R Z5775 u100 100) u120 120),(R u106 Z504 106),(R u106 Z504 106)⟩,(R u29 Z1510 29),Z3614,(R (R Z4824 u72 72) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7435 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u106 Z2177 106),(R (R Z4031 u72 72) u112 112),Z5062⟩,⟨(R Z1145 u88 88),(R u113 Z2519 113),(R Z4235 u112 112),Z5222⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z5517 u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1416,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4584 u100 100) u126 126)⟩,⟨⟨Z545,(R (R Z6805 u64 64) u128 128),Z545,Z545⟩,(R u63 (R u29 Z1569 29) 63),Z3735,(R (R Z4857 u72 72) u126 126)⟩,⟨⟨Z927,(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),Z927,Z927⟩,Z2238,Z4100,(R Z5092 u100 100)⟩,⟨(R u24 Z1202 24),(R u49 Z2591 49),(R Z4306 u126 126),Z5262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5338 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1254,Z2745,Z4398⟩,⟨⟨(R u103 Z341 103),(R Z5594 u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,Z1444,Z3454,(R (R Z4766 u72 72) u126 126)⟩,⟨⟨Z606,(R (R Z7080 u16 16) u80 80),Z606,Z606⟩,(R u113 (R u65 Z1705 65) 113),Z3873,Z4960⟩,⟨⟨(R u24 Z990 24),Z7630,(R u24 Z990 24),(R u24 Z990 24)⟩,(R (R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110) u125 125),Z4146,(R Z5133 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5425,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1330,Z2953,(R Z4456 u120 120)⟩,⟨⟨(R Z483 u42 42),(R Z5693 u112 112),(R Z483 u42 42),(R Z483 u42 42)⟩,(R u93 Z1490 93),Z3555,(R Z4801 u72 72)⟩,⟨⟨(R (R Z722 u77 77) u110 110),(R (R Z7400 u16 16) u80 80),(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R Z3982 u72 72),Z5006⟩,⟨(R u93 Z1082 93),(R (R (R Z2461 u16 16) u40 40) u64 64),Z4198,Z5193⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5460 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1384,(R u60 Z3055 60),(R Z4535 u112 112)⟩,⟨⟨Z518,(R (R (R Z5864 u112 112) u120 120) u126 126),Z518,Z518⟩,(R u93 Z1531 93),Z3620,(R Z4832 u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7441 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R u106 Z2184 106) u110 110),(R (R Z4042 u72 72) u126 126),(R Z5071 u126 126)⟩,⟨(R u24 Z1151 24),(R u49 Z2531 49),(R Z4247 u126 126),(R Z5231 u120 120)⟩⟩,⟨⟨⟨Z261,(R Z5527 u112 112),Z261,Z261⟩,(R u60 Z1420 60),(R u63 (R Z3237 u61 61) 63),(R (R Z4702 u112 112) u126 126)⟩,⟨⟨Z551,(R (R Z6873 u64 64) u128 128),Z551,Z551⟩,(R u93 Z1590 93),Z3759,(R (R Z4892 u72 72) u126 126)⟩,⟨⟨Z933,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),Z933,Z933⟩,Z2242,(R Z4108 u120 120),Z5102⟩,⟨(R u24 Z1207 24),(R u113 Z2616 113),Z4322,(R Z5271 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5358 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u93 Z1286 93),(R u102 Z2779 102),(R Z4406 u120 120)⟩,⟨⟨(R Z347 u72 72),(R Z5604 u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,Z1451,Z3462,(R Z4772 u72 72)⟩,⟨⟨(R Z613 u80 80),(R (R Z7195 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u106 (R u102 Z1756 102) 106),Z3878,Z4967⟩,⟨⟨(R u24 Z1001 24),(R (R Z7786 u64 64) u128 128),(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u45 Z2383 45),Z4166,Z5142⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5432,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1356,Z2999,Z4471⟩,⟨⟨Z491,(R (R Z5700 u112 112) u126 126),Z491,Z491⟩,(R u29 Z1502 29),Z3572,(R (R Z4809 u72 72) u120 120)⟩,⟨⟨(R Z750 u13 13),(R (R Z7408 u16 16) u80 80),(R Z750 u13 13),(R Z750 u13 13)⟩,(R u103 (R Z2029 u101 101) 103),(R Z3994 u72 72),(R Z5015 u100 100)⟩,⟨(R u24 Z1099 24),(R u113 Z2509 113),Z4206,(R Z5203 u112 112)⟩⟩,⟨⟨⟨Z160,(R Z5497 u126 126),Z160,Z160⟩,Z1407,(R u60 Z3067 60),(R Z4546 u126 126)⟩,⟨⟨Z525,(R (R Z6779 u16 16) u80 80),Z525,Z525⟩,(R u29 Z1554 29),Z3665,(R Z4838 u72 72)⟩,⟨⟨Z894,(R (R Z7446 u16 16) u80 80),Z894,Z894⟩,Z2189,Z4056,Z5077⟩,⟨Z1161,(R u113 Z2552 113),Z4260,Z5241⟩⟩,⟨⟨⟨Z290,(R Z5537 u112 112),Z290,Z290⟩,Z1425,Z3323,(R Z4745 u72 72)⟩,⟨⟨Z559,(R (R Z6933 u16 16) u80 80),Z559,Z559⟩,(R u24 Z1611 24),Z3763,Z4905⟩,⟨⟨Z959,(R (R Z7484 u16 16) u80 80),Z959,Z959⟩,(R u60 Z2250 60),Z4122,Z5109⟩,⟨(R u24 Z1211 24),(R u60 Z2646 60),Z4345,(R (R Z5303 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5404 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1307,(R u63 Z2796 63),Z4422⟩,⟨⟨(R u24 Z365 24),(R Z5641 u126 126),(R u24 Z365 24),(R u24 Z365 24)⟩,(R u29 Z1468 29),Z3488,(R (R Z4780 u72 72) u120 120)⟩,⟨⟨Z671,(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),Z671,Z671⟩,Z1822,Z3882,(R Z4977 u126 126)⟩,⟨(R Z1037 u88 88),(R u45 Z2395 45),(R Z4174 u120 120),(R (R Z5153 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5441 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1360,(R u63 (R u60 Z3006 60) 63),(R Z4496 u112 112)⟩,⟨⟨(R u106 Z498 106),(R Z5741 u126 126),(R u106 Z498 106),(R u106 Z498 106)⟩,(R u29 Z1506 29),Z3589,(R Z4815 u72 72)⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z7420 u16 16) u80 80),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u109 Z2122 109),(R Z4005 u72 72),(R Z5045 u126 126)⟩,⟨Z1114,(R u113 Z2514 113),(R Z4214 u100 100),(R Z5212 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z5509,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,Z1411,(R (R Z3180 u61 61) u64 64),(R (R Z4571 u100 100) u112 112)⟩,⟨⟨Z541,(R (R Z6784 u16 16) u80 80),Z541,Z541⟩,(R u29 Z1565 29),Z3719,(R (R Z4847 u72 72) u126 126)⟩,⟨⟨Z920,(R (R Z7454 u16 16) u80 80),Z920,Z920⟩,Z2211,Z4068,(R Z5086 u126 126)⟩,⟨(R Z1197 u88 88),(R u113 Z2558 113),Z4270,Z5252⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z5572 u112 112),(R Z294 u72 72),(R Z294 u72 72)⟩,(R u60 Z1429 60),Z3339,(R Z4752 u72 72)⟩,⟨⟨Z581,(R (R Z6939 u16 16) u80 80),Z581,Z581⟩,(R (R (R Z1657 u80 80) u88 88) u128 128),Z3823,Z4915⟩,⟨⟨Z970,Z7498,Z970,Z970⟩,(R u60 Z2261 60),Z4130,Z5116⟩,⟨(R u24 Z1215 24),(R (R Z2676 u120 120) u124 124),(R Z4354 u120 120),(R Z5322 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5334,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u24 Z1220 24),(R u49 Z2694 49),Z4374⟩,⟨⟨Z317,(R (R Z5582 u120 120) u126 126),Z317,Z317⟩,Z1440,Z3434,(R (R Z4758 u72 72) u100 100)⟩,⟨⟨Z600,(R (R Z7068 u16 16) u80 80),Z600,Z600⟩,(R u49 (R u1 Z1679 1) 49),Z3861,(R Z4947 u112 112)⟩,⟨⟨Z986,Z7555,Z986,Z986⟩,(R u45 Z2298 45),Z4143,(R Z5125 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5418,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1323,(R (R Z2861 u40 40) u64 64),(R Z4450 u112 112)⟩,⟨⟨Z459,(R Z5658 u112 112),Z459,Z459⟩,(R u93 Z1485 93),Z3521,(R (R Z4797 u72 72) u126 126)⟩,⟨⟨(R (R (R Z719 u77 77) u80 80) u110 110),Z7330,(R (R (R Z719 u77 77) u80 80) u110 110),(R (R (R Z719 u77 77) u80 80) u110 110)⟩,Z1834,(R Z3974 u72 72),Z4996⟩,⟨Z1065,(R (R Z2458 u16 16) u64 64),Z4190,(R (R Z5183 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5452 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1380,(R (R Z3047 u124 124) u127 127),(R Z4514 u100 100)⟩,⟨⟨Z506,(R (R Z5853 u112 112) u120 120),Z506,Z506⟩,(R u93 Z1527 93),Z3615,(R Z4826 u72 72)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7437 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u106 Z2178 106),(R (R Z4032 u72 72) u112 112),Z5067⟩,⟨(R Z1147 u88 88),(R u113 Z2521 113),(R Z4238 u120 120),Z5224⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5519 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u60 Z1417 60),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4680 u120 120)⟩,⟨⟨Z546,Z6815,Z546,Z546⟩,(R u93 Z1580 93),Z3737,(R (R (R Z4863 u72 72) u100 100) u112 112)⟩,⟨⟨Z930,(R (R Z7468 u16 16) u80 80),Z930,Z930⟩,Z2239,(R Z4103 u112 112),Z5096⟩,⟨(R u24 Z1203 24),(R u113 Z2605 113),Z4314,(R Z5263 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5341,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u29 Z1255 29),Z2749,Z4400⟩,⟨⟨Z343,(R Z5598 u100 100),Z343,Z343⟩,Z1445,Z3456,(R Z4768 u72 72)⟩,⟨⟨Z607,(R (R Z7188 u16 16) u80 80),Z607,Z607⟩,Z1712,Z3874,(R Z4961 u112 112)⟩,⟨⟨(R u24 Z995 24),(R (R Z7631 u64 64) u128 128),(R u24 Z995 24),(R u24 Z995 24)⟩,(R u45 Z2332 45),Z4148,(R Z5134 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5426 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1352,(R u60 Z2959 60),(R Z4462 u126 126)⟩,⟨⟨Z486,(R Z5694 u120 120),Z486,Z486⟩,(R u93 Z1493 93),Z3559,(R Z4802 u72 72)⟩,⟨⟨Z724,(R (R Z7404 u16 16) u80 80),Z724,Z724⟩,(R u104 (R u103 Z2011 103) 104),(R Z3983 u72 72),(R Z5007 u112 112)⟩,⟨Z1095,(R u49 Z2505 49),Z4200,Z5196⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5462 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1385,(R u60 Z3056 60),(R Z4536 u112 112)⟩,⟨⟨Z519,(R (R Z6716 u16 16) u80 80),Z519,Z519⟩,(R u93 Z1532 93),Z3633,(R (R Z4833 u72 72) u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7442 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R u106 Z2185 106) u110 110),(R (R Z4044 u72 72) u126 126),Z5073⟩,⟨(R u24 Z1154 24),(R u49 Z2532 49),(R Z4248 u126 126),(R Z5233 u126 126)⟩⟩,⟨⟨⟨Z281,(R Z5528 u120 120),Z281,Z281⟩,(R u60 Z1422 60),Z3319,(R (R Z4704 u112 112) u126 126)⟩,⟨⟨Z555,(R (R Z6886 u16 16) u80 80),Z555,Z555⟩,(R u93 Z1591 93),Z3760,(R (R (R Z4894 u72 72) u112 112) u120 120)⟩,⟨⟨Z934,(R (R Z7480 u16 16) u80 80),Z934,Z934⟩,Z2247,(R Z4114 u126 126),Z5103⟩,⟨(R u24 Z1208 24),(R u113 Z2617 113),Z4325,(R Z5298 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5363 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u93 Z1287 93),(R (R Z2782 u120 120) u126 126),(R Z4408 u120 120)⟩,⟨⟨Z354,(R Z5606 u126 126),Z354,Z354⟩,Z1453,Z3463,(R Z4773 u72 72)⟩,⟨⟨(R Z614 u80 80),(R (R Z7196 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,(R Z1815 u100 100),Z3879,Z4968⟩,⟨⟨(R u24 Z1002 24),Z7849,(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R u63 (R u45 Z2385 45) 63),(R Z4170 u112 112),(R Z5143 u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5437,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1357,(R u63 (R u60 Z3000 60) 63),(R Z4476 u100 100)⟩,⟨⟨(R u106 Z492 106),(R Z5711 u100 100),(R u106 Z492 106),(R u106 Z492 106)⟩,(R u29 Z1503 29),Z3574,(R (R Z4811 u72 72) u126 126)⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R Z2107 u42 42),(R Z3998 u72 72),(R (R Z5017 u100 100) u120 120)⟩,⟨(R u24 Z1107 24),(R u113 Z2510 113),Z4207,Z5209⟩⟩,⟨⟨⟨Z165,(R (R Z5499 u112 112) u120 120),Z165,Z165⟩,Z1408,(R u60 Z3068 60),(R Z4547 u126 126)⟩,⟨⟨Z529,(R (R Z6780 u16 16) u80 80),Z529,Z529⟩,(R u29 Z1556 29),Z3703,(R Z4843 u72 72)⟩,⟨⟨Z904,(R (R Z7447 u16 16) u80 80),Z904,Z904⟩,Z2205,Z4058,(R Z5078 u100 100)⟩,⟨Z1167,(R u113 Z2553 113),Z4262,(R Z5242 u112 112)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z5538 u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,(R u60 Z1426 60),Z3331,(R (R Z4746 u72 72) u112 112)⟩,⟨⟨Z560,(R (R Z6935 u16 16) u80 80),Z560,Z560⟩,(R (R Z1629 u16 16) u64 64),Z3764,Z4907⟩,⟨⟨Z960,(R (R Z7486 u16 16) u80 80),Z960,Z960⟩,(R u60 Z2252 60),Z4123,(R Z5110 u112 112)⟩,⟨(R u24 Z1212 24),Z2647,(R Z4350 u112 112),(R (R Z5305 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5406 u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1309,(R u63 Z2802 63),Z4424⟩,⟨⟨(R u1 Z408 1),(R (R Z5643 u112 112) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u29 Z1473 29),Z3489,(R (R Z4782 u72 72) u126 126)⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z7291 u64 64) u128 128),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,Z1826,Z3883,Z4985⟩,⟨Z1039,(R u63 (R u45 Z2398 45) 63),(R Z4176 u120 120),(R (R Z5155 u100 100) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5443,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1363,(R u60 Z3009 60),(R Z4498 u120 120)⟩,⟨⟨(R u106 Z501 106),(R (R Z5743 u112 112) u120 120),(R u106 Z501 106),(R u106 Z501 106)⟩,(R u29 Z1507 29),Z3591,(R Z4820 u72 72)⟩,⟨⟨(R Z776 u77 77),(R (R Z7421 u16 16) u80 80),(R Z776 u77 77),(R Z776 u77 77)⟩,(R u106 Z2165 106),(R Z4006 u72 72),(R (R Z5049 u112 112) u126 126)⟩,⟨(R Z1142 u88 88),(R u113 Z2516 113),(R Z4216 u100 100),Z5216⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z5510,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,Z1412,(R (R Z3181 u61 61) u64 64),(R (R Z4572 u100 100) u112 112)⟩,⟨⟨Z542,(R (R Z6787 u16 16) u80 80),Z542,Z542⟩,(R u63 (R u29 Z1566 29) 63),Z3722,(R Z4853 u72 72)⟩,⟨⟨Z921,(R (R Z7455 u16 16) u80 80),Z921,Z921⟩,Z2212,Z4070,Z5088⟩,⟨(R Z1198 u88 88),(R u49 Z2586 49),(R Z4296 u112 112),(R Z5253 u112 112)⟩⟩,⟨⟨⟨Z300,(R Z5573 u120 120),Z300,Z300⟩,(R u60 Z1431 60),Z3352,(R Z4754 u72 72)⟩,⟨⟨Z585,(R (R Z6940 u16 16) u80 80),Z585,Z585⟩,(R (R (R Z1658 u80 80) u88 88) u128 128),Z3827,(R Z4919 u126 126)⟩,⟨⟨Z979,(R (R Z7500 u64 64) u128 128),Z979,Z979⟩,(R u60 Z2262 60),Z4134,(R Z5117 u100 100)⟩,⟨(R u24 Z1216 24),(R (R Z2678 u100 100) u124 124),(R Z4361 u126 126),(R Z5325 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15411 ok15411)
